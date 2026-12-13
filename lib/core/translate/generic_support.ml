(** Local carrier dictionaries and family aliases in dependency order. *)

open Base
open Translate_context

type 'a node = { name : string; member : 'a; dependencies : string list }

let domain_dependencies requests =
  List.fold requests
    ~init:(Map.empty (module String))
    ~f:(fun dependencies request ->
      let families =
        Datatypes.family_domain_dependencies ~dictionaries:true request.domain_types
          [ request.domain_type ]
        |> List.map ~f:(fun (name, families) ->
            (name, List.map families ~f:(fun family -> family.Datatypes.family_name)))
      in
      List.fold
        (families
        @ Datatypes.refinement_dependencies request.domain_types [ request.domain_type ])
        ~init:dependencies
        ~f:(fun dependencies (name, prerequisites) ->
          Map.update dependencies name ~f:(fun existing ->
              prerequisites @ Option.value existing ~default:[])))

let nodes ~closures ~namespace ~at ~domains ~domain_dependencies
    ~(instances : function_instance list) =
  let local name =
    List.equal String.equal (Qualified_name.of_string name).path namespace
  in
  let domains =
    Datatypes.unique_domain_members domains
    |> List.filter ~f:(fun (name, _) -> local name)
  in
  let domains =
    List.map domains ~f:(fun (name, member) ->
        {
          name;
          member;
          dependencies = Option.value (Map.find domain_dependencies name) ~default:[];
        })
  in
  let instances =
    List.filter_map instances ~f:(fun instance ->
        Option.some_if
          (List.equal String.equal instance.instance_namespace namespace)
          {
            name = String.concat ~sep:"." (namespace @ [ instance.instance_name ]);
            member = Value_instances.member ~loc:(loc at) instance;
            dependencies = instance.instance_worker :: instance.instance_arguments;
          })
  in
  (* A closure may use the instances of its namespace that need no closure, as its
     predicates' fields do. *)
  let closure_names =
    List.filter_map closures ~f:(fun (closure : closure_module) ->
        Option.some_if
          (List.equal String.equal closure.closure_module_namespace namespace)
          (String.concat ~sep:"." (namespace @ [ closure.closure_module_name ])))
  in
  let rec needs_closure visited name =
    List.mem closure_names name ~equal:String.equal
    || (not (List.mem visited name ~equal:String.equal))
       && List.exists instances ~f:(fun instance ->
           String.equal instance.name name
           && List.exists instance.dependencies ~f:(needs_closure (name :: visited)))
  in
  let closure_free =
    List.filter_map instances ~f:(fun instance ->
        Option.some_if (not (needs_closure [] instance.name)) instance.name)
  in
  let closures =
    List.filter_map closures ~f:(fun (closure : closure_module) ->
        Option.some_if
          (List.equal String.equal closure.closure_module_namespace namespace)
          {
            name = String.concat ~sep:"." (namespace @ [ closure.closure_module_name ]);
            member = closure.closure_member;
            dependencies = closure.closure_dependencies @ closure_free;
          })
  in
  domains @ closures @ instances

let order_nodes ~at nodes =
  let prefixes =
    List.map nodes ~f:(fun node -> node.name)
    |> List.dedup_and_sort ~compare:(fun left right ->
        match Int.compare (String.length right) (String.length left) with
        | 0 -> String.compare left right
        | compared -> compared)
  in
  let resolve name =
    List.find prefixes ~f:(fun prefix ->
        String.equal prefix name || String.is_prefix name ~prefix:(prefix ^ "."))
  in
  let dependencies node =
    List.filter_map node.dependencies ~f:resolve
    |> List.filter ~f:(fun name -> not (String.equal name node.name))
    |> List.dedup_and_sort ~compare:String.compare
  in
  Polymorphic_functions.order_by nodes
    ~name:(fun node -> node.name)
    ~location:(fun _ -> at)
    ~dependencies

let order ~namespace ~at ~domains ~domain_dependencies ~instances =
  Result.map
    (order_nodes ~at
       (nodes ~closures:[] ~namespace ~at ~domains ~domain_dependencies ~instances))
    ~f:(List.map ~f:(fun node -> node.member))
