(** Transactions over locations in the style of Kcas: a transaction logs what it reads and
    writes, and [commit] applies its log atomically. *)

type 'a loc

(*@ predicate loc (l : 'a loc) (v [@implicit] : 'a) *)

(*@ predicate locs (ls : 'a loc list) (vs [@implicit] : 'a list) =
      match ls with
      | [] -> vs === []
      | l :: rest ->
          (match vs with [] -> false | v :: vs' -> loc l v && locs rest vs') *)

type log
type 'x t

(*@ predicate logged (xt : 'x t) (l : 'a loc) (before [@implicit] : 'a) (now [@implicit] : 'a) *)

(*@ predicate logs (xt : 'x t) (ls : 'a loc list) (befores [@implicit] : 'a list)
      (nows [@implicit] : 'a list) =
      match ls with
      | [] -> befores === [] && nows === []
      | l :: rest ->
          (match (befores, nows) with
           | b :: bs, n :: ns -> logged xt l b n && logs xt rest bs ns
           | _ -> false) *)

val swap : xt:'x t -> 'a loc -> 'a loc -> unit
(*@ swap xt l1 l2
    requires logged xt l1 b1 v1 && logged xt l2 b2 v2
    ensures logged xt l1 b1 v2 && logged xt l2 b2 v1 *)

val swap_logged : xt:'x t -> 'a loc -> 'a loc -> unit
(*@ swap_logged xt l1 l2
    requires logs xt (l1 :: l2 :: []) befores nows
    ensures logs xt (l1 :: l2 :: []) befores
      (match nows with v1 :: v2 :: [] -> v2 :: v1 :: [] | _ -> nows) *)

type 'a tx = { tx : xt:log t -> 'a } [@@unboxed]

val commit : 'a tx -> 'a
(*@ r = atomic commit tx [ls [@implicit] : 'b loc list] [vs [@implicit] : 'b list]
    given footprint (ls : 'b loc list)
    given post (before : 'b list) (after : 'b list) (r : 'a)
    atomic requires locs ls vs && footprint ls
    atomic ensures exists ws [@ghost] : 'b list. locs ls ws && post vs ws r
    callback r = tx xt [ls [@implicit] : 'b loc list] [bs [@implicit] : 'b list]
      requires footprint ls && logs xt ls bs bs
      ensures exists ws [@ghost] : 'b list. logs xt ls bs ws && post bs ws r *)
