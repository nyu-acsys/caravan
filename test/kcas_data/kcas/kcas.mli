(** Trusted contracts for the subset of Kcas's interface that kcas_data's Stack uses.
    Optional [?backoff] and [?mode] arguments are left out, [?timeoutf] is kept only where
    Stack passes it, and it takes an abstract [Timeout.seconds] for upstream's [float]. *)

module Timeout : sig
  type seconds

  exception Timeout
end

module Retry : sig
  exception Later

  val later : unit -> 'a
  (*@ result = later () raises Later -> true ensures false *)
end

module Loc : sig
  type !'a t

  (*@ predicate loc (l : 'a t) (value [@implicit] : 'a) *)

  (* The locations [ls] hold [values]. *)
  (*@ predicate locs (ls : 'a t list) (values [@implicit] : 'a list) =
        match ls with
        | [] -> values === []
        | l :: rest -> (
            match values with [] -> false | v :: vs -> loc l v && locs rest vs) *)

  val make : ?padded:bool -> 'a -> 'a t
  (*@ l = make padded value
      ensures loc l value *)

  val get : 'a t -> 'a
  (*@ result = atomic get l
      atomic requires loc l value
      atomic ensures loc l value && result === value *)

  val get_as : ?timeoutf:Timeout.seconds -> ('a -> 'b) -> 'a t -> 'b
  (*@ result = atomic get_as timeoutf f l
      given read (value : 'a) (result : 'b)
      atomic requires loc l value
      atomic ensures loc l value && read value result
      atomic raises Timeout.Timeout -> timeoutf <> None && loc l value
      callback result = f value
        ensures read value result
        raises Retry.Later -> true *)

  val update : 'a t -> ('a -> 'a) -> 'a
  (*@ result = atomic update l f
      given step (before : 'a) (after : 'a)
      atomic requires loc l value
      atomic ensures loc l next && step value next && result === value
      callback after = f before
        ensures step before after
        raises Retry.Later -> true *)

  val modify : 'a t -> ('a -> 'a) -> unit
  (*@ atomic modify l f
      given step (before : 'a) (after : 'a)
      atomic requires loc l value
      atomic ensures loc l next && step value next
      callback after = f before
        ensures step before after
        raises Retry.Later -> true *)

  val exchange : 'a t -> 'a -> 'a
  (*@ result = atomic exchange l after
      atomic requires loc l value
      atomic ensures loc l after && result === value *)

  val set : 'a t -> 'a -> unit
  (*@ atomic set l after
      atomic requires loc l value
      atomic ensures loc l after *)

  val fenceless_update : ?timeoutf:Timeout.seconds -> 'a t -> ('a -> 'a) -> 'a
  (*@ result = atomic fenceless_update timeoutf l f
      given step (before : 'a) (after : 'a)
      atomic requires loc l value
      atomic ensures loc l next && step value next && result === value
      atomic raises Timeout.Timeout -> timeoutf <> None && loc l value
      callback after = f before
        ensures step before after
        raises Retry.Later -> true *)

  val fenceless_modify : 'a t -> ('a -> 'a) -> unit
  (*@ atomic fenceless_modify l f
      given step (before : 'a) (after : 'a)
      atomic requires loc l value
      atomic ensures loc l next && step value next
      callback after = f before
        ensures step before after
        raises Retry.Later -> true *)
end

module Xt : sig
  type 'x t

  (* The transaction [xt] has read [l] as [before] and holds [now] for it. *)
  (*@ predicate logged (xt : 'x t) (l : 'a Loc.t) (before [@implicit] : 'a)
        (now [@implicit] : 'a) *)

  (*@ predicate logs (xt : 'x t) (ls : 'a Loc.t list) (befores [@implicit] : 'a list)
        (nows [@implicit] : 'a list) =
        match ls with
        | [] -> befores === [] && nows === []
        | l :: rest -> (
            match (befores, nows) with
            | b :: bs, n :: ns -> logged xt l b n && logs xt rest bs ns
            | _ -> false) *)

  val get : xt:'x t -> 'a Loc.t -> 'a
  (*@ r = get xt l
      requires logged xt l before now
      ensures logged xt l before now && r === now *)

  val set : xt:'x t -> 'a Loc.t -> 'a -> unit
  (*@ set xt l after
      requires logged xt l before now
      ensures logged xt l before after *)

  val update : xt:'x t -> 'a Loc.t -> ('a -> 'a) -> 'a
  (*@ r = update xt l f
      given step (before : 'a) (after : 'a)
      requires logged xt l before now
      ensures logged xt l before next && step now next && r === now
      callback after = f before
        ensures step before after *)

  val modify : xt:'x t -> 'a Loc.t -> ('a -> 'a) -> unit
  (*@ modify xt l f
      given step (before : 'a) (after : 'a)
      requires logged xt l before now
      ensures logged xt l before next && step now next
      callback after = f before
        ensures step before after *)

  val exchange : xt:'x t -> 'a Loc.t -> 'a -> 'a
  (*@ r = exchange xt l after
      requires logged xt l before now
      ensures logged xt l before after && r === now *)

  val swap : xt:'x t -> 'a Loc.t -> 'a Loc.t -> unit
  (*@ swap xt l1 l2
      requires logs xt (l1 :: l2 :: []) befores nows
      ensures logs xt (l1 :: l2 :: []) befores
        (match nows with v1 :: v2 :: [] -> v2 :: v1 :: [] | _ -> nows) *)

  (* Upstream's [{ tx : 'x. xt:'x t -> 'a }] has the phantom ['x] universally quantified;
     here it is the abstract [log]. *)
  type log
  type 'a tx = { tx : xt:log t -> 'a } [@@unboxed]

  val commit : ?timeoutf:Timeout.seconds -> 'a tx -> 'a
  (*@ r = atomic commit timeoutf tx [ls [@implicit] : 'b Loc.t list]
        [vs [@implicit] : 'b list]
      given footprint (ls : 'b Loc.t list)
      given post (before : 'b list) (after : 'b list) (r : 'a)
      atomic requires Kcas.Loc.locs ls vs && footprint ls
      atomic ensures exists ws [@ghost] : 'b list. Kcas.Loc.locs ls ws && post vs ws r
      atomic raises Timeout.Timeout -> timeoutf <> None && Kcas.Loc.locs ls vs
      callback r = tx xt [ls [@implicit] : 'b Loc.t list] [bs [@implicit] : 'b list]
        requires footprint ls && logs xt ls bs bs
        ensures exists ws [@ghost] : 'b list. logs xt ls bs ws && post bs ws r
        raises Retry.Later -> true *)
end
