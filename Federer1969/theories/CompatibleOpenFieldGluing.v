(** Federer (1969), 4.1.31(2), p. 390:
    the compatible local orienting fields
    have a continuous union on C.
    This supporting topology theorem keeps
    each field on its exact relative
    domain. Choice appears only in the
    existence proof of the union. *)
From mathcomp Require Import all_boot boolp functions classical_sets topology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [compatible_open_field_gluing]:
    the union of the eta|Q
    displayed in 4.1.31(2), p. 390,
    is well defined and continuous.
    An arbitrary open cover is allowed.
    No local field is assumed continuous
    outside its own original domain. *)
Theorem compatible_open_field_gluing (X Y : topologicalType) (I : Type)
    (Q : I -> set X) (eta : forall i, set_type (Q i) -> Y) :
  (forall i, open (Q i)) -> (forall x, exists i, Q i x) ->
  (forall i, continuous (eta i)) ->
  (forall i j (a : set_type (Q i)) (b : set_type (Q j)),
    set_val a = set_val b -> eta i a = eta j b) ->
  exists zeta : X -> Y, continuous zeta /\
    forall i (a : set_type (Q i)), zeta (set_val a) = eta i a.
Proof.
move=> hOpen hCover hContinuous hOverlap.
pose select (x : X) : I := projT1 (cid (hCover x)).
have hSelect x : Q (select x) x := projT2 (cid (hCover x)).
pose point (x : X) : set_type (Q (select x)) :=
  exist _ x (mem_set (hSelect x)).
pose zeta (x : X) : Y := eta (select x) (point x).
have hAgree i (a : set_type (Q i)) : zeta (set_val a) = eta i a.
  exact: (hOverlap (select (set_val a)) i (point (set_val a)) a (erefl _)).
have hZeta : continuous zeta.
  move=> x A hA.
  pose i := select x.
  pose b : set_type (Q i) := point x.
  have hAt : nbhs (eta i b) A by rewrite -(hAgree i b).
  have hLocal := hContinuous i b A hAt.
  rewrite (@nbhsE (set_type (Q i))) in hLocal.
  have [V [[O hO hOV] hVb hVA]] := hLocal.
  have hOx : O x.
    have hOb : (set_val @^-1` O) b by rewrite hOV.
    exact hOb.
  have hNear : nbhs x (O `&` Q i).
    exact: open_nbhs_nbhs (conj (openI hO (hOpen i)) (conj hOx (hSelect x))).
  apply: (filterS _ hNear) => y [hOY hQY].
  pose c : set_type (Q i) := exist _ y (mem_set hQY).
  have hVc : V c by rewrite -hOV.
  have hValue : A (eta i c) := hVA c hVc.
  change (A (zeta (set_val c))).
  by rewrite (hAgree i c).
exists zeta; split; [exact hZeta | exact hAgree].
Qed.
