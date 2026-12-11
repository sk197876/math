(** General topology used for the component
    argument in Federer (1969), 4.1.31(2),
    p. 390: any set between a
    connected set and its closure is
    connected. This supports the relative
    closedness of each original component. *)
From mathcomp Require Import all_boot boolp functions classical_sets topology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [connected_intermediate_closure]: the
    component and closure inference implicit
    in the patching on p. 390
    of 4.1.31. This is a
    supporting general topology result, not
    an additional book hypothesis. *)
Theorem connected_intermediate_closure (X : topologicalType) (A D : set X) :
  connected A -> A `<=` D -> D `<=` closure A -> connected D.
Proof.
move=> hA hAD hDA C [x hCX] [O hO hCO] [F hF hCF].
have hXO : O x by move: hCX; rewrite hCO; move=> [_ h]; exact h.
have hXD : D x by move: hCX; rewrite hCO; move=> [h _]; exact h.
have [y [hAY hOY]] := hDA x hXD O (open_nbhs_nbhs (conj hO hXO)).
have hCY : C y by rewrite hCO; split; [exact: hAD y hAY | exact hOY].
have hAC : A `&` C = A.
  apply: hA.
  - exists y; by split.
  - exists O; first exact hO.
    by rewrite hCO setIA (setIidl hAD).
  - exists F; first exact hF.
    by rewrite hCF setIA (setIidl hAD).
have hAF : A `<=` F.
  move=> z hAZ.
  have hAZC : (A `&` C) z by rewrite hAC.
  by move: hAZC.2; rewrite hCF; move=> [_ h].
have hClosure : closure A `<=` F.
  have h := closureS hAF.
  by rewrite -((closure_id F).1 hF) in h.
rewrite hCF; apply/seteqP; split; first by move=> z [h _].
move=> z hDZ; split; first exact hDZ.
exact: hClosure z (hDA z hDZ).
Qed.
