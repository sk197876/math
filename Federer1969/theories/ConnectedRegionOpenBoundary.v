(** Federer (1969), 4.1.31, p. 391:
    a connected half-box missing the
    boundary of the original open
    set lies entirely on one
    side of that boundary.
    This general topology implication is
    independent of any current or
    smoothness assumption. *)
From mathcomp Require Import all_boot all_order boolp classical_sets topology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [connected_region_open_boundary_dichotomy]:
    the sentence that A contains
    at least one of the
    two half-boxes in 4.1.31,
    p. 391. On a
    connected region avoiding closure(A) minus
    A, membership in the original
    open set is both relatively
    open and relatively closed. *)
Theorem connected_region_open_boundary_dichotomy
    (X : topologicalType) (A C : set X) :
  open A -> connected C ->
  (forall x,C x->~(closure A `\` A) x) ->
  C `<=` A \/ C `<=` (~` closure A).
Proof.
move=> hA hC hAvoid.
case: (pselect ((C `&` A) !=set0))=> hMeets.
- have hEqual : C `&` A=C.
    apply: (hC (C `&` A) hMeets).
    + exists A; first exact hA.
      reflexivity.
    + exists (closure A); first exact: closed_closure.
      apply/seteqP; split=> x [hCX hAX]; first by split=> //; exact: subset_closure.
      split; first exact hCX.
      apply: contrapT=> hNotA; exact: (@hAvoid x hCX (conj hAX hNotA)).
  left=> x hX; have h := hX; rewrite -hEqual in h; exact h.2.
- right=> x hCX hClosure.
  apply: (@hAvoid x hCX); split; first exact hClosure.
  move=> hAX; apply: hMeets; exists x; by split.
Qed.
