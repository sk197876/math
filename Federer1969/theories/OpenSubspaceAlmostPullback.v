(** Federer (1969), 4.1.28, p. 386:
    transfer the original carrier's almost
    assertions to its measure over U.
    This is the image-null-set rule
    for the already defined open-subspace
    measure, using only 2.3.1, p. 72. *)
From mathcomp Require Import all_boot functions classical_sets reals constructive_ereal.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic OpenSubspaceMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [open_subspace_almost_pullback]:
    original Hausdorff-carrier conclusions in
    4.1.28, p. 386, also hold
    for the same measure over U.
    No measurability of the truth
    set or positivity of total
    mass is assumed. *)
Lemma open_subspace_almost_pullback (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (U P : set X) :
  is_measure mu -> measure_almost_everywhere mu P ->
  measure_almost_everywhere (@open_subspace_measure R X U mu)
    [set x : set_type U | P (set_val x)].
Proof.
move=> hMu hP.
apply: (@measure_null_subset R X mu hMu _ _ _ hP).
move=> y [x hBad <-] hGood.
exact: hBad hGood.
Qed.
