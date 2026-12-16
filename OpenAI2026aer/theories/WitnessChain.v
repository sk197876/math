(** OpenAI (2026), Lemma 6.1. Lists of witness scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WitnessChain.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (a : R -> R) (hit : R -> Prop) (v r : R).

(** Source for [aer_witness_chain]: blueprint eq:pk:level-spacing.
    The values of T at indices from zero to n minus one
    are the selected logarithms of radii. *)
Definition aer_witness_chain (u h top : R) (n : nat) (T : nat -> R) :=
  (forall i, (i < n)%N ->
    [ /\ u <= T i <= v, h <= a (T i) <= top & hit (T i) ]) /\
  (forall i j, (i < j)%N -> (j < n)%N ->
    T i < T j /\ a (T i)+r <= a (T j)).

(** Source for [aer_witness_later]: blueprint pk:witnesses,
    selection of disjoint level intervals. *)
Lemma aer_witness_later (x u y h top : R) (n : nat) T :
    x <= u -> y <= h ->
    aer_witness_chain u h top n T -> aer_witness_chain x y top n T.
Proof.
move=> xu yh [levels order]; split=> // i hi.
have [/andP[lo up] /andP[low high] good] := levels _ hi.
by split=> //; [rewrite (le_trans xu lo) up|rewrite (le_trans yh low) high].
Qed.

(** Source for [aer_witness_prepend]: blueprint eq:pk:level-spacing.
    Leave one interval between successive selected intervals. *)
Lemma aer_witness_prepend (u y t h top : R) (n : nat) T :
    0 < r -> u <= t <= y -> y <= v -> h <= a t <= h+r ->
    h+r <= top -> hit t ->
    aer_witness_chain y (h+2* r) top n T ->
    aer_witness_chain u h top n.+1 (fun i => if i is j.+1 then T j else t).
Proof.
move=> rp /andP[ut ty] yv /andP[lo hi] ht good tail.
have [levels order] := tail.
have new := aer_witness_later (le_trans ut ty)
  (ltac:(by lra) : h <= h+2* r) tail.
split.
- case=> [|i] //=; first by split=> //; [rewrite ut (le_trans ty yv)|rewrite lo (le_trans hi ht)].
  by move=> iv; exact (new.1 _ iv).
move=> i [|j] //; case: i=> [|i] //= ij jn; last exact (order i j ij jn).
have [/andP[yj _] /andP[low _] _] := levels j jn.
split; last by lra.
rewrite lt_neqAle (le_trans ty yj) andbT.
by apply/eqP=> eqn; rewrite -eqn in low; lra.
Qed.
End WitnessChain.
