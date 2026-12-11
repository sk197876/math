(** Giusti (2003), Theorem 10.3. On overlapping patches,
    the local representatives of the same weak derivative agree
    almost everywhere by Gilbarg–Trudinger §7.3. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP SymmetricMultiIndices
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP.
From GT2001 Require Import WeakDerivative WeakDerivativeUniqueness WeakDensityLocal.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryLocalWeakDerivativeUnique.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E)).
Local Notation mu := (measure_restrict Leb (U : set E)).

Theorem giusti_10_3_local_weak_derivative_unique i (alpha : symmetric_indices m i)
    (u v w : X -> R) :
  @has_weak_derivative R m U hU i alpha u v ->
  @has_weak_derivative R m U hU i alpha u w ->
  measure_almost_everywhere mu [set x : E | v x = w x].
Proof.
move=> hv hw.
have h := @gt_7_3_zero_test_density R m U hU (fun x => v x-w x)
  (fun theta => @gt_7_3_weak_density_difference_test R m i U hU hUM alpha u v w theta hv hw).
have e : [set x : E | v x = w x] = [set x : E | v x-w x = 0].
  apply/seteqP; split=> x.
  - move=> hx; change (v x = w x) in hx.
    by change (v x-w x=0); rewrite hx subrr.
  exact: subr0_eq.
rewrite e.
exact: h.
Qed.
End BoundaryLocalWeakDerivativeUnique.
