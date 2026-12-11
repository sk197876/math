(** Giusti (2003), section 10.2, equations (10.37)–(10.39).
    Use the signed derivative identity to subtract the comparison
    field coordinate by coordinate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormMetricScaleContinuity NormDifferentialUP Distributions
  DistributionIteratedDerivative SymmetricMultiIndices SymmetricMonomialTuples RealMetricBackground BorelFunctionUP
  MeasureUP MeasureRestriction MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableTotalBasic SummableRealFunctionUP SummableRealArithmetic
  EllipticFiniteTestIntegrals BorelFunctionBasic.
From GT2001 Require Import WeakDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryWeakComparisonSubtraction.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set T.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation Loc := (@locally_integrable R m U).
Local Notation Weak j i := (@has_weak_derivative R m U hU j i).
Local Notation It f a := (is_measure_subset_integral Leb U (real_total_integrand f) a%:E).

Lemma giusti_10_32_negate_locally_integrable (f : X -> R) :
  Loc f -> Loc (fun x => -f x).
Proof.
move=> [hF hFK]; split.
- apply: (@measurable_total_borel_postcomposition R T RT RT (mu U) (hm U) f (fun a : RT => (-a : RT)) hF).
  apply: continuous_borel_function.
  apply: (@metric_fixed_lipschitz_continuous R RT RT _ 1 ler01)=> x y.
  rewrite !real_line_metric_distanceE mul1r.
  change (`|-(x : R)- -(y : R)| <= `|(x : R)-(y : R)|).
  have e : -(x : R)- -(y : R) = -((x : R)-(y : R)) by rewrite opprB opprK addrC.
  by rewrite e normrN.
move=> K hK hKU.
have h := @summable_real_scale R T (mu (K : set T)) (hm (K : set T)) f (-1) (hFK K hK hKU).
have e : (fun x : T => (-1)*f x) = fun x => -f x by apply: funext=> x; rewrite mulN1r.
by rewrite e in h.
Qed.

Lemma giusti_10_32_negate_weak_derivative j (a : symmetric_indices m j) (u w : X -> R) :
  Weak j a u w -> Weak j a (fun x => -u x) (fun x => -w x).
Proof.
move=> [hu hw hWeak].
split; [exact: giusti_10_32_negate_locally_integrable hu | exact: giusti_10_32_negate_locally_integrable hw |].
move=> phi.
have [b [hB hW]] := hWeak phi.
have scale f d : It f d -> It (fun x => -f x) (-d).
  move=> h; have h0 := @elliptic_test_subset_integral_scale R T Leb hLeb U f d (-1) h.
  have e : (fun x : T => (-1)*f x) = fun x => -f x by apply: funext=> x; rewrite mulN1r.
  by rewrite e mulN1r in h0.
exists (-b); split.
- have e (q : T -> R) : (fun x => (-u x)*q x) = fun x => -(u x*q x).
    by apply: funext=> x; rewrite mulNr.
  rewrite e; exact: scale hB.
have e (q : T -> R) : (fun x => (-w x)*q x) = fun x => -(w x*q x).
  by apply: funext=> x; rewrite mulNr.
rewrite e mulrN; exact: scale hW.
Qed.

Theorem giusti_10_32_subtract_weak_derivatives j (a : symmetric_indices m j) (u v w z : X -> R) :
  Weak j a u w -> Weak j a v z ->
  Weak j a (fun x => u x-v x) (fun x => w x-z x).
Proof.
move=> hu hv.
exact: (weak_derivative_add hu (giusti_10_32_negate_weak_derivative hv)).
Qed.
End BoundaryWeakComparisonSubtraction.
