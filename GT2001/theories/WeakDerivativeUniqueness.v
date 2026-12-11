(** Gilbarg and Trudinger (2001), section 7.3, p. 149, (7.16).
    The weak equation determines its derivative density up to
    Lebesgue almost-everywhere equality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  EuclideanLebesgueDimensions HilbertFormCompactness RealNormUP NormMetric
  LocalUniquenessExample NormDifferentialUP Distributions PartialFunctionBasic
  SymmetricMultiIndices MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic RestrictedIntegralIdentity
  AdmissibleDeformationRectifiableRestriction.
From GT2001 Require Import WeakDerivative.
From GT2001 Require Import WeakDensitySummable.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DerivativeUniqueness.
Variables (R : realType) (n i : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hUM : measure_measurable Leb U.
Local Notation mu := (measure_restrict Leb U).
Local Notation hMu := (measure_restrict_is_measure hLeb U).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation Isub f a := (is_measure_subset_integral Leb U (real_total_integrand f) a%:E).

Lemma gt_7_3_weak_density_difference_test (alpha : symmetric_indices n i)
    (u v w : X -> R) (theta : DT) :
  @has_weak_derivative R n U hU i alpha u v ->
  @has_weak_derivative R n U hU i alpha u w ->
  Isub (fun x => (v x-w x)*tv theta x) 0.
Proof.
move=> [_ _ hv] [_ _ hw].
have [a [ha hva]] := hv theta.
have [b [hb hwb]] := hw theta.
have e := EFin_inj (measure_integral_unique ha hb).
rewrite -e in hwb.
pose c := (-1)^+i*a.
have hEquiv f q := @restricted_integral_zero_extension_iff R XT Leb hLeb U
  (real_total_integrand f) q%:E hUM.
have hV := (hEquiv (fun x => v x*tv theta x) c).2 hva.
have hW := (hEquiv (fun x => w x*tv theta x) c).2 hwb.
have hDiff := real_total_integral_subtract hMu hV hW.
rewrite subrr in hDiff.
apply: (hEquiv _ 0).1.
have eTest : (fun x => v x*tv theta x-w x*tv theta x) =
    fun x => (v x-w x)*tv theta x by apply: funext=> x; rewrite mulrBl.
by rewrite eTest in hDiff.
Qed.

Theorem gt_7_3_weak_derivative_unique_summable (alpha : symmetric_indices n i)
    (u v w : X -> R) a :
  @has_weak_derivative R n U hU i alpha u v ->
  @has_weak_derivative R n U hU i alpha u w ->
  is_measure_measurable_function Leb (partial_function_total (fun x : XT => (v x-w x : ST))) ->
  is_measure_integral Leb (real_total_integrand (fun x => `|v x-w x|)) a%:E ->
  measure_almost_everywhere mu [set x : XT | v x = w x].
Proof.
move=> hv hw hMeas hInt.
have hDensity := @gt_7_3_summable_zero_density R n U hU (fun x => v x-w x) a
  hMeas hInt (fun theta => @gt_7_3_weak_density_difference_test alpha u v w theta hv hw).
have hDensityU := @measure_restrict_almost_everywhere R XT Leb hLeb U _ hDensity.
have hInside := @measure_restrict_almost_everywhere_set R XT Leb hLeb U.
have hBoth := @measure_almost_everywhere_and R XT mu hMu _ _ hDensityU hInside.
apply: (@measure_almost_everywhere_mono R XT mu hMu _ _ _ hBoth)=> x [hZ hx].
exact: subr0_eq (hZ hx).
Qed.
End DerivativeUniqueness.
