(** Giusti (2003), Proposition 10.1 and Theorem 10.3. The
    interior weak derivative and its quadratic moment are
    unchanged by translation back to the original coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  Distributions SymmetricMonomialTuples DistributionIteratedDerivative
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction TotalScalarLpUP SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLocalIntegrability.
From Giusti2003 Require Import BoundaryScalarMeasurePullback.
From Giusti2003 Require Import BoundaryTranslationPatch BoundaryTranslationScalarTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTranslationWeakDerivative.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable z : X.
Local Notation tau := (fun x : X => z+x).
Local Notation inv := (fun x : X => -z+x).
Variables P U : set T.
Hypotheses (hP : forall x, P x -> norm_domain_interior NX P x)
  (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUeq : (tau : T -> T) @` P = U)
  (hPM : measure_measurable Leb P) (hUM : measure_measurable Leb U).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation sub W f a := (is_measure_subset_integral Leb W (real_total_integrand f) a%:E).
Local Notation L gamma := (total_scalar_lp gamma (2:R)%:E).
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation D W hW := (@distribution_smooth_derivatives R X R^o NX NS GX GS W hW).
Local Notation hD W hW := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS W hW).
Local Notation iter W hW := (@distribution_test_iterated_derivative R X R^o NX NS GX GS W hW
  (E W hW) (ev W hW) (hE W hW) (D W hW) (hD W hW)).
Local Notation deriv W hW i theta := (tv W hW
  (iter W hW (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)) theta)).
Variable mass : R.
Hypotheses (hm0 : 0 <= mass) (hmE : mu P setT=mass%:E).

Theorem giusti_10_1_translated_weak_derivative i (f w : X -> R) b :
  L (mu U) f -> L (mu U) w -> I (mu U) (fun x => (w x)^+2) b ->
  @has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i) f w ->
  L (mu P) (fun x => w (tau x)) /\ I (mu P) (fun x => (w (tau x))^+2) b /\
  @has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex i)
    (fun x => f (tau x)) (fun x => w (tau x)).
Proof.
move=> hf hw hB hWeak.
have hPush := @giusti_10_1_translation_patch_pushforward R m z P.
rewrite hUeq in hPush.
have hLp v := @giusti_8_5_scalar_measure_pullback_ltwo R T T (tau : T -> T)
  (mu P) (mu U) (hm P) (hm U) (addrI z) hPush v.
have hCh v a := @giusti_8_5_scalar_measure_pullback_integral R T T (tau : T -> T)
  (mu P) (mu U) (hm P) (addrI z) hPush v (a:R)%:E.
have hFP := (hLp _ hf).1.
have hWP := (hLp _ hw).1.
split; first exact: hWP.
split; first exact: hCh _ _ hB.
have hLoc u (hu : L (mu P) u) : @locally_integrable R m P u :=
  @gt_7_22_lp_locally_integrable R m P 2 mass u ltac:(by rewrite ltr1n) hm0 hmE hu.
split; [exact: hLoc _ hFP | exact: hLoc _ hWP | move=> theta].
have [psi [ePsi hPsi]] := @giusti_10_1_translated_scalar_test R m z P hP U hU hUeq theta.
have [_ _ hTest] := hWeak.
have [a [ha hA]] := hTest psi.
have hSubP v a0 := @restricted_integral_zero_extension_iff R T Leb hLeb P (real_total_integrand v) (a0:R)%:E hPM.
have hSubU v a0 := @restricted_integral_zero_extension_iff R T Leb hLeb U (real_total_integrand v) (a0:R)%:E hUM.
exists a; split.
- apply: (hSubP _ _).1.
  apply: (@measure_integral_almost_equal R T (mu P) (hm P) _ _ _ (hCh _ _ ((hSubU _ _).2 ha))).
  apply: (@measure_almost_everywhere_mono R T (mu P) (hm P) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb P))=> x hx.
  exists ((f (tau x)*deriv P hP i theta x)%:E); rewrite !real_total_integrand_graph.
  by rewrite (@hPsi x i hx).
apply: (hSubP _ _).1.
have h := hCh _ _ ((hSubU _ _).2 hA).
have e0 : (fun x => w (tau x)*tv U hU psi (tau x)) =
    fun x => w (tau x)*tv P hP theta x.
  by apply: funext=> x; rewrite ePsi addKr.
by rewrite e0 in h.
Qed.
End BoundaryTranslationWeakDerivative.
