(** Giusti (2003), section 10.2, (10.35).
    Transport both sides of the scalar weak derivative identity
    through the dilation. The volume and derivative factors
    remain explicit in the signed test integrals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  Distributions SymmetricMonomialTuples DistributionIteratedDerivative
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction TotalScalarLpUP TotalScalarLpClosure
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralGraphEquivalence
  PartialFunctionBasic MeasurableFunctionUP RealPower RealPowerNaturalHausdorff.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLocalIntegrability.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import BoundaryHomothetyMeasure BoundaryTangentialGradientMoment.
From Giusti2003 Require Import InteriorHomothetyScalarTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHomothetyWeakDerivative.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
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
Variable t : R.
Hypothesis ht : 0 < t.
Local Notation tau := (fun x : X => t*:x).
Local Notation inv := (fun x : X => t^-1*:x).
Local Notation scale := ((t^+m)^-1).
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
Hypotheses (hm0 : 0 <= mass) (hmE : mu P setT = mass%:E).

Theorem giusti_10_35_dilated_weak_derivative i (f w : X -> R) b :
  L (mu U) f -> L (mu U) w -> I (mu U) (fun x => (w x)^+2) b ->
  @has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i) f w ->
  L (mu P) (fun x => w (tau x)) /\ I (mu P) (fun x => (w (tau x))^+2) (scale*b) /\
  @has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex i)
    (fun x => f (tau x)) (fun x => t*w (tau x)).
Proof.
move=> hf hw hB hWeak.
have hInv : cancel tau inv by move=> x; rewrite scalerA mulVf ?gt_eqF // scale1r.
have eP : (tau : T -> T) @^-1` U = P.
  apply/seteqP; split.
  - move=> x; rewrite -hUeq=> -[y hy he].
    by rewrite -(can_inj hInv he).
  by move=> x hx; rewrite -hUeq; exists x.
have htInv : 0 < t^-1 by rewrite invr_gt0.
have hI v a : I (mu U) v a -> I (mu P) (fun x => v (tau x)) (scale*a).
  move=> hv.
  have h := @giusti_10_7_dilation_integral R n t^-1 htInv U v a hv.
  by rewrite invrK eP exprVn in h.
have hM (V : topologicalType) (v : T -> V) :
    is_measure_measurable_function (mu U) (partial_function_total v) ->
    is_measure_measurable_function (mu P) (partial_function_total (fun x => v (tau x))).
  move=> hv.
  have h := @giusti_10_7_dilation_measurable R n t^-1 htInv U V v hv.
  by rewrite invrK eP in h.
have hLp v (hv : L (mu U) v) : L (mu P) (fun x => v (tau x)).
  have [hSq _] := @giusti_10_3_scalar_lp_quadratic_moment R T (mu U) (hm U) v hv.
  have hQ := hI _ _ hSq.
  have hM0 := @hM (real_norm_metric_space GS) v hv.2.1.
  have ep : (fun x => real_power (Num.norm (v (tau x))) 2) = fun x => (v (tau x))^+2.
    by apply: funext=> x; rewrite real_power_natural_exponent ?normr_ge0 // -normrX (ger0_norm (sqr_ge0 _)).
  have hScale0 : 0 <= scale by rewrite invr_ge0 exprn_ge0 ?ltW.
  have [hL _] := @gt_scalar_lp_of_power R T (mu P) (hm P) 2 (fun x => v (tau x))
    _ ltac:(by rewrite ler1n) (mulr_ge0 hScale0 (sqr_ge0 _)) hM0
    (eq_ind_r (fun q => I (mu P) q _) hQ ep).
  exact hL.
have hWP := hLp w hw.
split; first exact hWP.
split; first exact (hI _ _ hB).
have hLoc u (hu : L (mu P) u) : @locally_integrable R m P u :=
  @gt_7_22_lp_locally_integrable R m P 2 mass u ltac:(by rewrite ltr1n) hm0 hmE hu.
split.
- exact: hLoc _ (hLp f hf).
- apply: hLoc; exact: (@total_scalar_lp_scale R T (mu P) (hm P) (2:R)%:E t _ hWP).
move=> theta.
have [psi [ePsi hPsi]] := @giusti_10_35_dilated_scalar_test R m t ht P hP U hU hUeq theta.
have [_ _ hTest] := hWeak.
have [a [ha hb]] := hTest psi.
have hSubP v a0 := @restricted_integral_zero_extension_iff R T Leb hLeb P (real_total_integrand v) (a0:R)%:E hPM.
have hSubU v a0 := @restricted_integral_zero_extension_iff R T Leb hLeb U (real_total_integrand v) (a0:R)%:E hUM.
have hA := @real_total_integral_scale R T (mu P) (hm P) _ _ t (hI _ _ ((hSubU _ _).2 ha)).
have hB0 := @real_total_integral_scale R T (mu P) (hm P) _ _ t (hI _ _ ((hSubU _ _).2 hb)).
exists (t*(scale*a)); split.
- apply: (hSubP _ _).1.
  apply: (@measure_integral_almost_equal R T (mu P) (hm P) _ _ _ hA).
  apply: (@measure_almost_everywhere_mono R T (mu P) (hm P) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb P))=> x hx.
  exists ((f (tau x)*deriv P hP i theta x)%:E); rewrite !real_total_integrand_graph.
  by rewrite (@hPsi x i hx) mulrCA.
apply: (hSubP _ _).1.
have e : t*(scale*((-1)^+1*a)) = (-1)^+1*(t*(scale*a)) by ring.
rewrite e in hB0.
apply: (measure_integral_graph_equivalent _ hB0)=> x y.
by rewrite !real_total_integrand_graph /= ePsi hInv mulrA.
Qed.
End InteriorHomothetyWeakDerivative.
