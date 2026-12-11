(** Allard (1972), proof of 5.2(2)(b), p. 447.
    For a radial test of the cone cut, the tangential
    radius equals the full radius almost everywhere.
    The vanishing first variation therefore gives
    the scalar test identity for the radial measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom RealMetricBackground NormDifferentialUP NormHigherCurveDerivativeUP
  MeasureUP MeasureBasic MeasurePushforward PushforwardIntegral MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasurableGraphEquivalence ContinuousRealIntegrandMeasurable RadonBorelRegularity
  PartialFunctionUP PartialFunctionPrecomposition SummableRealFunctionUP CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardFirstVariation
  AllardFirstVariationFunctional AllardRadialFirstVariation AllardRadialCumulativeMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalRadialVariation.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation S := (real_line_metric R).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation radius := (@allard_bundle_radius R n k).
Local Notation KC := (@compactly_supported_continuous_functions R S).

Lemma allard_5_2_2_tangent_radius (z : GB) :
  (set_val z.2 : Hom E E) z.1 = z.1 -> radial_tangent_term z = N z.1.
Proof.
move=> tangent; rewrite /radial_tangent_term tangent.
case: (eqVneq (N z.1) 0)=> [->|nonzero]; first by rewrite invr0 mul0r.
by rewrite expr2 mulrA mulVf // mul1r.
Qed.

Theorem allard_5_2_2_radial_variation_zero (V : set GB -> \bar R)
    (theta derivative : R^o -> R^o) (Dg : E -> Hom E E) (r : R) :
  is_varifold V -> 0 < r -> (forall t : R, 0 <= t < r -> theta t = theta 0) ->
  (forall t, has_norm_differential abs abs setT theta t (scalar_coefficient_linear_map (derivative t))) ->
  is_first_variation_test_field setT (fun y => (theta (N y) : R) *: y) Dg ->
  measure_almost_everywhere V [set z : GB | (set_val z.2 : Hom E E) z.1 = z.1] ->
  first_variation V Dg = 0 ->
  let q (t : S) := t*derivative t+k%:R*theta t in
  KC q -> radon_value (allard_radial_mass_measure V) q = 0.
Proof.
move=> is_V r0 constant_theta differential_theta test_g radial zero q compact_q.
have measure_V := varifold_measure is_V.
have [[measure_mass radon_mass] _] := allard_radial_cumulative_measures_radon is_V.
have integral := first_variation_integral is_V test_g.
rewrite zero in integral.
have integrated : is_measure_integral V (real_total_integrand (fun z : GB => q (radius z))) 0%E.
  apply: (measure_integral_almost_equal measure_V integral).
  apply: (measure_almost_everywhere_mono measure_V _ radial)=> z tangent.
  exists (q (radius z))%:E; rewrite !real_total_integrand_graph; split=> //.
  by rewrite (allard_radial_divergence r0 constant_theta differential_theta test_g)
    (allard_5_2_2_tangent_radius tangent) /q /allard_bundle_radius /allard_base_radius mulrC.
have continuous_radius : continuous radius.
  move=> z; exact: (continuous_comp (@grassmann_bundle_point_continuous R n k z)
    (@allard_base_radius_continuous R n z.1)).
have measurable_q := @continuous_real_integrand_measurable R GB V (fun z => q (radius z)) measure_V
  (radon_borel_regular measure_V (varifold_radon is_V))
  (fun z => continuous_comp (@continuous_radius z) (compact_q.1 (radius z))).
have graph x a : partial_function_graph (real_total_integrand (fun z => q (radius z))) x a <->
    partial_function_graph (partial_function_precompose radius (real_total_integrand q)) x a by [].
have measurable_pre := measurable_function_graph_equivalent graph measurable_q.
have transport := (@measure_pushforward_integral_iff R GB S V measure_V radius (real_total_integrand q)
  measurable_pre 0%E).1 (measure_integral_graph_equivalent graph integrated).
have direct := radon_value_integral measure_mass radon_mass compact_q.
exact: EFin_inj (measure_integral_unique direct transport).
Qed.

End ConicalRadialVariation.
