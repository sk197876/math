(** Allard (1972), proof of 5.1(1), p. 445.
    Substitute the closed-ray cumulative functions
    by integration by parts in the radial identity.
    This is the identity making the derivative of
    Allard's scalar distribution vanish. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealMetricBackground RealNormUP NormRegularity NormDifferentialUP NormHigherCurveDerivativeUP
  LebesgueScalarMeasure MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic MeasureDensity MeasurePushforward
  ContinuousRadonDensity CompactSupportFunctionUP CompactSupportFunctionLattice.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardFirstVariationFunctional AllardRadialFirstVariation AllardRadialNormalDensity
  AllardRadialCumulativeMeasures AllardRadialVariationDensity AllardRadialVariationCumulative
  AllardRadialScalarRegularity AllardRadialGeneralProfile AllardRadialStieltjesIdentity AllardRadialCumulativeFiniteness
  AllardRadialCumulativeTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialDerivativeBalance.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation M := (@allard_radial_mass_measure R n k).
Local Notation Xi := (@allard_radial_normal_measure R n k).
Local Notation C := (@allard_closed_ray_cumulative R).
Local Notation variation := (@total_first_variation R n k).

Theorem allard_radial_derivative_balance (V : set GB -> \bar R) :
  is_varifold V -> is_radon_measure (variation V) ->
  exists eta : E -> E,
    [ /\ forall x, N (eta x) <= 1,
      (forall v, is_measure_measurable_function (variation V)
        (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))),
      allard_radial_polar_representation V eta &
      forall (theta derivative : R^o -> R^o) (a b : R),
        a < b -> norm_class_all_orders hAbs hAbs setT theta -> KC theta ->
        (forall t, has_norm_differential abs abs setT theta t (coef (derivative t))) ->
        (forall t : R, t <= a -> theta t = 0 /\ derivative t = 0) ->
        (forall t : R, b <= t -> theta t = 0 /\ derivative t = 0) ->
        is_measure_integral (@lebesgue_scalar_measure R) (real_total_integrand
          (fun t : S => (allard_radial_variation_cumulative eta (variation V) t-k%:R*C (M V) t)*derivative t))
          (radon_value (Xi V) derivative-radon_value (M V) (fun t : S => t*derivative t))%:E ].
Proof.
move=> is_V radon_variation.
have [eta [bound_eta measurable_eta represents radial_identity]] := allard_radial_general_profile_identity is_V radon_variation.
exists eta; split; [exact bound_eta | exact measurable_eta | exact represents |].
move=> theta derivative a b ordered smooth_theta compact_theta differential_theta off_left off_right.
pose mass := M V.
pose normal := Xi V.
pose pos := allard_radial_positive_variation_measure eta (variation V).
pose neg := allard_radial_negative_variation_measure eta (variation V).
have measure_V := varifold_measure is_V.
have measure_variation := total_first_variation_is_measure is_V.
have [[measure_mass radon_mass] [_ _]] := allard_radial_cumulative_measures_radon is_V.
have [[measure_pos radon_pos] [measure_neg radon_neg]] :=
  allard_radial_variation_measures_radon measure_variation radon_variation bound_eta measurable_eta.
have negative_mass : mass [set t : S | t < 0] = 0%E.
  exact: (@allard_radius_image_negative_null R GB V (@allard_bundle_radius R n k) measure_V
    (fun z => inner_norm_nonnegative P z.1)).
have negative_density (w : X -> R) :
    (forall x, 0 <= w x) ->
    measure_pushforward (@allard_base_radius R n)
      (measure_with_density (variation V) (real_total_integrand w)) [set t : S | t < 0] = 0%E.
  move=> w_nonnegative.
  have density_measure := @measure_with_density_is_measure R X (variation V) measure_variation _
    (@continuous_radon_density_nonnegative R X (variation V) measure_variation w w_nonnegative).
  exact: (@allard_radius_image_negative_null R X _ (@allard_base_radius R n) density_measure
    (inner_norm_nonnegative P)).
have negative_pos : pos [set t : S | t < 0] = 0%E.
  by apply: negative_density=> x; rewrite le_max lexx orbT.
have negative_neg : neg [set t : S | t < 0] = 0%E.
  by apply: negative_density=> x; rewrite le_max lexx orbT.
have parts beta : is_measure beta -> is_radon_measure beta -> beta [set t : S | t < 0] = 0%E ->
    is_measure_integral (@lebesgue_scalar_measure R) (real_total_integrand
      (fun t : S => C beta t*derivative t)) (-radon_value beta theta)%:E.
  move=> measure_beta radon_beta negative_beta.
  exact: (@allard_radial_cumulative_test_integral R beta theta derivative a b measure_beta radon_beta
    negative_beta ordered smooth_theta compact_theta differential_theta off_left off_right).
have i_mass := parts _ measure_mass radon_mass negative_mass.
have i_pos := parts _ measure_pos radon_pos negative_pos.
have i_neg := parts _ measure_neg radon_neg negative_neg.
have measure_L := lebesgue_scalar_is_measure R.
have integral_v := real_total_integral_subtract measure_L
  (real_total_integral_subtract measure_L i_pos i_neg) (real_total_integral_scale measure_L k%:R i_mass).
have integrands : (fun t : S => C pos t*derivative t - C neg t*derivative t - k%:R*(C mass t*derivative t)) =
    (fun t : S => (allard_radial_variation_cumulative eta (variation V) t-k%:R*C mass t)*derivative t).
  by apply: funext=> t; rewrite /allard_radial_variation_cumulative /C /pos /neg; ring.
have [compact_derivative _] := allard_radial_compact_scalar_bounds smooth_theta compact_theta differential_theta.
have compact_product : KC (fun t : S => t*derivative t).
  split.
  - move=> t; exact: (@continuousM R S id derivative t cvg_id (compact_derivative.1 t)).
  - by apply: (compact_support_unary_operation compact_derivative.2)=> t ->; rewrite mulr0.
have h := radial_identity theta derivative smooth_theta compact_theta differential_theta.
rewrite (radon_value_add measure_mass radon_mass compact_product
    (compactly_supported_real_scale k%:R compact_theta))
  (radon_value_scale k%:R measure_mass radon_mass compact_theta) in h.
have value : -radon_value pos theta-(-radon_value neg theta)-k%:R*(-radon_value mass theta) =
    radon_value normal derivative-radon_value mass (fun t : S => t*derivative t).
  change (radon_value mass (fun t : S => t*derivative t)+k%:R*radon_value mass theta-
    radon_value normal derivative = radon_value pos theta-radon_value neg theta) in h.
  lra.
by rewrite integrands value in integral_v.
Qed.

End RadialDerivativeBalance.
