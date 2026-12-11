(** Allard (1972), proof of 5.1(1), p. 445.
    Combine the Stieltjes derivative balance with
    distribution constancy and the support of the
    radius measures. This gives Allard's identity
    with an undifferentiated compact smooth profile. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealMetricBackground RealNormUP NormRegularity NormDifferentialUP NormHigherCurveDerivativeUP
  LebesgueScalarMeasure MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic MeasureDensity MeasurePushforward
  ContinuousRadonDensity CompactSupportFunctionUP CompactSupportFunctionLattice.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardFirstVariationFunctional AllardRadialNormalDensity AllardRadialCumulativeMeasures
  AllardRadialVariationDensity AllardRadialVariationCumulative AllardRadialCumulativeFiniteness
  AllardRadialCumulativeTest AllardRadialCumulativeDensity AllardRadialDerivativeBalance AllardRadialStieltjesIdentity
  AllardRadialWeightedValues AllardRadialSignedDistribution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialDistributionBalance.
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
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation measure_L := (@lebesgue_scalar_is_measure R).
Local Notation C := (@allard_closed_ray_cumulative R).
Local Notation variation := (@total_first_variation R n k).
Local Notation negative_ray := [set t : S | t < 0].
Local Notation cum_density beta := (measure_with_density lambda (real_total_integrand (C beta))).

Definition allard_radial_distribution_term (V : set GB -> \bar R) (eta : E -> E) (i : 'I_5) :=
  match val i with
  | 0%N => cum_density (allard_radial_positive_variation_measure eta (variation V))
  | 1%N => cum_density (allard_radial_negative_variation_measure eta (variation V))
  | 2%N => cum_density (allard_radial_mass_measure V)
  | 3%N => measure_with_density (allard_radial_mass_measure V) (real_total_integrand (fun t : S => Num.max t 0))
  | _ => allard_radial_normal_measure V
  end.

Definition allard_radial_distribution_sign (i : 'I_5) : R :=
  match val i with 0%N => 1 | 1%N => -1 | 2%N => - k%:R | 3%N => 1 | _ => -1 end.

Definition allard_radial_distribution_profile_balance (V : set GB -> \bar R) (eta : E -> E) :=
  (forall i, is_measure (allard_radial_distribution_term V eta i) /\
      is_radon_measure (allard_radial_distribution_term V eta i)) /\
  forall theta : R^o -> R^o, norm_class_all_orders hAbs hAbs setT theta -> KC theta ->
    \sum_(i : 'I_5) allard_radial_distribution_sign i * radon_value (allard_radial_distribution_term V eta i) theta = 0.

Definition allard_radial_scalar_profile_balance (V : set GB -> \bar R) (eta : E -> E) :=
  forall theta : R^o -> R^o, norm_class_all_orders hAbs hAbs setT theta -> KC theta ->
    is_measure_integral lambda (real_total_integrand (fun t : S =>
      (allard_radial_variation_cumulative eta (variation V) t -
        k%:R * C (allard_radial_mass_measure V) t)*theta t))
      (radon_value (allard_radial_normal_measure V) theta -
        radon_value (allard_radial_mass_measure V) (fun t : S => t*theta t))%:E.

Theorem allard_radial_distribution_balance_with_measures (V : set GB -> \bar R) :
  is_varifold V -> is_radon_measure (variation V) ->
  exists eta : E -> E,
    [ /\ forall x, N (eta x) <= 1,
      (forall v, is_measure_measurable_function (variation V)
        (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))),
      allard_radial_polar_representation V eta &
      allard_radial_distribution_profile_balance V eta /\ allard_radial_scalar_profile_balance V eta ].
Proof.
move=> is_V radon_variation.
have [eta [bound_eta measurable_eta represents balance]] := allard_radial_derivative_balance is_V radon_variation.
exists eta; split; [exact bound_eta | exact measurable_eta | exact represents |].
pose mass := allard_radial_mass_measure V.
pose normal := allard_radial_normal_measure V.
pose pos := allard_radial_positive_variation_measure eta (variation V).
pose neg := allard_radial_negative_variation_measure eta (variation V).
pose dpos := cum_density pos.
pose dneg := cum_density neg.
pose dmass := cum_density mass.
pose rweight := measure_with_density mass (real_total_integrand (fun t : S => Num.max t 0)).
have measure_V := varifold_measure is_V.
have measure_variation := total_first_variation_is_measure is_V.
have [[measure_mass radon_mass] [measure_normal radon_normal]] := allard_radial_cumulative_measures_radon is_V.
have [[measure_pos radon_pos] [measure_neg radon_neg]] :=
  allard_radial_variation_measures_radon measure_variation radon_variation bound_eta measurable_eta.
have negative_mass : mass negative_ray = 0%E.
  exact: (@allard_radius_image_negative_null R GB V (@allard_bundle_radius R n k) measure_V
    (fun z => inner_norm_nonnegative P z.1)).
have negative_normal : normal negative_ray = 0%E.
  exact: (@allard_radius_image_negative_null R GB _ (@allard_bundle_radius R n k)
    (varifold_measure (allard_radial_normal_density is_V)) (fun z => inner_norm_nonnegative P z.1)).
have negative_density (w : X -> R) : (forall x, 0 <= w x) ->
    measure_pushforward (@allard_base_radius R n)
      (measure_with_density (variation V) (real_total_integrand w)) negative_ray = 0%E.
  move=> w_nonnegative.
  have hm := @measure_with_density_is_measure R X (variation V) measure_variation _
    (@continuous_radon_density_nonnegative R X (variation V) measure_variation w w_nonnegative).
  exact: (@allard_radius_image_negative_null R X _ (@allard_base_radius R n) hm (inner_norm_nonnegative P)).
have negative_pos : pos negative_ray = 0%E by apply: negative_density=> x; rewrite le_max lexx orbT.
have negative_neg : neg negative_ray = 0%E by apply: negative_density=> x; rewrite le_max lexx orbT.
have [measure_dpos radon_dpos] := allard_radial_cumulative_density_radon measure_pos radon_pos negative_pos.
have [measure_dneg radon_dneg] := allard_radial_cumulative_density_radon measure_neg radon_neg negative_neg.
have [measure_dmass radon_dmass] := allard_radial_cumulative_density_radon measure_mass radon_mass negative_mass.
have zero_dpos := allard_radial_cumulative_density_negative_null measure_pos radon_pos negative_pos.
have zero_dneg := allard_radial_cumulative_density_negative_null measure_neg radon_neg negative_neg.
have zero_dmass := allard_radial_cumulative_density_negative_null measure_mass radon_mass negative_mass.
have [measure_rweight radon_rweight zero_rweight value_rweight] := allard_radial_radius_weight_laws
  measure_mass radon_mass negative_mass.
have mass_radius_value phi : KC phi -> radon_value rweight phi = radon_value mass (fun t : S => t*phi t).
  move=> compact_phi.
  have compact_product : KC (fun t : S => t*phi t).
    split.
    - by move=> t; exact: (@continuousM R S id phi t cvg_id (compact_phi.1 t)).
    - by apply: (@compact_support_unary_operation R S phi _ compact_phi.2)=> t ->; rewrite mulr0.
  exact: (EFin_inj (measure_integral_unique (value_rweight phi compact_phi)
    (radon_value_integral measure_mass radon_mass compact_product))).
pose sign := allard_radial_distribution_sign.
pose gamma := allard_radial_distribution_term V eta.
have finite_family (i : 'I_5) : is_measure (gamma i) /\ is_radon_measure (gamma i) /\ gamma i negative_ray = 0%E.
  by case: i=> [[|[|[|[|[|j]]]]] hi] //; repeat split.
have test_sum phi : (\sum_(i : 'I_5) sign i * radon_value (gamma i) phi) =
  radon_value dpos phi - radon_value dneg phi - k%:R*radon_value dmass phi +
    radon_value rweight phi - radon_value normal phi.
  by rewrite !big_ord_recl big_ord0 /sign /gamma /allard_radial_distribution_sign /allard_radial_distribution_term /=; ring.
have density_value phi : KC phi -> is_measure_integral lambda (real_total_integrand (fun t : S =>
    (allard_radial_variation_cumulative eta (variation V) t - k%:R*C mass t)*phi t))
  (radon_value dpos phi - radon_value dneg phi - k%:R*radon_value dmass phi)%:E.
  move=> compact_phi.
  have p := allard_radial_cumulative_density_value measure_pos radon_pos negative_pos compact_phi.
  have q := allard_radial_cumulative_density_value measure_neg radon_neg negative_neg compact_phi.
  have m := allard_radial_cumulative_density_value measure_mass radon_mass negative_mass compact_phi.
  have h := real_total_integral_subtract measure_L (real_total_integral_subtract measure_L p q)
    (real_total_integral_scale measure_L k%:R m).
  have same : (fun t : S => C pos t * phi t - C neg t * phi t - k%:R * (C mass t * phi t)) =
    (fun t : S => (allard_radial_variation_cumulative eta (variation V) t - k%:R*C mass t)*phi t).
    by apply: funext=> t; rewrite /allard_radial_variation_cumulative /C /pos /neg; ring.
  by rewrite same in h.
have derivative_zero (theta d : R^o -> R^o) : norm_class_all_orders hAbs hAbs setT theta -> KC theta -> KC d ->
    (forall t, has_norm_differential abs abs setT theta t (coef (d t))) ->
    (\sum_(i : 'I_5) sign i * radon_value (gamma i) d) = 0.
  move=> smooth_theta compact_theta compact_d differential_theta.
  have [a [b [ordered off_left off_right]]] := allard_radial_compact_endpoints compact_theta compact_d.
  have d_balance := balance theta d a b ordered smooth_theta compact_theta differential_theta off_left off_right.
  have eq_value := EFin_inj (measure_integral_unique (density_value d compact_d) d_balance).
  by rewrite test_sum (mass_radius_value d compact_d) eq_value; ring.
have signed_zero := @allard_radial_signed_distribution_zero R [the finType of 'I_5] gamma sign
  (fun i => (finite_family i).1) (fun i => (finite_family i).2.1) (fun i => (finite_family i).2.2)
  derivative_zero.
split.
- split; last exact: signed_zero.
  by move=> i; have [hm [hr _]] := finite_family i; split.
move=> theta smooth_theta compact_theta.
have zero := signed_zero theta smooth_theta compact_theta.
rewrite test_sum (mass_radius_value theta compact_theta) in zero.
have value : radon_value dpos theta - radon_value dneg theta - k%:R * radon_value dmass theta =
    radon_value normal theta - radon_value mass (fun t : S => t*theta t) by lra.
by rewrite -value; exact: density_value theta compact_theta.
Qed.

Theorem allard_radial_distribution_balance (V : set GB -> \bar R) :
  is_varifold V -> is_radon_measure (variation V) ->
  exists eta : E -> E,
    [ /\ forall x, N (eta x) <= 1,
      (forall v, is_measure_measurable_function (variation V)
        (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))),
      allard_radial_polar_representation V eta &
      allard_radial_scalar_profile_balance V eta ].
Proof.
move=> is_V radon_V.
have [eta [bound_eta measurable_eta represents [_ tests]]] := allard_radial_distribution_balance_with_measures is_V radon_V.
by exists eta; split.
Qed.

End RadialDistributionBalance.
