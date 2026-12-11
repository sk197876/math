(** Allard (1972), proof of 5.1(1), p. 445.
    Test the signed radial distribution on the actual half-open
    annulus. This gives the two Radon terms and the ordinary
    Lebesgue integral of the cumulative moment and mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealMetricBackground LebesgueScalarMeasure CumulativeIntegrationByParts
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDensity MeasureDensityUP MeasureDensityNullSets MeasurePushforward
  RadonMeasureUP RadonBorelRegularity MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  ContinuousRadonDensity RealFiniteDensityIntegral CompactSupportFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci MeasurableRealEmbedding MeasurableGraphEquivalence
  BorelFunctionUP BorelRegularMeasureUP BVCurveMeasurable MeasurableFiniteRealParts.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardFirstVariationFunctional
  AllardRadialNormalDensity AllardRadialCumulativeMeasures AllardRadialVariationCumulative
  AllardRadialCumulativeTest AllardRadialCumulativeFiniteness AllardRadialCumulativeDensity AllardRadialDerivativeCumulative
  AllardRadialDistributionBalance AllardRadialCompactApproximation AllardRadialHalfOpenIdentity
  AllardRadialHalfOpenBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialIntervalBalance.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation measure_L := (@lebesgue_scalar_is_measure R).
Variables (V : set GB -> \bar R) (eta : E -> E).
Local Notation variation := (total_first_variation V).
Local Notation mass := (allard_radial_mass_measure V).
Local Notation normal := (allard_radial_normal_measure V).
Local Notation pos := (allard_radial_positive_variation_measure eta variation).
Local Notation neg := (allard_radial_negative_variation_measure eta variation).
Local Notation C := (@allard_closed_ray_cumulative R).
Local Notation D beta := (measure_with_density lambda (real_total_integrand (C beta))).
Local Notation radius := (fun t : S => Num.max t 0).
Local Notation radius_weight := (measure_with_density mass (real_total_integrand radius)).
Local Notation moment t := (allard_radial_variation_cumulative eta variation t).
Local Notation neg_ray := [set t : S | t < 0].

Theorem allard_radial_distribution_interval_balance (r s : R) (w : S -> R) :
  is_varifold V -> is_radon_measure variation ->
  (forall x, N (eta x) <= 1) ->
  (forall v, is_measure_measurable_function variation
    (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))) ->
  allard_radial_distribution_profile_balance V eta -> 0 < r ->
  compactly_supported_continuous_functions w ->
  exists I K M : R,
    [ /\ is_measure_integral lambda
       (real_total_integrand (left_half_open_integrand r s (fun t => w t*(moment t-k%:R*C mass t)))) I%:E,
      is_measure_integral mass
        (real_total_integrand (right_half_open_integrand r s (fun t : S => t*w t))) K%:E,
      is_measure_integral normal (real_total_integrand (right_half_open_integrand r s w)) M%:E &
      I+K-M = 0 ].
Proof.
move=> is_V radon_Vdelta bounded_eta meas_eta [terms smooth_identity] r0 compact_w.
pose beta := allard_radial_distribution_term V eta.
pose sign := @allard_radial_distribution_sign R k.
pose g := right_half_open_integrand r s w.
have signed_continuous := @allard_radial_extend_compact_signed_identity R [the finType of 'I_5] beta sign
  (fun i => (terms i).1) (fun i => (terms i).2) smooth_identity.
have [integral_terms zero_sum] := @allard_radial_half_open_signed_identity R [the finType of 'I_5]
  beta sign (fun i => (terms i).1) (fun i => (terms i).2) r s w signed_continuous compact_w.
have p0 : is_measure_integral (D pos) (real_total_integrand g) (radon_value (D pos) g)%:E :=
  integral_terms (@Ordinal 5 0 erefl).
have q0 : is_measure_integral (D neg) (real_total_integrand g) (radon_value (D neg) g)%:E :=
  integral_terms (@Ordinal 5 1 erefl).
have m0 : is_measure_integral (D mass) (real_total_integrand g) (radon_value (D mass) g)%:E :=
  integral_terms (@Ordinal 5 2 erefl).
have w0 : is_measure_integral radius_weight (real_total_integrand g) (radon_value radius_weight g)%:E :=
  integral_terms (@Ordinal 5 3 erefl).
have n0 : is_measure_integral normal (real_total_integrand g) (radon_value normal g)%:E :=
  integral_terms (@Ordinal 5 4 erefl).
have [[measure_mass radon_mass] _] := allard_radial_cumulative_measures_radon is_V.
have measure_Vdelta := total_first_variation_is_measure is_V.
have [[measure_pos radon_pos] [measure_neg radon_neg]] :=
  allard_radial_variation_measures_radon measure_Vdelta radon_Vdelta bounded_eta meas_eta.
have negative_mass : mass neg_ray = 0%E.
  exact: (@allard_radius_image_negative_null R GB V (@allard_bundle_radius R n k)
    (varifold_measure is_V) (fun z => inner_norm_nonnegative P z.1)).
have negative_density (f : X -> R) : (forall x, 0 <= f x) ->
    measure_pushforward (@allard_base_radius R n)
      (measure_with_density variation (real_total_integrand f)) neg_ray = 0%E.
  move=> f0.
  have hm := @measure_with_density_is_measure R X variation measure_Vdelta _
    (@continuous_radon_density_nonnegative R X variation measure_Vdelta f f0).
  exact: (@allard_radius_image_negative_null R X _ (@allard_base_radius R n) hm (inner_norm_nonnegative P)).
have negative_pos : pos neg_ray = 0%E by apply: negative_density=> x; rewrite le_max lexx orbT.
have negative_neg : neg neg_ray = 0%E by apply: negative_density=> x; rewrite le_max lexx orbT.
have borel_g : is_borel_function (g : S -> S) := @allard_radial_half_open_borel R r s w compact_w.1.
have measurable_g (rho : set S -> \bar R) : is_measure rho -> is_borel_regular_measure rho ->
    is_measure_measurable_function rho (real_total_integrand g).
  move=> hm hr.
  have measurable := @borel_map_measure_measurable R S S rho g hm hr borel_g.
  apply: (measurable_function_graph_equivalent _ (measurable_total_real_embedding hm measurable))=> t z.
  by rewrite real_total_integrand_graph.
have meas_gl := measurable_g lambda measure_L (lebesgue_scalar_borel_regular R).
have transport rho : is_measure rho -> is_radon_measure rho -> rho neg_ray = 0%E ->
    is_measure_integral (D rho) (real_total_integrand g) (radon_value (D rho) g)%:E ->
    is_measure_integral lambda (real_total_integrand (fun t => g t * C rho t)) (radon_value (D rho) g)%:E.
  move=> hm hr zero_rho original.
  have positive : measure_almost_everywhere lambda (partial_extended_nonnegative_locus (real_total_integrand (C rho))).
    apply: (measure_almost_everywhere_mono measure_L _ (measure_almost_everywhere_true measure_L))=> t _.
    exists (C rho t)%:E; split; first by rewrite real_total_integrand_graph.
    by rewrite lee_fin; exact (@allard_closed_ray_cumulative_nonnegative R rho hm hr zero_rho t).
  exact: ((@real_finite_density_integral_iff R S lambda (D rho) measure_L (C rho) g
    (measure_with_density_laws lambda _) (allard_radial_cumulative_density_measurable hm hr zero_rho) positive meas_gl _).1 original).
have ip := transport pos measure_pos radon_pos negative_pos p0.
have iq := transport neg measure_neg radon_neg negative_neg q0.
have im := transport mass measure_mass radon_mass negative_mass m0.
have integral_I := real_total_integral_subtract measure_L (real_total_integral_subtract measure_L ip iq)
  (real_total_integral_scale measure_L k%:R im).
have product : (fun t : S => g t*C pos t - g t*C neg t-k%:R*(g t*C mass t)) =
    right_half_open_integrand r s (fun t => w t*(moment t-k%:R*C mass t)).
  apply: funext=> t; rewrite /g /right_half_open_integrand /allard_radial_variation_cumulative.
  case: ifP=> _.
  - change (w t*C pos t - w t*C neg t-k%:R*(w t*C mass t) =
      w t*(C pos t-C neg t-k%:R*C mass t)).
    by rewrite !mulrBr (mulrCA (k%:R) (w t) (C mass t)).
  - by rewrite !mul0r !mulr0 !subrr.
rewrite product in integral_I.
have agree : measure_almost_everywhere lambda (partial_function_agreement
    (real_total_integrand (right_half_open_integrand r s (fun t => w t*(moment t-k%:R*C mass t))))
    (real_total_integrand (left_half_open_integrand r s (fun t => w t*(moment t-k%:R*C mass t))))).
  have null := @measure_null_union R S lambda measure_L [set r] [set s]
    (lebesgue_scalar_singleton r) (lebesgue_scalar_singleton s).
  apply: (@measure_null_subset R S lambda measure_L _ _ _ null)=> t outside.
  have endpoints : t = r \/ t = s.
    case: (eqVneq t r)=> [->|tr]; first by left.
    case: (eqVneq t s)=> [->|ts]; first by right.
    exfalso; apply: outside.
    pose f t' := w t'*(moment t'-k%:R*C mass t').
    exists (right_half_open_integrand r s f t)%:E; rewrite !real_total_integrand_graph; split=> //.
    have r_lt : (r < t) = (r <= t) by rewrite lt_neqAle eq_sym tr.
    have t_lt : (t < s) = (t <= s) by rewrite lt_neqAle ts.
    by rewrite /left_half_open_integrand /right_half_open_integrand r_lt t_lt.
  by case: endpoints; [move=> ->; left | move=> ->; right].
have left_integral := measure_integral_almost_equal measure_L integral_I agree.
have nn_radius t : 0 <= radius t by rewrite le_max lexx orbT.
have positive_radius := @continuous_radon_density_nonnegative R S mass measure_mass radius nn_radius.
have integral_K := (@real_finite_density_integral_iff R S mass radius_weight measure_mass radius g
  (measure_with_density_laws mass _) (@continuous_radon_density_measurable R S mass measure_mass radon_mass radius
    (@finite_real_positive_part_continuous R)) positive_radius
  (measurable_g mass measure_mass (radon_borel_regular measure_mass radon_mass)) _).1 w0.
have radius_profile : (fun t => g t*radius t) = right_half_open_integrand r s (fun t : S => t*w t).
  apply: funext=> t; rewrite /g /right_half_open_integrand.
  case: ifP=> [/andP [rt _]|_]; last by rewrite mul0r.
  by rewrite (max_l (ltW (lt_trans r0 rt))) mulrC.
rewrite radius_profile in integral_K.
exists (radon_value (D pos) g-radon_value (D neg) g-k%:R*radon_value (D mass) g),
  (radon_value radius_weight g), (radon_value normal g); split=> //.
rewrite !big_ord_recl big_ord0 /beta /sign /allard_radial_distribution_sign /allard_radial_distribution_term /= in zero_sum.
lra.
Qed.

End RadialIntervalBalance.
