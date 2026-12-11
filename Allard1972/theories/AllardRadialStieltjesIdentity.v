(** Allard (1972), proof of 5.1(1), p. 445.
    Transfer the radial variation identity to the
    Stieltjes measures of the three cumulative functions.
    The variation moment is represented by its two
    nonnegative parts. The scalar derivative is supported
    away from the origin at this step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom NormDifferentialUP NormHigherCurveDerivativeUP TensorUP
  RealMetricBackground CompactSupportFunctionUP RealIntegralFunctionalUP
  MeasureUP MeasureBasic RadonMeasureUP RadonBorelRegularity MeasureDensity
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasurableFunctionUP MeasurableGraphEquivalence MeasureStepIntegralIdentification
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  ContinuousRealIntegrandMeasurable ContinuousRadonDensity RealFiniteDensityIntegral
  SummableRealFunctionUP SummableRealArithmetic MeasurePushforward PushforwardIntegral
  MeasurableFiniteRealParts.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardFirstVariation
  AllardFirstVariationFunctional AllardFirstVariationRepresentation
  AllardRadialFirstVariation AllardRadialNormalDensity AllardRadialCumulativeMeasures
  AllardRadialVariationDensity AllardRadialVariationCumulative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialStieltjesIdentity.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation KC := (@compactly_supported_continuous_functions R S).

Local Lemma allard_radial_pullback_integral (D : choiceType) (rho : set D -> \bar R)
    (u : D -> S) (f : S -> R) v :
  is_measure rho ->
  is_measure_measurable_function rho (real_total_integrand (fun x => f (u x))) ->
  is_measure_integral (measure_pushforward u rho) (real_total_integrand f) v ->
  is_measure_integral rho (real_total_integrand (fun x => f (u x))) v.
Proof.
move=> measure_rho measurable_f integral_f.
have graph x a : partial_function_graph (real_total_integrand (fun x => f (u x))) x a <->
    partial_function_graph (partial_function_precompose u (real_total_integrand f)) x a by [].
have measurable_pre := measurable_function_graph_equivalent graph measurable_f.
have h := (@measure_pushforward_integral_iff R D S rho measure_rho u _ measurable_pre v).2 integral_f.
exact: (measure_integral_graph_equivalent (fun x a => iff_sym (graph x a)) h).
Qed.

(** The integral representation of Allard 4.3(2)
    used to define the radial value of the first
    variation on the bounded Borel field kappa. *)
Definition allard_radial_polar_representation (V : set GB -> \bar R) (eta : E -> E) :=
  forall g Dg, is_first_variation_test_field setT g Dg ->
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x : X => @euclidean_inner_product R n (g x) (eta x)))
      (first_variation V Dg)%:E.

Theorem allard_radial_stieltjes_identity (V : set GB -> \bar R) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  exists eta : E -> E,
    [ /\ forall x, N (eta x) <= 1,
      (forall v, is_measure_measurable_function (total_first_variation V)
        (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))),
      allard_radial_polar_representation V eta &
      forall (theta theta' : R^o -> R^o) (Dg : E -> Hom E E) (r : R),
        0 < r -> (forall t : R, 0 <= t < r -> theta t = theta 0) ->
        (forall t, has_norm_differential abs abs setT theta t
          (scalar_coefficient_linear_map (theta' t))) ->
        is_first_variation_test_field setT (fun y => (theta (N y) : R) *: y) Dg ->
        KC theta -> KC theta' -> KC (fun t => t * theta' t + k%:R * theta t) ->
        radon_value (allard_radial_mass_measure V) (fun t => t * theta' t + k%:R * theta t) -
        radon_value (allard_radial_normal_measure V) theta' =
        radon_value (allard_radial_positive_variation_measure eta (total_first_variation V)) theta -
        radon_value (allard_radial_negative_variation_measure eta (total_first_variation V)) theta ].
Proof.
move=> is_V radon_variation.
have measure_V := varifold_measure is_V.
have radon_V := varifold_radon is_V.
pose variation := total_first_variation V.
have measure_variation := total_first_variation_is_measure is_V.
have [eta [bounded_eta _ measurable_eta represents]] := allard_4_3_2 is_V radon_variation.
exists eta; split; [exact bounded_eta | exact measurable_eta | exact represents |].
move=> theta theta' Dg r positive_r constant_theta derivative_theta test_g
  Ktheta Ktheta' Kscale.
pose scale t := t * theta' t + k%:R * theta t.
pose moment := @allard_radial_variation_moment R n eta.
pose positive x := Num.max (moment x) 0.
pose negative x := Num.max (-moment x) 0.
pose normal := @radial_normal_term R n k.
have [[measure_mass radon_mass] [measure_normal radon_normal]] := allard_radial_cumulative_measures_radon is_V.
have [[measure_pos radon_pos] [measure_neg radon_neg]] :=
  allard_radial_variation_measures_radon measure_variation radon_variation bounded_eta measurable_eta.
have [radon_p radon_n] := allard_radial_variation_density_radon
  measure_variation radon_variation measurable_eta bounded_eta.
have meas_moment := allard_radial_variation_moment_measurable measure_variation radon_variation measurable_eta.
have [meas_p meas_n] := measurable_finite_real_parts measure_variation meas_moment.
have fixed_radius_cont := @allard_base_radius_continuous R n.
have bundle_radius_cont : continuous (@allard_bundle_radius R n k).
  move=> z; exact: (continuous_comp (@grassmann_bundle_point_continuous R n k z) (fixed_radius_cont z.1)).
have [integral_V integral_variation] := allard_radial_first_variation_integrals_with_polar_field
  is_V represents positive_r constant_theta derivative_theta test_g.
have mass := @radon_value_integral R S _ measure_mass radon_mass scale Kscale.
have meas_mass := @continuous_real_integrand_measurable R GB V
  (fun z => scale (@allard_bundle_radius R n k z)) measure_V (radon_borel_regular measure_V radon_V)
  (fun z => continuous_comp (bundle_radius_cont z) (Kscale.1 (@allard_bundle_radius R n k z))).
have mass_pullback := allard_radial_pullback_integral measure_V meas_mass mass.
have integrate_part (D : metricType R) (rho : set D -> \bar R)
    (hm : is_measure rho) (hr : is_radon_measure rho) (u : D -> S) (w : D -> R)
    (f : S -> R) a :
    continuous u -> KC f -> (forall x, 0 <= w x) ->
    is_measure_measurable_function rho (real_total_integrand w) ->
    is_radon_measure (measure_with_density rho (real_total_integrand w)) ->
    is_measure_integral (measure_pushforward u (measure_with_density rho (real_total_integrand w)))
      (real_total_integrand f) a ->
    is_measure_integral rho (real_total_integrand (fun x => f (u x) * w x)) a.
  move=> continuous_u Kf nonnegative_w measurable_w radon_w integral_f.
  pose rho_w := measure_with_density rho (real_total_integrand w).
  have nonnegative := @continuous_radon_density_nonnegative R D rho hm w nonnegative_w.
  have measure_w := @measure_with_density_is_measure R D rho hm _ nonnegative.
  have meas_pre := @continuous_real_integrand_measurable R D rho (fun x => f (u x)) hm
    (radon_borel_regular hm hr) (fun x => continuous_comp (continuous_u x) (Kf.1 (u x))).
  have meas_pre_w := @continuous_real_integrand_measurable R D rho_w (fun x => f (u x)) measure_w
    (radon_borel_regular measure_w radon_w) (fun x => continuous_comp (continuous_u x) (Kf.1 (u x))).
  exact: (@real_finite_density_integral_iff R D rho rho_w hm w (fun x => f (u x))
    (measure_with_density_laws rho _) measurable_w nonnegative meas_pre _).1
      (allard_radial_pullback_integral measure_w meas_pre_w integral_f).
have normal_integral := @radon_value_integral R S _ measure_normal radon_normal theta' Ktheta'.
have nonnegative_normal z : 0 <= normal z := (andP (allard_radial_normal_term_bounds z)).1.
have meas_normal := @continuous_real_integrand_measurable R GB V normal measure_V
  (radon_borel_regular measure_V radon_V) (@allard_radial_normal_term_continuous R n k).
have normal_pullback := @integrate_part GB V measure_V radon_V (@allard_bundle_radius R n k)
  normal theta' _ bundle_radius_cont Ktheta' nonnegative_normal meas_normal
  (varifold_radon (allard_radial_normal_density is_V)) normal_integral.
have pos_integral := @radon_value_integral R S _ measure_pos radon_pos theta Ktheta.
have neg_integral := @radon_value_integral R S _ measure_neg radon_neg theta Ktheta.
have nonnegative_pos x : 0 <= positive x by rewrite /positive le_max lexx orbT.
have nonnegative_neg x : 0 <= negative x by rewrite /negative le_max lexx orbT.
have pos_pullback := @integrate_part X variation measure_variation radon_variation (@allard_base_radius R n)
  positive theta _ fixed_radius_cont Ktheta nonnegative_pos
  (measurable_partial_real_embedding measure_variation meas_p) radon_p pos_integral.
have neg_pullback := @integrate_part X variation measure_variation radon_variation (@allard_base_radius R n)
  negative theta _ fixed_radius_cont Ktheta nonnegative_neg
  (measurable_partial_real_embedding measure_variation meas_n) radon_n neg_integral.
have vol := real_total_integral_subtract measure_V mass_pullback normal_pullback.
have delta := real_total_integral_subtract measure_variation pos_pullback neg_pullback.
have vol_eq : (fun z : GB => scale (@allard_bundle_radius R n k z) -
    theta' (@allard_bundle_radius R n k z) * normal z) =
    (fun z : GB => theta' (N z.1) * radial_tangent_term z + k%:R * theta (N z.1)).
  apply: funext=> z.
  change (N z.1 * theta' (N z.1) + k%:R * theta (N z.1) - theta' (N z.1) * normal z =
    theta' (N z.1) * radial_tangent_term z + k%:R * theta (N z.1)).
  rewrite -{1}(allard_radial_tangent_normal_sum z) mulrDl /normal.
  by rewrite (mulrC (radial_normal_term z) _) addrAC addrK (mulrC (radial_tangent_term z) _).
have delta_eq : (fun x : X => theta (@allard_base_radius R n x) * positive x -
    theta (@allard_base_radius R n x) * negative x) = (fun x : X => theta (N x) * moment x).
  by apply: funext=> x; rewrite -mulrBr /positive /negative allard_radial_variation_moment_parts.
rewrite vol_eq in vol.
rewrite delta_eq in delta.
apply: EFin_inj.
exact: (eq_trans (measure_integral_unique vol integral_V)
  (esym (measure_integral_unique delta integral_variation))).
Qed.

End AllardRadialStieltjesIdentity.
