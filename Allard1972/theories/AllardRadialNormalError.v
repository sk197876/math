(** Allard (1972), proof of 5.1(1), p. 445.
    The normal radial term is bounded by the radius.
    Thus the weighted uniform derivative error bounds
    the error in the normal Stieltjes integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground CompactSupportFunctionUP TopologicalBorel
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  ProperMapUP ProperMapComposition MeasureUP MeasureBasic RadonMeasureUP RadonBorelRegularity
  MeasurePushforward PushforwardIntegral
  MeasureDensity RealFiniteDensityIntegral MeasureIntegralUP
  ContinuousRealIntegrandMeasurable ContinuousRadonDensity
  SummableRealFunctionUP PartialFunctionUP MeasurableFunctionUP MeasurableGraphEquivalence
  MeasureIntegralGraphEquivalence PartialFunctionPrecomposition.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardRadialFirstVariation AllardRadialNormalDensity AllardRadialCumulativeMeasures
  AllardRadialCompactError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialNormalError.
Variables (R : realType) (n k : nat).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation u := (@allard_bundle_radius R n k).
Local Notation w := (@radial_normal_term R n k).

Theorem allard_radial_normal_value_error (V : set GB -> \bar R)
    (K : set S) (f : S -> R) (e : R) :
  is_varifold V -> compact K -> compactly_supported_continuous_functions f ->
  0 <= e -> (forall t : S, `|t * f t| <= e) -> (forall t, ~ K t -> f t = 0) ->
  `|radon_value (allard_radial_normal_measure V) f| <=
    e * fine (allard_radial_mass_measure V K).
Proof.
move=> is_V compact_K compact_f e_nonnegative bound_f off_K.
have measure_V := varifold_measure is_V.
have radon_V := varifold_radon is_V.
have continuous_u : continuous u.
  move=> z; exact: (continuous_comp (@grassmann_bundle_point_continuous R n k z)
    (@allard_base_radius_continuous R n z.1)).
have proper_u : is_proper_map u.
  exact: (proper_map_composition (@grassmann_bundle_point_proper R n k)
    (@allard_base_radius_proper R n)).
pose vf z := f (u z) * w z.
have cont_pre : continuous (fun z : GB => (f (u z) : S)).
  by move=> z; exact: continuous_comp (continuous_u z) (compact_f.1 (u z)).
have compact_pre : compact (u @^-1` K) := proper_u K compact_K.
have closed_pre : closed (u @^-1` K).
  exact: compact_closed (@metric_hausdorff R GB) compact_pre.
have vf_off z : ~ (u @^-1` K) z -> vf z = 0.
  by move=> hz; rewrite /vf (off_K (u z) hz) mul0r.
have vf_compact : compactly_supported_continuous_functions vf.
  split.
  - move=> z; apply: (@continuousM R GB (fun y => f (u y)) w z).
    + exact: (cont_pre z).
    + exact: (@allard_radial_normal_term_continuous R n k z).
  - exact: real_function_compact_support_in_closed_set compact_pre closed_pre vf_off.
pose W := measure_with_density V (real_total_integrand w).
have is_W := allard_radial_normal_density is_V.
have measure_W := varifold_measure is_W.
have radon_W := varifold_radon is_W.
have [[_ _] [measure_normal radon_normal]] := allard_radial_cumulative_measures_radon is_V.
have integral_f := @radon_value_integral R S _ measure_normal radon_normal f compact_f.
have measurable_pre (rho : set GB -> \bar R) : is_measure rho -> is_radon_measure rho ->
    is_measure_measurable_function rho (real_total_integrand (fun z : GB => f (u z))).
  move=> measure_rho radon_rho.
  exact (@continuous_real_integrand_measurable R GB rho (fun z => f (u z))
    measure_rho (radon_borel_regular measure_rho radon_rho) (fun z => cont_pre z)).
have graph z v : partial_function_graph (real_total_integrand (fun z : GB => f (u z))) z v <->
    partial_function_graph (partial_function_precompose u (real_total_integrand f)) z v by [].
have pre_measurable := measurable_function_graph_equivalent graph (measurable_pre W measure_W radon_W).
have raw := (@measure_pushforward_integral_iff R GB S W measure_W u _ pre_measurable _).2 integral_f.
have integral_pre := measure_integral_graph_equivalent (fun z v => iff_sym (graph z v)) raw.
have w_nonnegative z : 0 <= w z := (andP (allard_radial_normal_term_bounds z)).1.
have w_measurable := @continuous_real_integrand_measurable R GB V w measure_V
  (radon_borel_regular measure_V radon_V) (@allard_radial_normal_term_continuous R n k).
have integral_vf := (@real_finite_density_integral_iff R GB V W measure_V w
  (fun z => f (u z)) (measure_with_density_laws V _) w_measurable
  (@continuous_radon_density_nonnegative R GB V measure_V w w_nonnegative)
  (measurable_pre V measure_V radon_V) _).1 integral_pre.
have value := @radon_valueP R GB V vf _ integral_vf.
rewrite -value.
apply: (@allard_radon_compact_value_bound R GB V (u @^-1` K) vf e
  measure_V radon_V compact_pre vf_compact e_nonnegative _ vf_off).
move=> z; rewrite /vf normrM (ger0_norm (w_nonnegative z)).
apply: le_trans (ler_wpM2l (normr_ge0 (f (u z))) (andP (allard_radial_normal_term_bounds z)).2) _.
by rewrite mulrC -{1}(ger0_norm (inner_norm_nonnegative (@euclidean_inner_productP R n) z.1))
  -normrM; exact: bound_f (u z).
Qed.

End RadialNormalError.
