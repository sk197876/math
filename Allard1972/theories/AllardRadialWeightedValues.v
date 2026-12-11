(** Allard (1972), proof of 5.1(1), p. 445.
    Identify the two kinds of weighted measure
    in the scalar distribution with their actual
    integrals. The factor t on the radial measure
    is nonnegative on its carrying half-line. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure EuclideanLebesgueHaar
  StieltjesDaniellIntegral NormMetricScaleContinuity CompactSupportFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialExtendedOrderLoci
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDensity MeasureSubsetIntegral
  MeasureDensityNullSets MeasureIntegralUP MeasureIntegralAlmostEquality RealFiniteDensityIntegral
  MeasureBoundGraphEquivalence ExtendedRealOrderTopology
  ContinuousRealIntegrandMeasurable ContinuousRadonDensity RadonMeasureUP RadonBorelRegularity
  BorelRegularMeasureUP SummableRealFunctionUP MeasurableFiniteRealParts.
From Allard Require Import AllardWeakTopology AllardRadialCumulativeFiniteness
  AllardRadialCumulativeTest AllardRadialCumulativeDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialWeightedValues.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation measure_lambda := (@lebesgue_scalar_is_measure R).
Variable beta : set S -> \bar R.
Hypotheses (measure_beta : is_measure beta) (radon_beta : is_radon_measure beta).
Hypothesis negative_null : beta [set x : S | x < 0] = 0%E.
Local Notation g := (@allard_closed_ray_cumulative R beta).
Local Notation density := (measure_with_density lambda (real_total_integrand g)).
Local Notation radius := (fun t : S => Num.max t 0).
Local Notation radial_weight := (measure_with_density beta (real_total_integrand radius)).

Lemma allard_radial_cumulative_density_negative_null : density [set t : S | t < 0] = 0%E.
Proof.
pose A := [set t : S | t < 0].
rewrite (measure_with_density_laws lambda (real_total_integrand g) A) /measure_subset_upper_integral.
have equivalent t v : partial_function_graph (partial_function_zero_extension 0%E A (real_total_integrand g)) t v <->
    partial_function_graph (partial_function_total (fun _ : S => (0%:E : extended_real_line R))) t v.
  rewrite partial_function_zero_extension_graph real_total_integrand_graph.
  change (((A t /\ (g t)%:E = v) \/ (~ A t /\ v = 0%E)) <-> 0%E = v).
  case: (pselect (A t))=> ht.
  - have h0 := (allard_radial_cumulative_finite measure_beta radon_beta negative_null t).2 ht.
    by rewrite /g /allard_closed_ray_cumulative h0; split; [move=> [[_ h]|[outside _]] | move=> h; left; split].
  - split.
    + move=> [[inside _]|[_ ->]]; first exact: False_ind _ (ht inside).
      by [].
    + by move=> <-; right; split.
rewrite (measure_upper_integral_graph_equivalent lambda equivalent).
exact: measure_upper_extended_zero measure_lambda.
Qed.

Theorem allard_radial_cumulative_density_value (phi : S -> R) :
  KC phi -> is_measure_integral lambda (real_total_integrand (fun t : S => g t * phi t))
    (radon_value density phi)%:E.
Proof.
move=> compact_phi.
have [measure_density radon_density] := allard_radial_cumulative_density_radon measure_beta radon_beta negative_null.
have original := radon_value_integral measure_density radon_density compact_phi.
have measurable_phi := @continuous_real_integrand_measurable R S lambda phi measure_lambda
  (lebesgue_scalar_borel_regular R) compact_phi.1.
have nonnegative_g : measure_almost_everywhere lambda (partial_extended_nonnegative_locus (real_total_integrand g)).
  apply: (measure_almost_everywhere_mono measure_lambda _ (measure_almost_everywhere_true measure_lambda))=> t _.
  exists (g t)%:E; split; first by apply/real_total_integrand_graph.
  rewrite lee_fin.
  exact: (@allard_closed_ray_cumulative_nonnegative R beta measure_beta radon_beta negative_null t).
have weighted := (@real_finite_density_integral_iff R S lambda density measure_lambda g phi
  (measure_with_density_laws lambda (real_total_integrand g))
  (allard_radial_cumulative_density_measurable measure_beta radon_beta negative_null) nonnegative_g measurable_phi _).1 original.
have commuted : (fun t : S => phi t * g t) = (fun t : S => g t * phi t).
  by apply: funext=> t; rewrite (mulrC (phi t) (g t)).
by rewrite commuted in weighted.
Qed.

Theorem allard_radial_radius_weight_laws :
  [ /\ is_measure radial_weight, is_radon_measure radial_weight,
    radial_weight [set x : S | x < 0] = 0%E &
    forall phi : S -> R, KC phi -> is_measure_integral beta
      (real_total_integrand (fun t : S => t*phi t)) (radon_value radial_weight phi)%:E ].
Proof.
have continuous_radius : continuous (radius : S -> S) := @finite_real_positive_part_continuous R.
have nonnegative_radius t : 0 <= radius t by rewrite le_max lexx orbT.
have positive := @continuous_radon_density_nonnegative R S beta measure_beta radius nonnegative_radius.
have measure_weight := measure_with_density_is_measure measure_beta positive.
have [open_layers compact_superset cover_layers] := @real_interval_cover R.
pose W := @real_interval_sequence R.
have compact_choice j : exists K : set S, compact K /\ W j `<=` K.
  by have [K compact_K subset_K] := compact_superset j; exists K.
have [K compact_K] := choice compact_choice.
have cover_W : setT `<=` \bigcup_j W j.
  by move=> x _; have [j hx] := cover_layers x; exists j.
have cover_K : setT `<=` \bigcup_j K j.
  by move=> x /cover_W [j _ hx]; exists j=> //; exact: (compact_K j).2 x hx.
have radon_weight := @continuous_radon_density_radon R S beta measure_beta radon_beta radius continuous_radius
  nonnegative_radius K W (fun j => (compact_K j).1) open_layers (fun j => (compact_K j).2) cover_K cover_W.
split; [exact measure_weight | exact radon_weight | |].
- exact: (measure_density_null_set measure_beta (measure_with_density_laws beta (real_total_integrand radius)) negative_null).
- move=> phi compact_phi.
  have original := radon_value_integral measure_weight radon_weight compact_phi.
  have test_meas := @continuous_real_integrand_measurable R S beta phi measure_beta
    (radon_borel_regular measure_beta radon_beta) compact_phi.1.
  have weighted := (@real_finite_density_integral_iff R S beta radial_weight measure_beta radius phi
    (measure_with_density_laws beta (real_total_integrand radius))
    (@continuous_radon_density_measurable R S beta measure_beta radon_beta radius continuous_radius)
    positive test_meas _).1 original.
  apply: (measure_integral_almost_equal measure_beta weighted).
  apply: (@measure_null_subset R S beta measure_beta _ [set x : S | x < 0] _ negative_null).
  move=> t outside; change (t < 0); rewrite ltNge; apply/negP=> nonnegative_t.
  apply: outside; exists ((t*phi t)%:E); split.
  + by rewrite real_total_integrand_graph (max_l nonnegative_t) mulrC.
  + by rewrite real_total_integrand_graph.
Qed.

Lemma allard_radial_compact_endpoints (f g0 : S -> R) : KC f -> KC g0 ->
  exists a b : R, [ /\ a < b,
    (forall t : R, t <= a -> f t = 0 /\ g0 t = 0) &
    (forall t : R, b <= t -> f t = 0 /\ g0 t = 0) ].
Proof.
move=> compact_f compact_g.
have compact_both := compactU compact_f.2 compact_g.2.
have [M bounded] := @compact_real_bounded R _ compact_both.
pose B := Num.max 1 M+1.
have M_max : M <= Num.max 1 M by rewrite le_max lexx orbT.
have large_M : M < B by rewrite /B; apply: le_lt_trans M_max _; rewrite ltrDl ltr01.
have nonnegative_max : 0 <= Num.max 1 M by rewrite le_max ler01.
have positive_B : 0 < B by rewrite /B; lra.
have vanish t : M < `|t| -> f t = 0 /\ g0 t = 0.
  move=> outside; have not_both : ~ (real_function_support f `|` real_function_support g0) t.
    by move=> inside; move: (lt_le_trans outside (bounded t inside)); rewrite ltxx.
  split; apply: real_function_zero_off_support=> inside; apply: not_both; [by left | by right].
exists (-B), B; split; first by rewrite ltrNl; lra.
- move=> t ht; apply: vanish; have t0 : t <= 0 by lra.
  rewrite ler0_norm //; lra.
- move=> t ht; apply: vanish; rewrite ger0_norm; lra.
Qed.

End RadialWeightedValues.
