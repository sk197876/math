(** Allard (1972), end of the proof of 5.2(2)(b), p. 447.
    Once the signed radial distribution has zero constant,
    test it with t^(-k-1) on an annulus and use the exact
    Stieltjes formula from Federer 2.6.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology normedtype lra ring.
From Federer Require Import RealMetricBackground RealNormUP NormRegularity
  CompactSupportFunctionUP CumulativeIntegrationByParts LebesgueScalarMeasure
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDensity MeasureDensityUP
  MeasureIntegralUP MeasureIntegralAlmostEquality RadonMeasureUP RadonBorelRegularity
  SummableRealFunctionUP SummableRealArithmetic MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableZeroExtension HalfOpenIntervalAgreement TopologicalBorel BorelRegularMeasureUP
  ExtendedRealOrderTopology PartialZeroExtension RealFiniteDensityIntegral.
From Allard Require Import AllardWeakTopology AllardRadialCumulativeTest AllardRadialCumulativeFiniteness
  AllardRadialCumulativeDensity AllardConicalIntervalBalance AllardConicalNormalisedMass AllardConicalPowerDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalNormalisedIdentity.
Variables (R : realType) (k : nat) (b : R) (beta : set (real_line_metric R) -> \bar R).
Local Notation S := (real_line_metric R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation O := [set t : S | 0 < t < b].
Local Notation mass := (@allard_closed_ray_cumulative R beta).
Local Notation mu := (measure_with_density beta (real_total_integrand (fun t : S => Num.max t 0))).
Local Notation nu := (measure_with_density L (real_total_integrand mass)).
Local Notation power t := ((t^+k)^-1).

Local Lemma allard_half_open_lebesgue_agreement (r s : R) (w : S -> R) :
  measure_almost_equal L (real_total_integrand (right_half_open_integrand r s w))
    (real_total_integrand (left_half_open_integrand r s w)).
Proof.
have measure_L := @lebesgue_scalar_is_measure R.
have null := measure_null_union measure_L (lebesgue_scalar_singleton r) (lebesgue_scalar_singleton s).
apply: (@measure_null_subset R S L measure_L _ ([set r] `|` [set s]) _ null).
move=> t fails; apply: contrapT=> outside; apply: fails.
have nr : t != r by apply/eqP=> eq; apply: outside; left.
have ns : t != s by apply/eqP=> eq; apply: outside; right.
exists (right_half_open_integrand r s w t)%:E; rewrite !real_total_integrand_graph; split=> //.
by rewrite /right_half_open_integrand /left_half_open_integrand (lt_neqAle r t) eq_sym nr (lt_neqAle t s) ns.
Qed.

Theorem allard_5_2_2_radial_normalised_identity (r s : R) :
  (0 < k)%N -> 0 < r -> r < s -> s < b -> open O ->
  is_measure beta -> is_radon_measure beta -> beta [set t : S | t < 0] = 0%E ->
  (forall phi : S -> R, norm_class_all_orders hAbs hAbs setT phi -> KC phi -> real_function_support phi `<=` O ->
    radon_value mu phi - k%:R*radon_value nu phi = 0) ->
  power r*mass r = power s*mass s.
Proof.
move=> k0 r0 rs sb open_O measure_beta radon_beta negative_null signed_identity.
have measure_L := @lebesgue_scalar_is_measure R.
pose w := @allard_5_2_2_radial_reciprocal_power R k r.
pose g := left_half_open_integrand r s (fun t : S => k%:R*w t).
pose alpha := measure_with_density L (real_total_integrand g).
have [measure_alpha measurable_g positive_g measurable_alpha value_alpha] :=
  @allard_5_2_2_radial_power_density R k r s k0 r0 rs.
have measurable_beta t : measure_measurable beta [set x : S | x <= t].
  exact: (borel_regular_borel_measurable measure_beta (radon_borel_regular measure_beta radon_beta)
    (@closed_borel_set S _ (@closed_le R t))).
have inside : (`[r,s]%classic : set S) `<=` O.
  move=> t; rewrite /= in_itv /= => /andP [rt ts].
  by change (0 < t < b); rewrite (lt_le_trans r0 rt) (le_lt_trans ts sb).
have signed phi : norm_class_all_orders hAbs hAbs setT phi -> KC phi -> real_function_support phi `<=` O ->
    radon_value mu phi - k%:R*radon_value nu phi = 0*radon_value L phi.
  by rewrite mul0r; exact: signed_identity.
have [I [J [K [int_I int_J _ identity]]]] := @allard_5_2_2_radial_interval_balance R k b 0 beta r s w
  open_O measure_beta radon_beta negative_null signed inside
  (@allard_5_2_2_radial_reciprocal_power_continuous R k r r0).
have right_beta : right_half_open_integrand r s (fun t => t*w t) = right_half_open_integrand r s (fun t => power t).
  apply: funext=> t; rewrite /right_half_open_integrand; case: ifP=> // /andP [rt ts].
  have t0 := lt_trans r0 rt.
  by rewrite /w /allard_5_2_2_radial_reciprocal_power (max_r (ltW rt)) exprSr invfM mulrCA mulfV ?gt_eqF // mulr1.
rewrite right_beta in int_I.
have left_J := measure_integral_almost_equal measure_L int_J (@allard_half_open_lebesgue_agreement r s _).
have scaled_J := real_total_integral_scale measure_L k%:R left_J.
have I_value : k%:R*J = I by lra.
rewrite I_value in scaled_J.
pose h := left_half_open_integrand r s mass.
have measurable_h : is_measure_measurable_function L (real_total_integrand h).
  have measurable_interval := @borel_regular_borel_measurable R S L measure_L
    (lebesgue_scalar_borel_regular R) (`[r,s[%classic : set S) (half_open_interval_borel r s).
  have zero_extension := @measurable_zero_extension R S (extended_real_line R) L measure_L 0%E
    (`[r,s[%classic : set S) _ measurable_interval
    (allard_radial_cumulative_density_measurable measure_beta radon_beta negative_null).
  apply: (measurable_function_graph_equivalent _ zero_extension)=> t z.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph /h /left_half_open_integrand /= in_itv /=.
  by case: ifP=> inside_t; split=> //; [move=> [[_ ->]|[bad _]] //|by left; split|move=> [[bad _]|[_ ->]] //|by right; split].
have multiplication : (fun t : S => k%:R*left_half_open_integrand r s (fun u => mass u*w u) t) = (fun t => h t*g t).
  apply: funext=> t; rewrite /h /g /left_half_open_integrand; case: ifP=> _.
  - by ring.
  - by rewrite !mulr0.
rewrite multiplication in scaled_J.
have int_alpha := (@real_finite_density_integral_iff R S L alpha measure_L g h
  (measure_with_density_laws L _) measurable_g positive_g measurable_h _).2 scaled_J.
apply: (@allard_5_2_2_radial_normalised_mass R k r s alpha beta mass measure_alpha measure_beta
  (ltW rs) measurable_alpha measurable_beta value_alpha).
- by move=> t _ _; exact: (allard_radial_cumulative_finite measure_beta radon_beta negative_null t).1.
- by exists I; split.
Qed.

End ConicalNormalisedIdentity.
