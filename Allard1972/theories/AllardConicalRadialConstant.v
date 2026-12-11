(** Allard (1972), proof of 5.2(2)(b), p. 447.
    Test the radial distribution on (r/2,r]. The two positive
    terms are bounded using the growth of the cumulative mass.
    Dividing by the interval length bounds the distributional
    constant by (k+2) M r^k. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology normedtype lra ring.
From Federer Require Import RealMetricBackground RealNormUP NormRegularity
  CompactSupportFunctionUP CumulativeIntegrationByParts RealOrderTriangle
  LebesgueScalarMeasure EuclideanLebesgueBoxes ExtendedRealOrderTopology TopologicalBorel
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  BorelRegularMeasureUP MeasureDensity MeasureCharacteristicIntegral SummableRealFunctionUP
  RealTotalCharacteristicBounds MeasureNonnegativeLowerIntegral.
From Allard Require Import AllardWeakTopology AllardRadialCumulativeTest AllardRadialCumulativeFiniteness
  AllardRadialCumulativeDensity AllardConicalIntervalBalance AllardConicalConstantZero.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalRadialConstant.
Variables (R : realType) (k : nat) (b d M : R) (beta : set (real_line_metric R) -> \bar R).
Local Notation S := (real_line_metric R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation O := [set t : S | 0 < t < b].
Local Notation mass := (@allard_closed_ray_cumulative R beta).
Local Notation mu := (measure_with_density beta (real_total_integrand (fun t : S => Num.max t 0))).
Local Notation nu := (measure_with_density L (real_total_integrand mass)).

Theorem allard_5_2_2_radial_distribution_zero :
  (0 < k)%N -> 0 < b -> 0 < M -> open O ->
  is_measure beta -> is_radon_measure beta -> beta [set t : S | t < 0] = 0%E ->
  (forall r, 0 < r < b -> mass r <= M*r^+k) ->
  (forall phi : S -> R, norm_class_all_orders hAbs hAbs setT phi -> KC phi ->
    real_function_support phi `<=` O -> radon_value mu phi - k%:R*radon_value nu phi = d*radon_value L phi) ->
  d = 0.
Proof.
move=> k0 b0 M0 open_O measure_beta radon_beta negative_null mass_bound signed_identity.
have measure_L := @lebesgue_scalar_is_measure R.
have coefficient0 : 0 <= (k%:R+2)*M by rewrite mulr_ge0 ?addr_ge0 ?ler0n ?ltW.
apply: (@allard_5_2_2_radial_constant_zero R k b d ((k%:R+2)*M) k0 b0 coefficient0).
move=> r /andP [r0 rb].
pose a := r/2.
pose I := [set t : S | a < t /\ t <= r].
have a0 : 0 < a by rewrite /a divr_gt0 ?ltr0n.
have ar : a < r.
  by rewrite /a ltr_pdivrMr ?ltr0n // -[r in ltLHS]mulr1 ltr_pM2l ?ltr1n.
have inside : (`[a,r]%classic : set S) `<=` O.
  move=> t; rewrite /= in_itv /= => /andP [at' tr].
  by change (0 < t < b); rewrite (lt_le_trans a0 at') (le_lt_trans tr rb).
have [h [j [ell [int_beta int_mass int_one balance]]]] :=
  @allard_5_2_2_radial_interval_balance R k b d beta a r (fun _ => 1)
    open_O measure_beta radon_beta negative_null signed_identity inside (fun _ => cvg_cst _).
have meas_beta_I : measure_measurable beta I.
  apply: (@lower_closed_rays_right_interval R beta measure_beta)=> t.
  exact: (@borel_regular_borel_measurable R S beta measure_beta
    (radon_borel_regular measure_beta radon_beta) _
    (@closed_borel_set S _ (@closed_le R t))).
have meas_L_I : measure_measurable L I.
  apply: (@lower_closed_rays_right_interval R L measure_L)=> t.
  exact: (@borel_regular_borel_measurable R S L measure_L
    (lebesgue_scalar_borel_regular R) _
    (@closed_borel_set S _ (@closed_le R t))).
have mass_I : L I = (r-a)%:E.
  apply/le_anti/andP; split.
  - have hsub : I `<=` (`[a,r]%classic : set S).
      by move=> t [at' tr]; rewrite /= in_itv /= (ltW at') tr.
    by rewrite -(@lebesgue_scalar_segment R a r (ltW ar)); exact: (@measure_mono R S L measure_L _ _ hsub).
  - have hsub : (`]a,r[%classic : set S) `<=` I.
      by move=> t; rewrite /= in_itv /= => /andP [at' tr]; split=> //; exact: ltW tr.
    by rewrite -(@lebesgue_scalar_open_interval R a r (ltW ar)); exact: (@measure_mono R S L measure_L _ _ hsub).
have one := @measure_characteristic_integral R S L measure_L I (right_half_open_integrand a r (fun _ => 1))
  (right_half_open_characteristic a r) meas_L_I.
rewrite mass_I in one.
have ell_E : ell = a.
  have equal := EFin_inj (measure_integral_unique int_one one).
  by rewrite equal /a; lra.
have h0 : 0 <= h.
  have pointwise t : 0 <= right_half_open_integrand a r (fun x => x*1) t.
    rewrite /right_half_open_integrand; case: ifP=> // /andP [at' _]; rewrite mulr1.
    exact: ltW (lt_trans a0 at').
  have almost := @real_total_nonnegative_almost R S beta measure_beta _ pointwise.
  have bound := @measure_lower_integral_nonnegative R S beta measure_beta _ almost.
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification beta _) int_beta.2.2) lee_fin in bound.
have j0 : 0 <= j.
  have pointwise t : 0 <= right_half_open_integrand a r (fun x => mass x*1) t.
    rewrite /right_half_open_integrand; case: ifP=> // _; rewrite mulr1.
    exact: (@allard_closed_ray_cumulative_nonnegative R beta measure_beta radon_beta negative_null t).
  have almost := @real_total_nonnegative_almost R S L measure_L _ pointwise.
  have bound := @measure_lower_integral_nonnegative R S L measure_L _ almost.
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification L _) int_mass.2.2) lee_fin in bound.
have growth : mass r <= M*r^+k := mass_bound _ (andb_true_intro (conj r0 rb)).
have h_upper : h <= r*(M*r^+k).
  have bound := @real_total_integral_supported_upper_bound R S beta measure_beta I _ h%:E r meas_beta_I r0 int_beta
    ltac:(move=> t [at' tr]; by rewrite /right_half_open_integrand at' tr mulr1)
    ltac:(move=> t outside; rewrite /right_half_open_integrand; case: ifP=> // /andP [at' tr];
      by exfalso; apply: outside; split).
  have bound_I := @measure_mono R S beta measure_beta I [set t : S | t <= r] (fun t hI => hI.2).
  rewrite (allard_radial_cumulative_finite measure_beta radon_beta negative_null r).1 in bound_I.
  apply: le_trans _ (ler_wpM2l (ltW r0) growth).
  have result := le_trans bound (lee_wpmul2l (ltac:(by rewrite lee_fin ltW) : (0 <= r%:E)%E) bound_I).
  by rewrite -EFinM lee_fin in result.
have j_upper : j <= a*(M*r^+k).
  have bound := @real_total_integral_supported_upper_bound R S L measure_L I _ j%:E (M*r^+k)
    meas_L_I (mulr_gt0 M0 (exprn_gt0 k r0)) int_mass
    ltac:(move=> t [at' tr]; rewrite /right_half_open_integrand at' tr mulr1;
      exact: le_trans (allard_closed_ray_cumulative_monotone measure_beta radon_beta negative_null tr) growth)
    ltac:(move=> t outside; rewrite /right_half_open_integrand; case: ifP=> // /andP [at' tr];
      by exfalso; apply: outside; split).
  rewrite mass_I -EFinM lee_fin mulrC in bound.
  have len : r-a = a by rewrite /a; lra.
  by rewrite len in bound.
rewrite ell_E in balance.
pose Q := (k%:R+2)*M*r^+k.
have arithmetic : a*Q = k%:R*(a*(M*r^+k)) + r*(M*r^+k).
  have hr : r = 2*a by rewrite /a mulrC divfK //; rewrite gt_eqF ?ltr0n.
  have terms : a*Q = k%:R*(a*(M*r^+k)) + (2*a)*(M*r^+k) by rewrite /Q; ring.
  by rewrite terms -hr.
have k_nonnegative : 0 <= (k%:R : R) by rewrite ler0n.
have bound_k := ler_wpM2l k_nonnegative j_upper.
have kj0 := mulr_ge0 k_nonnegative j0.
have lower : -(a*Q) <= a*d by rewrite (mulrC a d) -balance arithmetic; lra.
have upper : a*d <= a*Q by rewrite (mulrC a d) -balance arithmetic; lra.
rewrite ler_norml; apply/andP; split; rewrite -(ler_pM2l a0).
- by rewrite mulrN; exact: lower.
- exact: upper.
Qed.

End ConicalRadialConstant.
