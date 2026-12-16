(** O'Neil (1963), proof of Theorem 2.6, p. 138.
    The substitution x = 1/u on a finite positive interval has
    absolute Jacobian u^{-2} and reverses the endpoints. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval ring.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralAlmostEquality MeasureSubsetIntegral PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialDensityProduct SummableRealFunctionUP
  LebesgueScalarMeasure EuclideanLebesgueBoxes ScalarAbsoluteContinuousArea RealCurveDerivativeIntegrands RealCurvePolynomialDerivatives
  CoveringFamilyUP MetricDiameter ScalarCurveRemainderNull LocallyAbsolutelyContinuousCurve
  MetricCurveAbsoluteContinuityBasic LipschitzRealAbsoluteContinuity LocalRealDerivativeAgreement
  StieltjesSubstitution LipschitzIntervalRetraction MappingMultiplicity MappingPartitionMultiplicity
  CharacteristicFunctionUP CharacteristicFunctionSealed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PositiveReciprocalSubstitution.
Variables (R : realType) (a b : R) (g : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation I := (`]a,b[%classic : set (real_line_metric R)).
Local Notation J := (`]b^-1,a^-1[%classic : set (real_line_metric R)).
Local Notation w u := (g u^-1*(u^-1)^+2).

Theorem oneil_2_6_positive_reciprocal_substitution_interval (z : \bar R) :
  0 < a -> a < b ->
  (is_measure_subset_integral L I (real_total_integrand (fun u => w u)) z <->
   is_measure_subset_integral L J (real_total_integrand g) z).
Proof.
move=> a0 ab.
have a_b := ltW ab.
have b0 := lt_trans a0 ab.
pose c := segment_retraction a b.
pose inv t := (c t)^-1.
have c0 t : 0 < c t := lt_le_trans a0 (andP (segment_retraction_bounds t a_b)).1.
have c_ge t : a <= c t := (andP (segment_retraction_bounds t a_b)).1.
have same t : a <= t -> t <= b -> t^-1 = inv t.
  by move=> low high; rewrite /inv /c segment_retraction_id // low high.
have lip t u : `|inv t-inv u| <= (a^-1)^+2 * `|t-u|.
  have inv_pos t' : 0 <= (c t')^-1 by rewrite invr_ge0; exact: ltW (c0 t').
  have inv_le t' : (c t')^-1 <= a^-1 by rewrite (@lef_pV2 R _ _ (c0 t') a0).
  have equivalent : inv t-inv u = (inv t*inv u)*(c u-c t).
    by rewrite /inv; field; rewrite !gt_eqF ?c0.
  rewrite equivalent !normrM (ger0_norm (inv_pos t)) (ger0_norm (inv_pos u)) distrC.
  have bound : inv t*inv u <= (a^-1)^+2 by rewrite expr2; exact: ler_pM (inv_pos t) (inv_pos u) (inv_le t) (inv_le u).
  exact: ler_pM (mulr_ge0 (inv_pos t) (inv_pos u)) (normr_ge0 _) bound
    (@segment_retraction_nonexpanding R a b t u).
have ac : is_locally_absolutely_continuous_curve (inv : R -> real_line_metric R).
  move=> p q _.
  have absolutely := @lipschitz_real_curve_absolutely_continuous R inv ((a^-1)^+2) p q (sqr_ge0 _) lip.
  exact ((@metric_absolute_continuity_real_agreement R inv p q).2 absolutely).
have bounded : metric_set_bounded I.
  have included : I `<=` (`[a,b]%classic : set (real_line_metric R)).
    move=> t; rewrite set_itvoo set_itvcc=> /andP[low high].
    exact (andb_true_intro (conj (ltW low) (ltW high))).
  exact (le_lt_trans (extended_metric_diameter_mono included) (@real_metric_closed_interval_bounded R a b a_b)).
have measured := @lebesgue_scalar_open_interval_measurable R a b.
have area := @federer_3_2_6_1_scalar R inv I g ac bounded measured z.
have value t : I t -> t^-1=inv t.
  by rewrite set_itvoo=> /andP[low high]; apply: same; exact: ltW.
have image : inv @` I = J.
  apply/seteqP; split=> t.
  - move=> [u at_u <-]; rewrite -(value u at_u) set_itvoo.
    move: at_u; rewrite set_itvoo=> /andP[low high].
    have u0 := lt_trans a0 low.
    change (is_true ((b^-1 < u^-1 :> R) && (u^-1 < a^-1 :> R))).
    by rewrite (@ltf_pV2 R b u b0 u0) (@ltf_pV2 R u a u0 a0) high low.
  move=> at_t; have /andP[low high] : b^-1 < t < a^-1 by move: at_t; rewrite set_itvoo.
  have t0 : 0 < t := lt_trans (ltac:(by rewrite invr_gt0) : 0 < b^-1) low.
  have inv_a0 : 0 < a^-1 by rewrite invr_gt0.
  have inv_b0 : 0 < b^-1 by rewrite invr_gt0.
  have above : (a^-1)^-1 < t^-1 by rewrite (@ltf_pV2 R _ _ inv_a0 t0).
  have below : t^-1 < (b^-1)^-1 by rewrite (@ltf_pV2 R _ _ t0 inv_b0).
  rewrite !invrK in above below.
  have at_u : I t^-1 by rewrite set_itvoo; apply/andP; split.
  exists t^-1=> //; by rewrite -(value _ at_u) invrK.
have injective_on : {in I &, injective inv}.
  move=> t u /asboolP at_t /asboolP at_u.
  rewrite -(value _ at_t) -(value _ at_u).
  exact: (can_inj (@invrK R)).
pose chi := @CharacteristicFunction.value R R J.
have chi_laws := @CharacteristicFunction.laws R R J.
have mult := @injective_mapping_multiplicity_characteristic R R R inv I chi
  injective_on (ltac:(by rewrite image)).
have target y v : partial_function_graph (scalar_curve_area_target_integrand inv I g) y v <->
    partial_function_graph (partial_function_zero_extension (0%E : extended_real_line R) J (real_total_integrand g)) y v.
  change (((g y)%:E*@mapping_multiplicity R R R inv I y=v)%E <->
    partial_function_graph (partial_function_zero_extension (0%E : extended_real_line R) J (real_total_integrand g)) y v).
  rewrite mult /chi; case: (pselect (J y))=> at_y.
  - by rewrite (characteristic_on_set chi_laws at_y) mule1 partial_function_zero_extension_on // real_total_integrand_graph.
  by rewrite (characteristic_off_set chi_laws at_y) mule0 partial_function_zero_extension_off //; split=> ->.
have source : measure_almost_equal L
    (scalar_curve_area_source_integrand inv I g)
    (partial_function_zero_extension (0%E : extended_real_line R) I (real_total_integrand (fun u => w u))).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  case: (pselect (I t))=> at_t.
  - have /andP[low high] : a < t < b by move: at_t; rewrite set_itvoo.
    have pos := lt_trans a0 low.
    have nonzero : t != 0 by rewrite (gt_eqF pos).
    have deriv := (@real_derivative_segment_interior_agreement R (fun u => u^-1) inv a b t _ same low high).1
      (@real_curve_reciprocal_actual_derivative R t nonzero).
    exists (w t)%:E; rewrite /scalar_curve_area_source_integrand !partial_function_zero_extension_on //.
    split; last by apply/real_total_integrand_graph.
    apply/partial_density_product_graph; exists (g t^-1)%:E,((t^-1)^+2)%:E.
    split; first by change ((g (inv t))%:E = (g t^-1)%:E); rewrite -(value _ at_t).
    split; last by rewrite EFinM.
    apply/real_curve_absolute_derivative_integrand_graph; exists (-((t^-1)^+2)); split; first exact deriv.
    by rewrite normrN (ger0_norm (sqr_ge0 _)).
  by exists 0%E; rewrite /scalar_curve_area_source_integrand !(partial_function_zero_extension_off _ _ _ at_t).
split=> integral.
- apply: (measure_integral_graph_equivalent target).
  apply: area.1.
  exact: (@measure_integral_almost_equal R R L LM _ _ _ integral (measure_almost_equal_sym source)).
apply: (@measure_integral_almost_equal R R L LM _ _ _ _ source).
apply: area.2.
exact: (measure_integral_graph_equivalent (fun y v => iff_sym (target y v)) integral).
Qed.

End PositiveReciprocalSubstitution.
