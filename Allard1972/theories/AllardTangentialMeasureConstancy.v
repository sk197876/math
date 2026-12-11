(** Allard (1972), proof of 4.6(3), p. 438. Smooth compact
    cutoffs recover the weights of compact sets from their
    distributions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates RealNormUP NormMetric NormDifferentialUP NormRegularity
  NormOpenDomainLaws NormBoundedLinearTopology
  SmoothCompactSet SmoothCompactExhaustionUP SmoothCompactExhaustionSealed
  RealMetricBackground CompactSupportFunctionUP EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions EuclideanLebesgue EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanClosedBallCompact FiniteNormMetricCompactness FiniteNormEquivalence MetricClosedBalls
  MeasureUP MeasureBasic RadonMeasureUP RadonBorelRegularity MeasureIntegralUP MeasureCharacteristicIntegral
  CharacteristicFunctionUP CharacteristicFunctionConstruction SummableRealFunctionUP MeasureScaleIntegral.
From Allard Require Import AllardWeakTopology AllardRadialTestLimit AllardRadonAgreement
  AllardSmoothCompactIndicators AllardVarifoldScalings AllardTangentialTestConstancy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactIndicatorLimit.
Variable R : realType.
Local Notation S := (real_line_metric R).

Lemma allard_compact_indicator_limit (Y : topologicalType) (beta : set Y -> \bar R)
    (C K0 : set Y) (f : nat -> Y -> R) :
  is_measure beta -> is_radon_measure beta -> compact C -> compact K0 ->
  (forall i, compactly_supported_continuous_functions (f i)) ->
  (forall i y, 0 <= f i y <= 1) -> (forall i y, ~ K0 y -> f i y = 0) ->
  (forall i y, C y -> f i y = 1) ->
  (forall y, ~ C y -> exists j, forall i, (j <= i)%N -> f i y = 0) ->
  (fun i => (radon_value beta (f i) : S)) @ \oo --> (fine (beta C) : S).
Proof.
move=> measure_beta radon_beta compact_C compact_K0 compact_f range_f off_K0 on_C vanish.
have [chi spec] := @characteristic_function_exists R Y C.
have C_meas := radon_compact_measurable measure_beta radon_beta compact_C.
have C_finite : beta C \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_beta C)).
  exact (@radon_compact_finite R Y beta radon_beta C compact_C).
have chi_integral : is_measure_integral beta (real_total_integrand chi) (fine (beta C))%:E.
  rewrite fineK //.
  exact: (@measure_characteristic_integral R Y beta measure_beta C chi spec C_meas).
have bound_f i y : `|f i y| <= 1.
  by have /andP [nn upper] := range_f i y; rewrite ger0_norm.
have pointwise y : exists j, forall i, (j <= i)%N -> f i y = chi y.
  case: (pselect (C y))=> hy.
  - by exists 0%N=> i _; rewrite (characteristic_on_set spec hy) on_C.
  - by have [j hj] := vanish y hy; exists j=> i ij; rewrite (characteristic_off_set spec hy) hj.
have [_ converges] := @allard_radial_eventual_test_limit R Y beta f chi K0 1
  measure_beta radon_beta compact_K0 compact_f chi_integral.1 bound_f off_K0 pointwise.
by rewrite (@radon_valueP R Y beta chi _ chi_integral) in converges.
Qed.

End CompactIndicatorLimit.

Section TangentialMeasureConstancy.
Variables (R : realType) (k : nat).
Local Notation E := (R_n R k).
Local Notation N := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation X := (real_norm_metric_space hN).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation S := (real_line_metric R).
Local Notation smooth f := (norm_class_all_orders hN hS setT f).
Variables (rho : set X -> \bar R) (G : set X).

Theorem allard_constant_on_open_of_smooth_tests (c : R) (a : X) :
  is_measure rho -> is_radon_measure rho -> @is_radon_measure R X L -> open G -> G a ->
  (forall phi : X -> R^o, smooth phi -> compactly_supported_continuous_functions phi ->
    real_function_support phi `<=` G -> radon_value rho phi = c * @radon_value R X L phi) ->
  0 <= c /\ forall A, A `<=` G -> rho A = (c%:E * L A)%E.
Proof.
move=> measure_rho radon_rho radon_L open_G in_G same_tests.
have measure_L := euclidean_lebesgue_is_measure R k.
have compact_agreement K : compact K -> K `<=` G -> rho K = (c%:E * L K)%E.
  move=> compact_K K_G.
  have interior x : G x -> norm_domain_interior N G x.
    by move=> Gx; apply: (norm_domain_interior_neighbourhood hN G x).2;
      exact: open_nbhs_nbhs (conj open_G Gx).
  pose K0 := @Build_smooth_compact_set R E N hN G K K_G compact_K.
  have laws := @SmoothCompactExhaustion.laws R E N hN k
    (@coordinate_basis R k) (@coordinate_basisP R k) G interior.
  have [j [W [open_W [K_W W_K']]]] := smooth_compact_exhaustion_neighbourhood laws K0.
  pose K' := smooth_compact_carrier (@SmoothCompactExhaustion.value R E N hN k
    (@coordinate_basis R k) (@coordinate_basisP R k) G interior j).
  have compact_K' : @compact X K' := smooth_compact_is_compact _.
  have W_G : W `<=` G := subset_trans W_K' (smooth_compact_in_domain _).
  have [chi [data range_chi on_K vanish]] := @allard_smooth_compact_indicators R k W K open_W compact_K K_W.
  have off_K' i x : ~ K' x -> chi i x = 0.
    move=> outside.
    exact: (@real_function_zero_off_support R X (chi i) x
      (fun h => outside (W_K' _ ((data i).2.2 _ h)))).
  have value_rho := @allard_compact_indicator_limit R X rho K K' chi measure_rho
    radon_rho compact_K compact_K' (fun i => (data i).2.1) range_chi off_K' on_K vanish.
  have value_L := @allard_compact_indicator_limit R X L K K' chi measure_L
    radon_L compact_K compact_K' (fun i => (data i).2.1) range_chi off_K' on_K vanish.
  have tests : (fun i => radon_value rho (chi i)) = (fun i => c * @radon_value R X L (chi i)).
    by apply: funext=> i; exact: same_tests (data i).1 (data i).2.1 (subset_trans (data i).2.2 W_G).
  have value_cL : (fun i => (c * @radon_value R X L (chi i) : S)) @ \oo --> (c * fine (L K) : S).
    have constant : (fun _ : nat => (c : S)) @ \oo --> (c : S) by exact: cvg_cst.
    exact: (cvgM constant value_L).
  have equal : fine (rho K) = c * fine (L K).
    rewrite tests in value_rho.
    exact: (@cvg_unique S (@metric_hausdorff R S) _ _ _ _ value_rho value_cL).
  have finite_rho : rho K \is a fin_num.
    by rewrite (ge0_fin_numE (measure_nonnegative measure_rho _)); exact: radon_compact_finite.
  have finite_L : L K \is a fin_num.
    by rewrite (ge0_fin_numE (measure_nonnegative measure_L _)); exact: radon_compact_finite.
  by rewrite -(fineK finite_rho) -(fineK finite_L) -EFinM equal.
have c0 : 0 <= c.
  have [t t0 inside] := (metricType_numDomainType.nbhs_mdistP a G).1
    (open_nbhs_nbhs (conj open_G in_G)).
  pose r := t/2.
  have r0 : 0 < r by rewrite /r divr_gt0 ?ltr0n.
  have rt : r < t by rewrite /r ltr_pdivrMr ?ltr0n // -{1}(mulr1 t) ltr_pM2l ?ltr1n.
  pose C := [set x : X | N (x-a) <= r].
  have compact_C : compact C :=
    @finite_norm_closed_ball_compact R E k (@coordinate_basis R k) (@coordinate_basisP R k) N hN a r.
  have C_G : C `<=` G.
    move=> x Cx; apply: inside.
    change (N (a-x) < t); rewrite -[a-x]opprB inner_normN; exact: le_lt_trans Cx rt.
  have hc := measure_nonnegative measure_rho C.
  rewrite (compact_agreement C compact_C C_G) in hc.
  have volume : L C = (euclidean_unit_ball_volume R k*r^+k)%:E.
    have same : C = metric_closed_ball (a:inner_metric_space (@euclidean_inner_productP R k)) r.
      apply/seteqP; split=> x; change (N (x-a) <= r -> N (a-x) <= r) ||
        change (N (a-x) <= r -> N (x-a) <= r); by rewrite -[a-x]opprB inner_normN.
    by rewrite same (@euclidean_closed_ball_normalized_volume R k a r (ltW r0)).
  have volume_positive : 0 < euclidean_unit_ball_volume R k*r^+k.
    by rewrite mulr_gt0 ?(euclidean_unit_ball_volumeE R k).2 ?exprn_gt0.
  have real_nonnegative : 0 <= c*(euclidean_unit_ball_volume R k*r^+k).
    by move: hc; rewrite volume -EFinM lee_fin.
  by move: real_nonnegative; rewrite -[0 in leLHS](mul0r (euclidean_unit_ball_volume R k*r^+k))
    (ler_pM2r volume_positive).
split=> // A A_G.
case: (eqVneq c 0)=> [c_zero|c_ne].
- rewrite c_zero mul0e.
  apply/le_anti/andP; split; last exact: measure_nonnegative.
  apply: le_trans (measure_mono measure_rho A_G) _.
  apply: (radon_inner_least radon_rho open_G)=> C compact_C C_G.
  by rewrite (compact_agreement C compact_C C_G) c_zero mul0e.
- have c_pos : 0 < c by rewrite lt_neqAle eq_sym c_ne c0.
  have on_compact K : compact K -> K `<=` G -> rho K = measure_scale c L K.
    by rewrite /measure_scale; exact: compact_agreement.
  have equality := @allard_radon_agreement_on_open R X rho (measure_scale c L) G measure_rho radon_rho
    (measure_scale_is_measure measure_L c_pos) (@measure_scale_radon R X L c measure_L radon_L c_pos)
    open_G on_compact A A_G.
  by move: equality; rewrite /measure_scale.
Qed.

End TangentialMeasureConstancy.
