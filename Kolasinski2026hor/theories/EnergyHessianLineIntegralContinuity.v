(** MK2, Lemma 6.16, pp. 21–22.
    Integrating a bounded Lipschitz evaluation along the segment
    preserves continuity in the base point and the increment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric NormMetricScaleContinuity
  RealMetricBackground MetricProductBackground
  LebesgueScalarMeasure LebesgueCharacteristicQuotients TopologicalBorel IntervalBumpFunctions
  AdmissibleDeformationRectifiableRestriction
  BorelRegularRestriction MeasurableFunctionUP MeasurableGraphEquivalence
  ContinuousDerivativeMeasurable MeasurableRealEmbedding
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAbsolute MeasureIntegralComparison
  PartialExtendedOrderLoci PartialAbsolutePartsGraph
  MeasureIntegralGraphEquivalence FiniteMeasureBoundedNorm
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LineIntegralContinuity.
Variables (R : realType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation T := (real_line_metric R).
Local Notation E := (real_norm_metric_space hN).
Local Notation P := (metric_product E E).
Local Notation I := ([set t : T | (t : R) \in `[0,1]]).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).
Local Notation nu := (measure_restrict Leb I).
Local Notation hnu := (measure_restrict_is_measure hLeb I).
Local Notation Int f a := (is_measure_integral nu (real_total_integrand f) a%:E).

Theorem mk2_6_16_continuous_segment_integral (q : H -> R) (C D : R) :
  0 <= D -> (forall z, `|q z| <= C) ->
  (forall z y, `|q z-q y| <= D*N (z-y)) ->
  exists J : P -> T, continuous J /\
    forall a : P, Int (fun t : T => q (a.1+t*:a.2)) (J a).
Proof.
move=> hD hC hLip.
have hI := @lebesgue_closed_test_interval_measurable R 0 1.
have hB : @borel_set T I.
  apply: closed_borel_set; exact: segment_closed_real.
have hReg := @borel_regular_restrict_borel R T Leb hLeb
  (@lebesgue_scalar_borel_regular R) I hB.
have hMass : nu setT = 1%:E.
  by rewrite /measure_restrict setIT lebesgue_scalar_segment ?ler01 ?subr0.
have hConst b : Int (fun _ : T => b) b.
  have hi := @finite_measure_constant_integral R T nu hnu 1 b hMass.
  rewrite mulr1 in hi.
  apply: (measure_integral_graph_equivalent _ hi)=> x z.
  by rewrite real_total_integrand_graph.
pose F (a : P) (t : T) := q (a.1+t*:a.2).
have hF a : is_measure_measurable_function nu (real_total_integrand (F a)).
  have hf : continuous (fun t : T => (F a t : T)).
    apply: (@metric_fixed_lipschitz_continuous R T T _ (D*N a.2)).
      exact: mulr_ge0 hD (real_seminorm_nonnegative hN.1 _).
    move=> t u; rewrite !real_line_metric_distanceE /F.
    have h := hLip (a.1+t*:a.2) (a.1+u*:a.2).
    by rewrite opprD addrACA addrN add0r -scalerBl
      (real_seminorm_scale hN.1) mulrA mulrAC in h.
  have hm := @continuous_map_measure_measurable R T T nu _ hnu hReg hf.
  have he := @measurable_total_real_embedding R T nu hnu (F a) hm.
  apply: (measurable_function_graph_equivalent _ he)=> x z.
  by rewrite real_total_integrand_graph.
have hExists a : exists j, Int (F a) j.
  have [j [hj _]] := @real_total_dominated_integral R T nu hnu _ _ _ (hF a)
    (hConst C) (fun t => hC (a.1+t*:a.2)).
  by exists j.
have [J hJ] := choice hExists.
exists J; split; last exact: hJ.
apply: (@metric_fixed_lipschitz_continuous R P T J (2*D)).
  by rewrite mulr_ge0 ?ler0n.
move=> a b; rewrite real_line_metric_distanceE.
pose d := mdist a b.
pose B := (2*D)*d.
have hFdiff t : I t -> `|F a t-F b t| <= B.
  move=> ht.
  have h := hLip (a.1+t*:a.2) (b.1+t*:b.2).
  have e : a.1+t*:a.2-(b.1+t*:b.2) = (a.1-b.1)+t*:(a.2-b.2).
    by rewrite scalerBr opprD addrACA.
  rewrite e in h.
  have hT := real_seminorm_triangle hN.1 (a.1-b.1) (t*:(a.2-b.2)).
  rewrite (real_seminorm_scale hN.1) in hT.
  move: ht; rewrite /= in_itv /= => /andP [ht0 ht1].
  rewrite (ger0_norm ht0) in hT.
  have hScale := ler_wpM2r (real_seminorm_nonnegative hN.1 (a.2-b.2)) ht1.
  rewrite mul1r in hScale.
  have hMax : N (a.1-b.1)+N (a.2-b.2) <= d+d.
    rewrite /d metric_product_distanceE.
    change (N (a.1-b.1)+N (a.2-b.2) <=
      Order.max (N (a.1-b.1)) (N (a.2-b.2)) + Order.max (N (a.1-b.1)) (N (a.2-b.2))).
    apply: lerD; by rewrite le_max lexx ?orbT.
  apply: le_trans h _.
  have hNbound := le_trans hT (le_trans (lerD (lexx _) hScale) hMax).
  apply: le_trans (ler_wpM2l hD hNbound) _.
  have eB : D*(d+d)=B by rewrite /B; ring.
  by rewrite eB.
have hDiff := @real_total_integral_subtract R T nu hnu _ _ _ _ (hJ a) (hJ b).
have hMajor : measure_almost_everywhere nu
    (partial_extended_le_locus
      (partial_extended_function_absolute_value (real_total_integrand (fun t => F a t-F b t)))
      (real_total_integrand (fun _ : T => B))).
  apply: (@measure_almost_everywhere_mono R T nu hnu _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb I))=> t ht.
  exists (`|F a t-F b t|)%:E,B%:E; split.
  - exists (F a t-F b t)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  by split; [apply/real_total_integrand_graph | rewrite lee_fin; exact: hFdiff].
have [u [hu hAbs]] := measure_integral_absolute_bound hnu hDiff.
have h := le_trans hAbs (measure_integral_monotone hnu hu (hConst B) hMajor).
by rewrite abse_EFin lee_fin in h.
Qed.
End LineIntegralContinuity.
