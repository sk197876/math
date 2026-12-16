(** Menne (2013), Lemma 3.6, p. 725. The averaged Hessian
    depends measurably on the two arguments of the segment.
    With a Lipschitz Hessian each slot depends continuously. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric NormMetricScaleContinuity RealMetricBackground
  MetricProductBackground TopologicalBorel BorelFunctionUP BorelFunctionBasic
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticIntegrationByParts WhitneyFormBridge
  LebesgueScalarMeasure LebesgueCharacteristicQuotients IntervalBumpFunctions
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureIntegralAbsolute MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction PartialFunctionBasic
  PartialExtendedOrderLoci PartialAbsolutePartsGraph BorelRegularRestriction
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableRealEmbedding ContinuousDerivativeMeasurable
  SummableRealFunctionUP SummableRealArithmetic FiniteMeasureBoundedNorm.
From Menne2013 Require Import HessianAverageCoefficient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HessianSegmentCoefficientFamily.
Variables (R : realType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation A := (S_m H R^o 2).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation T := (real_line_metric R).
Local Notation E := (real_norm_metric_space hN).
Local Notation P := (metric_product E E).
Local Notation I := ([set t : T | (t : R) \in `[0,1]]).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation mu := (measure_restrict Leb I).
Local Notation hm := (measure_restrict_is_measure hL I).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem menne_3_6_continuous_average_coefficient
    (Hess : H -> A) (A0 : A) (L M delta : R) :
  0 <= L ->
  (forall z, (op (Hess z) <= M%:E)%E) ->
  (forall z, (op (Hess z-A0)%R <= delta%:E)%E) ->
  (forall z y, (op (Hess z-Hess y)%R <= (L*N (z-y))%:E)%E) ->
  exists B : P -> A,
    (forall u w, continuous (fun p : P => (elliptic_form_value (B p) u w : T))) /\
    (forall p, (op (B p) <= M%:E)%E) /\
    (forall p, (op (B p-A0)%R <= delta%:E)%E) /\
    forall p u w, Int (fun t => elliptic_form_value (Hess (p.1+t*:p.2)) u w)
      (elliptic_form_value (B p) u w).
Proof.
move=> hL0 hM hClose hLip.
have hIB : @borel_set T I by apply: closed_borel_set; exact: segment_closed_real.
have hReg := @borel_regular_restrict_borel R T Leb hL (@lebesgue_scalar_borel_regular R) I hIB.
have hMass : mu setT = 1%:E by rewrite /measure_restrict setIT lebesgue_scalar_segment ?ler01 ?subr0.
have hConst C : Int (fun _ : T => C) C.
  have hi := @finite_measure_constant_integral R T mu hm 1 C hMass.
  rewrite mulr1 in hi.
  apply: (measure_integral_graph_equivalent _ hi)=> x z.
  by rewrite real_total_integrand_graph.
pose K (p : P) (t : T) := Hess (p.1+t*:p.2).
pose s (p : P) u w t := elliptic_form_value (K p t) u w.
have hSlot u w z y : `|elliptic_form_value (Hess z) u w-elliptic_form_value (Hess y) u w|
    <= (L*N u*N w)*N (z-y).
  have h := @elliptic_form_value_bound R H N hN (Hess z-Hess y) (L*N (z-y)) (hLip z y) u w.
  have e : (L*N (z-y))*N u*N w=(L*N u*N w)*N (z-y) by ring.
  by rewrite /elliptic_form_value sform_subE e in h.
have hLC u w : 0 <= L*N u*N w.
  exact: mulr_ge0 (mulr_ge0 hL0 (real_seminorm_nonnegative hN.1 _)) (real_seminorm_nonnegative hN.1 _).
have hMeas p u w : is_measure_measurable_function mu (real_total_integrand (s p u w)).
  have hf : continuous (fun t : T => (s p u w t : T)).
    apply: (@metric_fixed_lipschitz_continuous R T T _ (L*N u*N w*N p.2)).
      exact: mulr_ge0 (hLC _ _) (real_seminorm_nonnegative hN.1 _).
    move=> t v; rewrite !real_line_metric_distanceE /s /K.
    have h := hSlot u w (p.1+t*:p.2) (p.1+v*:p.2).
    have e : p.1+t*:p.2-(p.1+v*:p.2)=(t-v)*:p.2.
      by rewrite scalerBl opprD addrACA addrN add0r.
    by rewrite e (real_seminorm_scale hN.1) [`|t-v|*_]mulrC mulrA in h.
  have hz := @continuous_map_measure_measurable R T T mu _ hm hReg hf.
  have h := @measurable_total_real_embedding R T mu hm (s p u w) hz.
  apply: (measurable_function_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph.
have hAve p := @menne_3_6_average_near_identity_form R H N hN (K p) M
  (fun t => hM (p.1+t*:p.2)) (hMeas p).
have [B hB] := choice hAve.
have hJ p u w : Int (s p u w) (elliptic_form_value (B p) u w) := (hB p).1 [tuple u;w].
exists B; split.
- move=> u w.
  pose C := L*N u*N w.
  have hC := hLC u w.
  apply: (@metric_fixed_lipschitz_continuous R P T _ (2*C)).
    exact: mulr_ge0 (ler0n R 2) hC.
  move=> a b; rewrite real_line_metric_distanceE.
  pose d := mdist a b.
  pose bound := (2*C)*d.
  have hSDiff t : I t -> `|s a u w t-s b u w t| <= bound.
    move=> ht.
    have h := hSlot u w (a.1+t*:a.2) (b.1+t*:b.2).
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
    apply: le_trans (ler_wpM2l hC hNbound) _.
    have eB : C*(d+d)=bound by rewrite /bound; ring.
    by rewrite eB.
  have hDiff := @real_total_integral_subtract R T mu hm _ _ _ _ (hJ a u w) (hJ b u w).
  have hMajor : measure_almost_everywhere mu
      (partial_extended_le_locus
        (partial_extended_function_absolute_value (real_total_integrand (fun t => s a u w t-s b u w t)))
        (real_total_integrand (fun _ : T => bound))).
    apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
      (@measure_restrict_almost_everywhere_set R T Leb hL I))=> t ht.
    exists (`|s a u w t-s b u w t|)%:E,bound%:E; split.
    + exists (s a u w t-s b u w t)%:E; split; first by apply/real_total_integrand_graph.
      by rewrite abse_EFin.
    by split; [apply/real_total_integrand_graph | rewrite lee_fin; exact: hSDiff].
  have [v [hv hAbs]] := measure_integral_absolute_bound hm hDiff.
  have h := le_trans hAbs (measure_integral_monotone hm hv (hConst bound) hMajor).
  by rewrite abse_EFin lee_fin in h.
split.
- move=> p; have h := (hB p).2 0 M (fun t => ltac:(by rewrite subr0; exact: hM)).
  by rewrite subr0 in h.
split; last exact hJ.
by move=> p; exact: (hB p).2 A0 delta (fun t => hClose (p.1+t*:p.2)).
Qed.
End HessianSegmentCoefficientFamily.
