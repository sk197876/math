(** Federer (1969), 4.2.26, p. 431. Compare the cut costs
    of the ordinary cubical deformation to the original
    translated weights on the ambient variation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialFunctionPostcomposition
  PartialZeroExtension ExtendedRealOrderTopology PartialExtendedOrderLoci
  MeasurableFunctionUP MeasurableGraphEquivalence
  MeasureIntegralBounds MeasureIntegralComparison MeasureUpperIntegralScale
  MeasureUpperIntegralMonotone
  MeasureDensity MeasureSubsetIntegral MeasurePushforward
  SummableRealFunctionUP CubicalRetractionIntegralWeight
  EuclideanAdditiveGroup DeformationTheoremTranslation
  NuDeformationWeightTransport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationOrdinaryTailWeight.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n p : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation UT := (current_domain R n Full).
Local Notation CT := (@current_space R h2 n Full hFull p).
Variable T : CT.
Hypothesis hT : @is_integration_representable_current R h2 n p Full hFull T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n p Full hFull T hT).
Local Notation rho := (@deformation_variation R h2 n p T hT).
Variable a : E.
Local Notation wp x := (@cubical_weight_power R n p (a + x)).
Local Notation wf := (partial_function_total (fun x : E => wp x)).
Local Notation valE := (set_val : UT -> E).

(** Source for [nu_deformation_ordinary_cut_weight_bound]:
    the 4.2.7 weight integral on a subset of the original
    ambient variation dominates the cut costs of 4.2.2
    when the corresponding pointwise weight bound holds.
    Used in 4.2.26, p. 431. *)
Lemma nu_deformation_ordinary_cut_weight_bound (B : set E)
    (w : UT -> R) (c : R) :
  measure_measurable mu (valE @^-1` B) -> 0 < c ->
  (forall z, B (valE z) -> ((w z)%:E <= c%:E * wp (valE z))%E) ->
  (measure_with_density mu (real_total_integrand w) (valE @^-1` B) <=
    c%:E * measure_subset_upper_integral rho B wf)%E.
Proof.
move=> hB hc hW.
have hRep := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n p Full hFull T hT).
have hm := distribution_representation_measure hRep.
have hr := distribution_representation_radon hRep.
pose phi := fun z : UT => euclidean_translation a (valE z).
have hphi : continuous phi.
  move=> z; exact (continuous_comp (@deformation_domain_val_continuous R n z)
    (@euclidean_translation_continuous R n a (valE z))).
have hF := @cubical_weight_power_measurable R n UT mu hm phi p
  (fun V hV => radon_open_measurable hr hV) hphi.
have hF' : is_measure_measurable_function mu (partial_function_precompose
  valE wf).
  by apply: (measurable_function_graph_equivalent _ hF).
have hPos : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (partial_function_precompose valE wf)).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true
  hm))=> z _.
  exists (wp (valE z)); split; first by [].
  exact: cubical_weight_power_ge0.
rewrite (measure_with_density_laws mu (real_total_integrand w)).
rewrite (@nu_deformation_subset_pushforward_upper_integral R UT E mu hm
  valE wf B hB hF' hPos).
rewrite /measure_subset_upper_integral -measure_upper_integral_positive_scale
  //.
apply: (measure_upper_integral_monotone hm).
apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true
  hm))=> z _.
case: (pselect (B (valE z)))=> hZ.
- exists (w z)%:E, (c%:E * wp (valE z))%E; split.
    by apply/partial_function_zero_extension_graph; left; split=> //;
      apply/real_total_integrand_graph.
  split; last exact: hW.
  exists (wp (valE z)); split=> //.
  by apply/partial_function_zero_extension_graph; left; split.
exists 0%E, 0%E; split.
  by apply/partial_function_zero_extension_graph; right.
split; last exact: lexx.
exists 0%E; split; last by rewrite mule0.
by apply/partial_function_zero_extension_graph; right.
Qed.
End NuDeformationOrdinaryTailWeight.
