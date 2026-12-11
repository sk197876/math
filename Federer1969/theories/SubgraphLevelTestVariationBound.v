(** Federer (1969), 4.5.9 (13), p. 489. The signed level-set
    boundary action is dominated by the variation integral with the
    pointwise comass of the base test, by 4.1.5, pp. 349–350. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms CurrentCoefficientNorms CurrentDomain CurrentSpaces
  SmoothTestSpaces SmoothTestEvaluation DistributionVariationDomain
  DistributionSubspaceTestValues
  CompactContinuousVectorFields CompactSupportFunctionUP FunctionLatticeUP
  CompactSupportUniformBound CharacteristicFunctionUP
  CharacteristicFunctionSealed TopologicalBorel ContinuousBorelPreimages
  EuclideanFullDomainCompactFunctions DistributionVariationBasic
  CurrentIntegrationCriterion NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  RadonWeightedPushforwardIntegral MeasureUP MeasureBasic
  MeasureIntegralUP SummableRealFunctionUP
  MeasureExtendedCharacteristicIntegral
  MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci
  IsotropyGroupTopology
  MeasurePushforward PushforwardMeasurableSets
  MapSliceDensityMeasure ExtendedRealOrderTopology
  NormalTopCoefficient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphLevelTestVariationBound.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation H := (current_domain R n setT).
Local Notation A := (A_m Z R^o k).
Local Notation AN := (@current_form_comass R h2 n k).
Local Notation hAN := (@current_form_comass_real_norm R h2 n k).
Local Notation C := (@current_space R h2 n setT hV k).
Local Notation cv := (@current_value R h2 n setT hV k).
Local Notation D := (@current_test_space R h2 n setT hV k).
Local Notation tv := (@current_test_value R h2 n setT hV k).
Local Notation E := (@current_smooth_space R h2 n setT hV k).
Local Notation ev := (@current_smooth_value R h2 n setT hV k).
Local Notation hE := (@current_smooth_space_laws R h2 n setT hV k).
Local Notation dv := (@distribution_domain_values R ZT setT A D
  (smooth_test_values_hom hE)).
Local Notation rep :=
  (@is_integration_representable_current R h2 n k setT hV).
Local Notation var B hB :=
  (@CurrentOpenAmbientVariation.value R h2 n k setT hV B hB).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R ZT)).

(** Source for [subgraph_level_test_comass_compact]: the comass of
    the compact smooth test is a continuous nonnegative compact
    scalar test for the last display of Federer 4.5.9 (13), p. 489,
    by Federer 4.1.1 and 4.1.5, pp. 344 and 349. *)
Lemma subgraph_level_test_comass_compact (psi : D) :
  Kplus (fun x : ZT => AN (tv psi x)).
Proof.
have hField := @smooth_test_original_continuous_field R Z A NZ AN hNZ hAN
  setT E ev hE psi.
have hDom := @compact_continuous_vector_field_norm R H A AN hAN _ hField.
split.
  have hExt := @euclidean_full_compact_function_extension R n
    (fun x : H => AN (dv psi x)) hDom.
  exact: hExt.
move=> x; exact: (real_seminorm_nonnegative hAN.1 _).
Qed.

(** Source for [subgraph_level_test_action_variation]: a level-set
    boundary action in Federer 4.5.9 (13), p. 489, is bounded by the
    actual ambient variation integral of the test comass, as in
    Federer 4.1.5, pp. 349–350 and 4.1.28(5), p. 385. *)
Theorem subgraph_level_test_action_variation (B : C) (hB : rep B) (psi : D) :
  exists b : R, is_measure_integral (var B hB)
    (real_total_integrand (fun x : ZT => AN (tv psi x))) b%:E /\
    `|cv B psi| <= b.
Proof.
have hGamma := subgraph_level_test_comass_compact psi.
pose g (x : H) := AN (tv psi (set_val x)).
have hG : positive_function_lattice
    (@compactly_supported_continuous_functions R H) g.
  split.
    exact: (@euclidean_full_compact_function_pullback R n _ hGamma.1).
  move=> x; exact: hGamma.2.
have hNorm := @NormalisedCurrent.laws R h2 n k setT hV B hB.
have hBase := normalised_distribution_representation_laws hNorm.
have hm := distribution_representation_measure hBase.
have [b [hGauge hI]] := normalised_distribution_original_gauge hNorm hG.
exists b; split.
  rewrite current_open_ambient_variation_actual.
  exact: ((@real_total_pushforward_integral_iff R H ZT _ hm
    (@set_val ZT setT) (fun x => AN (tv psi x)) hI.1 b%:E).1 hI).
have hBound := @distribution_variation_absolute_bound R H A AN hAN D dv
  (cv B) g b%:E hGauge psi (fun x => lexx (g x)).
by rewrite lee_fin in hBound.
Qed.
(** Source for [subgraph_level_test_compact_variation_bound]:
    the signed test in Federer 4.5.9 (13), p. 489, is dominated by
    a fixed test-dependent real bound times the variation on a
    compact subset of the base, by 4.1.5, pp. 349–350. *)
Theorem subgraph_level_test_compact_variation_bound (psi : D) :
  exists (K : set ZT) (M : R), compact K /\ 0 <= M /\
  forall (B : C) (hB : rep B),
    ((`|cv B psi|)%:E <= M%:E * var B hB K)%E.
Proof.
pose g (x : ZT) := AN (tv psi x).
have hG : Kplus g := subgraph_level_test_comass_compact psi.
pose K := real_function_support g.
have [M [hM hMbound]] := compact_support_uniform_bound hG.1.
exists K, M; split; first exact: hG.1.2.
split=> // B hB.
have [b [hInt hTest]] := subgraph_level_test_action_variation hB psi.
have hAmbient := @current_open_ambient_variation_measure R h2 n k
  setT hV B hB.
have hK : borel_set K.
  exact: closed_borel_set (@real_function_support_closed R ZT g).
have hKM : measure_measurable (var B hB) K.
  rewrite current_open_ambient_variation_actual.
  apply: pushforward_measurable_from_preimage.
  apply: (@map_slice_variation_borel_measurable R h2 n setT hV k B hB).
  exact: (@continuous_borel_preimage H ZT (@set_val ZT setT)
    (@set_type_val_continuous ZT setT) K hK).
pose chi := @CharacteristicFunction.value R ZT K.
have hChi := @CharacteristicFunction.laws R ZT K.
have hM0 : (0 <= M%:E)%E by rewrite lee_fin.
have hMajorant := @measure_nonnegative_extended_characteristic_integral
  R ZT (var B hB) hAmbient K chi M%:E hChi hKM
  hM0.
have hPoint : measure_almost_everywhere (var B hB)
    (partial_extended_le_locus (real_total_integrand g)
      (partial_function_total (fun x => (M%:E * (chi x)%:E)%E))).
  apply: (measure_almost_everywhere_mono hAmbient _
    (measure_almost_everywhere_true hAmbient)) => x _.
  exists (g x)%:E, (M%:E * (chi x)%:E)%E; split.
    exact/real_total_integrand_graph.
  split; first by [].
  rewrite -EFinM lee_fin.
  case: (pselect (K x)) => hx.
  - rewrite /chi (characteristic_on_set hChi hx) mulr1.
    exact: (le_trans (ler_norm (g x)) (hMbound x)).
  - by rewrite /chi (characteristic_off_set hChi hx) mulr0
      (real_function_zero_off_support hx).
have hMon := measure_integral_monotone hAmbient hInt hMajorant hPoint.
apply: (le_trans _ hMon).
by rewrite lee_fin.
Qed.
End SubgraphLevelTestVariationBound.
