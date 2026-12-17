(** Federer (1969), 4.3.11, p. 449: the coordinate chart
    mass is the original ambient measure of the compact
    Lebesgue density from 4.1.18, p. 375. Use 4.1.7,
    p. 358, the density of 2.4.10, p. 85, and the image
    integral of 2.4.18, pp. 90–91, in the full coordinate
    space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric InnerOwnNormTopology ExteriorGrading
  CurrentSpaces CurrentDomain CurrentCoefficientNorms CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws CurrentCompactOpenAmbientVariation
  CurrentRepresentedDensityVariation NormalisedCurrentSealed CurrentSupportGeometry
  CurrentDensityUP CurrentDensityAction CurrentLebesgueDensityOpenRestriction CurrentOpenRestrictionIdentity
  EuclideanLebesgueDimensions EuclideanFullDomainMeasure EuclideanOpenDomainMeasure
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDensity MeasurePushforward
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureSubsetIntegral
  SummableRealFunctionUP SummableDensityMass OpenSubspaceMeasure SubspaceBorelRegularMeasure
  InjectiveSubsetIntegralTransport BorelRegularMeasureUP TopologicalBorel BorelMeasureAgreement
  CountablyFiniteDensityBorel RadonBorelRegularity PartialFunctionBasic PartialFunctionPrecomposition CovariantMeasureImage
  PartialFunctionUP PartialFunctionExtensionality ExtendedRealOrderTopology PartialExtendedOrderLoci.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactDensityVariation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation U := (fun _ : X=>True).
Local Notation hU := (fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R N U).
Local Notation Leb := (@euclidean_lebesgue_measure R N).
Local Notation hLeb := (euclidean_lebesgue_is_measure R N).
Local Notation nu := (@euclidean_open_domain_measure R N U).
Local Notation hNu := (@euclidean_open_domain_measure_laws R N U hU).
Local Notation VN := (@current_vector_mass R h2 N m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 N m).
Variables (raw : X->exterior_power X m) (T : @full_current_space R h2 N m).
Local Notation value := (fun x : UT=>raw (set_val x)).
Variable hT : @is_integration_representable_current R h2 N m U hU T.
Hypotheses (hField : @is_locally_integrable_current_density R h2 N m Leb raw)
  (hAction : @is_current_density_action R h2 N m Leb raw T)
  (hSpt : @compact XT (@current_support R h2 N U hU m T))
  (hSum : is_measure_summable Leb (real_total_integrand (fun x=>VN (raw x)))).
Local Notation eta := (@CurrentOpenAmbientVariation.value R h2 N m U hU T hT).
Local Notation g := (real_total_integrand (fun x=>VN (raw x))).
Local Notation gU := (real_total_integrand (fun x : UT=>VN (value x))).
Local Notation mu := (measure_with_density Leb g).

(** Source for [slice_transverse_compact_density_variation]:
    the actual variation of the compact raw chart density
    in Federer 4.3.11, p. 449, on every set. *)
Theorem slice_transverse_compact_density_variation : eta=mu.
Proof.
have hC := @current_lebesgue_density_open_action R h2 N m U hU raw hField T hAction.
rewrite current_open_restriction_identity in hC.
have hF := @current_lebesgue_density_open_field R h2 N m U hU raw hField.
have hVar := @current_represented_original_variation R h2 N m U hU nu hNu.1 hNu.2 value hF T hC hT.
have eVar := @current_open_ambient_variation_actual R h2 N m U hU T hT.
have eSource : measure_pushforward (set_val : UT->X) nu=Leb.
  exact: (@euclidean_full_domain_measure_ambient R N).
have hEta := @current_open_ambient_variation_measure R h2 N m U hU T hT.
have hEtaReg := radon_borel_regular hEta
  (@current_compact_open_ambient_variation_radon R h2 N m U hU T hT hSpt).
have hPos : measure_almost_everywhere Leb (partial_extended_nonnegative_locus g).
  apply: (@measure_almost_everywhere_mono R X Leb hLeb _ _ _ (measure_almost_everywhere_true hLeb))=> x _.
  exists (VN (raw x))%:E; split; first by rewrite real_total_integrand_graph.
  by rewrite lee_fin; exact: (real_seminorm_nonnegative hVN.1).
have [b hInt] := hSum.
have hMu := @measure_with_density_is_measure R X Leb hLeb g hPos.
have hRegI := @euclidean_lebesgue_borel_regular R N.
have hReg : @is_borel_regular_measure R XT Leb.
  constructor.
  - move=> A hA.
    have hAB : @borel_set XT A := open_borel_set hA.
    have hAI := (@inner_own_norm_borel_iff R X (@euclidean_inner_product R N)
      (@euclidean_inner_productP R N) A).2 hAB.
    exact: (@borel_regular_borel_measurable R IT Leb hLeb hRegI A hAI).
  move=> A; have [B [hAB [hB eB]]] := borel_regular_cover hRegI A.
  exists B; split=> //; split; last exact: eB.
  exact: ((@inner_own_norm_borel_iff R X (@euclidean_inner_product R N)
    (@euclidean_inner_productP R N) B).1 hB).
have hCount := @euclidean_lebesgue_countably_measurable R N.
have hMuReg := @countably_finite_density_borel_regular R XT Leb mu g hLeb hReg hCount
  (measure_with_density_laws Leb g) hInt.1 hPos.
apply: (@borel_regular_measures_agree R XT eta mu hEta hMu hEtaReg hMuReg)=> A hA.
have hA0 := @borel_regular_borel_measurable R XT Leb hLeb hReg A hA.
have hAU := @open_subspace_preimage_measurable R XT U Leb A hA0.
have hInjective : injective (set_val : UT->X) by move=> x y e; exact: val_inj e.
have eG : partial_function_precompose (set_val : UT->X) g = gU.
  apply: partial_function_graph_extensionality=> x a.
  rewrite precompose_total_integrand_graph real_total_integrand_graph.
  reflexivity.
have hTrace : is_measure_summable nu gU.
  exists b.
  exact: (@euclidean_full_domain_real_integral R N (fun x=>VN (raw x)) b%:E hInt).
have hTraceI := summable_density_measurable_mass hNu.1 hTrace hAU.
have hPull : is_measure_subset_integral nu ((set_val : UT->X) @^-1` A)
    (partial_function_precompose (set_val : UT->X) g)
    (measure_with_density nu gU ((set_val : UT->X) @^-1` A)).
  by rewrite eG.
have hAmb := (@injective_image_subset_integral_iff R UT X nu Leb hNu.1
  (set_val : UT->X) A g _ hInjective eSource).2 hPull.
rewrite eVar hVar.
exact: (measure_integral_unique hAmb (summable_density_measurable_mass hLeb hSum hA0)).
Qed.
End CompactDensityVariation.
