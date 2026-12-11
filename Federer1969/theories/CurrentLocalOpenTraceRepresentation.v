(** Federer (1969), 4.1.31, p. 390:
    restrict the actual normalized representation
    to an arbitrary original open patch.
    Unlike a neighbourhood of the whole
    support, the inclusion pushes its trace
    to a restriction of the original
    variation. The zero extension of each
    test supplies the exact local action. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  CurrentCoefficientNorms CurrentDomain CurrentDomainGeometry CurrentSpaces CurrentTestOutside
  CurrentIntegrationCriterion CurrentOpenRestriction CurrentOpenRestrictionVariation
  CurrentAlmostUnitRepresentationVariation NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentMultivectorDual MultivectorDualSealed OpenFamilyTopologyMathcomp
  SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation
  OpenSubtypeTraceMeasure MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic RadonMeasureUP RadonBorelRegularity
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialZeroExtension
  MeasurableFunctionUP RestrictedFunctionMeasurability
  MeasurableGraphEquivalence PushforwardMeasurabilityTransfer
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  RealSubsetIntegralGraph CurrentOpenTraceIntegral IsotropyGroupTopology
  SubtypeCompactHausdorff CovariantMeasureImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LocalTraceRepresentation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation ed := (@MultivectorDual.evaluation R X m).
Variables W U : set X.
Hypothesis hW : forall x,W x->norm_domain_interior NX W x.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Hypothesis hWU : W `<=` U.
Local Notation WT := (current_domain R n W).
Local Notation UT := (current_domain R n U).
Local Notation inc := (@current_open_domain_inclusion R n W U hWU).
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hNormal := (@NormalisedCurrent.laws R h2 n m U hU T hT).
Local Notation hBase := (normalised_distribution_representation_laws hNormal).
Local Notation hm := (distribution_representation_measure hBase).
Local Notation hr := (distribution_representation_radon hBase).
Local Notation tau := (@open_subtype_trace_measure R XT W U hWU mu).
Local Notation xiW := (fun x : WT=>xi (inc x)).
Local Notation S := (@current_open_restriction R h2 n m W U hW hU hWU T).
Local Notation P := (@current_open_test_extension R h2 n m W U hW hU hWU).

(** Source for [current_local_trace_locus_measurable]:
    an original open patch is measurable
    for the original Radon variation, by
    2.2.5, pp. 62--63, supporting
    the postscript in 4.1.31, p. 390. *)
Lemma current_local_trace_locus_measurable :
  measure_measurable mu [set x : UT|W (set_val x)].
Proof.
have hOpen : @open XT W.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX W x).1 (@hW x hx).
have hPre := (@continuousP UT XT set_val).1
  (@set_type_val_continuous XT U) W hOpen.
exact: (@radon_open_measurable R UT mu hr _ hPre).
Qed.

(** Source for [current_local_open_trace_representation]:
    the actual restricted current has the
    literal trace of the old variation
    and restricted normalized density. Its
    action retains every original local test,
    supporting 4.1.31, p. 390.
    No whole-support containment is required. *)
Theorem current_local_open_trace_representation :
  @is_current_integration_representation R h2 n m W hW S tau xiW.
Proof.
have hTau := @open_subtype_trace_is_measure R XT W U hWU mu hm.
have hPush := @open_subtype_trace_pushforward R XT W U hWU mu.
have hInj := @open_subtype_inclusion_injective XT W U hWU.
have hCont := @open_subtype_inclusion_continuous XT W U hWU.
have hOpen : @open XT W.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX W x).1 (@hW x hx).
have hRadon : is_radon_measure tau.
  exact: (@open_subtype_trace_radon R XT W U hWU mu hm hr hOpen
    (@set_type_hausdorff XT W (@metric_hausdorff R XT))
    (@current_domain_locally_compact R n W hW)).
constructor; [exact hTau|exact hRadon| | | ].
- have hWeak := @measurable_function_for_restricted_measure R UT
    (open_family_topological_space (@current_multivector_weak_laws R n m).1)
    mu hm [set x : UT|W (set_val x)] _
    (distribution_representation_weak_measurable hBase).
  rewrite -hPush in hWeak.
  have hPre := measurable_function_pushforward_precompose hInj hWeak.
  exact: (measurable_function_graph_equivalent
    (fun x y=>partial_function_precompose_total inc _ x y) hPre).
- move=> K hK.
  have hImage : compact (inc @` K).
    apply: continuous_compact hK; exact: continuous_subspaceT hCont.
  have [c hIntegral] := distribution_representation_compact_norm hBase hImage.
  have hTrace := (@open_trace_image_subset_integral_iff R XT W U hWU mu hm
    current_local_trace_locus_measurable K
    (real_total_integrand (fun x : UT=>VN (xi x))) c%:E).1 hIntegral.
  exists c.
  apply: (measure_integral_graph_equivalent _ hTrace)=> x z.
  rewrite !partial_function_zero_extension_graph.
  by rewrite precompose_total_integrand_graph real_total_integrand_graph.
- move=> psi.
  pose f := fun x : UT=>ed (xi x)
    (@current_test_value R h2 n U hU m (P psi) (set_val x)).
  have hOriginal := distribution_representation_action hBase (P psi).
  change (is_measure_integral mu (real_total_integrand f)
    (@current_value R h2 n U hU m T (P psi))%:E) in hOriginal.
  have hOff x : ~W (set_val x)->f x=0.
    move=> hx.
    rewrite /f current_open_test_extension_values
      (@current_test_value_outside R h2 n m W hW psi (set_val x) hx).
    exact: linear0.
  have hLocal := (@real_subset_integral_total R UT mu
    [set x : UT|W (set_val x)] f f _ (fun _ _=>erefl _) hOff).2 hOriginal.
  have hTrace := (@open_trace_integral_zero_extension_iff R XT W U hWU mu hm
    current_local_trace_locus_measurable (real_total_integrand f) _).2 hLocal.
  rewrite current_open_restriction_evaluation.
  apply: (measure_integral_graph_equivalent _ hTrace)=> x z.
  rewrite precompose_total_integrand_graph !real_total_integrand_graph.
  change ((ed (xi (inc x)) (@current_test_value R h2 n U hU m (P psi) (set_val x)))%:E=z <->
    (ed (xi (inc x)) (@current_test_value R h2 n W hW m psi (set_val x)))%:E=z).
  by rewrite current_open_test_extension_values.
Qed.

(** Source for [current_local_open_restriction_representable]:
    representability of the actual open restriction
    follows from the traced original action,
    by 4.1.7, pp. 356--358,
    supporting 4.1.31, p. 390. *)
Theorem current_local_open_restriction_representable :
  @is_integration_representable_current R h2 n m W hW S.
Proof. exists tau,xiW; exact: current_local_open_trace_representation. Qed.

(** Source for [current_local_open_restriction_variation]:
    the actual normalized variation on an
    arbitrary open patch is exactly the
    trace of the original variation, by
    the unit-density formula of 4.1.7,
    pp. 357--358. Every original representation
    witness is allowed; no support is discarded. *)
Theorem current_local_open_restriction_variation
    (hSmall : @is_integration_representable_current R h2 n m W hW S) :
  @NormalisedCurrent.measure R h2 n m W hW S hSmall=tau.
Proof.
have hRestricted : measure_almost_everywhere
    (measure_restrict mu [set x : UT|W (set_val x)])
    [set x : UT|VN (xi x)= 1].
  apply: (@measure_null_subset R UT mu hm _
    (~` [set x : UT|VN (xi x)= 1]) _
    (normalised_distribution_density_unit_norm hNormal)).
  by move=> x hx; exact hx.2.
have hPush := @open_subtype_trace_pushforward R XT W U hWU mu.
rewrite -hPush in hRestricted.
have hUnit : measure_almost_everywhere tau [set x : WT|VN (xiW x)= 1].
  exact hRestricted.
exact: (@current_almost_unit_representation_variation R h2 n m W hW S tau xiW
  current_local_open_trace_representation hUnit hSmall).
Qed.
End LocalTraceRepresentation.
