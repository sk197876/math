(** Federer (1969), 4.3.11, p. 449: the scalar coefficient
    gives the original measurable contraction of 4.1.7,
    pp. 355–356. It is flat in the same compact index by
    4.1.17, p. 374, and its continuous actions are those
    of 4.1.14, p. 372. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormClassZeroComposition NormScalarClassZeroTopology
  NormDifferentialLinear NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  AlternatingForms AlternatingZero CurrentZeroCovectorMaps CurrentCoefficientNorms
  CurrentSpaces CurrentDomain CurrentPointEvaluation CurrentIntegrationCriterion CurrentMassSealed
  CurrentSupportGeometry CurrentNormalMass CompactRepresentedCurrentMass CurrentFiniteMassRepresentation
  SmoothCompactSet NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP CurrentMeasurableProducts CurrentMeasurableProductCoefficients
  CurrentMeasurableMultiplierSupport CurrentCoefficientCompleteness CurrentSliceFlatError
  FlatCurrentsUP FlatCurrentFinite FlatCurrentMeasurableContraction CompactCurrentContinuousLoneMember
  CurrentOriginalBallFormula CurrentRadonSupport CurrentMeasurableMultiplierUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureSubsetIntegral SummableRealFunctionUP PartialFunctionBasic PartialZeroExtension PartialZeroExtensionLaws
  IsotropyGroupTopology SliceTransverseWeightContinuous.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Weight.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation A k := (A_m X R^o k).
Local Notation NA k := (@current_form_comass R h2 N k).
Local Notation hNA k := (@current_form_comass_real_norm R h2 N k).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R N U).
Local Notation C := (@current_space R h2 N U hU m).
Local Notation M := (@CurrentMass.value R h2 N m U hU).
Local Notation spt := (@current_support R h2 N U hU m).
Local Notation Rep := (@is_integration_representable_current R h2 N m U hU).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 N m U hU T hT).
Local Notation laws T hT := (@NormalisedCurrent.laws R h2 N m U hU T hT).
Local Notation Body T hT := (@current_representation_lone_integral R h2 N m U hU T
  (mu T hT) (@NormalisedCurrent.auxiliary_density R h2 N m U hU T hT) (laws T hT)).
Local Notation total g := (partial_function_total
  (fun x : UT=>(g (set_val x):real_norm_metric_space (hNA m)))).
Variables (T : C) (hT : Rep T).
Variable alpha : X->R.
Hypothesis hAlpha : norm_class_zero NX (fun t:R^o=>`|t|) U alpha.
Local Notation cform := (fun x : UT=>@zero_form R X R^o (alpha (set_val x))).
Let hCForm := @current_slice_continuous_zero_form_locally_summable R h2 N U (mu T hT)
  (distribution_representation_measure (normalised_distribution_representation_laws (laws T hT)))
  (distribution_representation_radon (normalised_distribution_representation_laws (laws T hT)))
  (fun x : UT=>alpha (set_val x))
  (@norm_class_zero_scalar_restriction_continuous R X NX hNX U alpha hAlpha).

(** Source for [slice_transverse_weight]: restriction by the scalar
    function in Federer 4.3.11, p. 449. *)
Definition slice_transverse_weight : C :=
  @current_measurable_contraction R h2 N 0 m U hU T hT cform hCForm.
Local Notation S := slice_transverse_weight.

(** Source for [slice_transverse_weight_representation]: the
    represented restriction in 4.1.7, pp. 355–356, used in
    Federer 4.3.11, p. 449. *)
Lemma slice_transverse_weight_representation : Rep S.
Proof. exact: (@current_measurable_contraction_laws R h2 N 0 m U hU T hT cform hCForm).2. Qed.

(** Source for [slice_transverse_weight_support]: the support law
    of 4.1.7, pp. 355–356, before chart localization in
    Federer 4.3.11, p. 449. *)
Lemma slice_transverse_weight_support : spt S `<=` spt T.
Proof.
exact: (@current_measurable_multiplier_support_subset R h2 N m m U hU (A 0%N)
  (NA 0%N) (hNA 0%N) (@current_form_separable R h2 N 0) (@current_density_form_contraction R h2 N 0 m)
  (@current_density_form_contraction_bounded R h2 N 0 m) T hT cform hCForm).
Qed.

(** Source for [slice_transverse_weight_flat]: the actual
    measurable-contraction theorem of Federer 4.1.17, p. 374,
    supporting the weighted slice of 4.3.11, p. 449. *)
Lemma slice_transverse_weight_flat (K : smooth_compact_set hNX U) :
  @is_flat_current_supported_in R h2 N m U hU K T ->
  @is_flat_current_supported_in R h2 N m U hU K S.
Proof.
move=> hTK.
have hST := @flat_current_supported_support R h2 N m U hU K T hTK.
have hComp := @current_support_compact_bound R h2 N m U hU K T hST.
pose P := (set_val : UT->X) @^-1` spt T.
have hP : compact P.
  exact: (@set_type_compact_preimage (real_norm_metric_space hNX) U (spt T) hComp (fun x hx=>hx.1)).
have [a hA] := hCForm.2 P hP.
have hm := distribution_representation_measure (normalised_distribution_representation_laws (laws T hT)).
have hNull := @current_radon_outside_support_null R h2 N m U hU T hT.
have hL : is_measure_summable (mu T hT) (real_total_integrand (fun x=>NA 0%N (cform x))).
  exists a; apply: (@measure_integral_almost_equal R UT (mu T hT) hm _ _ _ hA).
  apply: (@measure_almost_everywhere_mono R UT (mu T hT) hm _ _ _ hNull)=> x hx.
  exists (NA 0%N (cform x))%:E; split.
  - by rewrite partial_function_zero_extension_on ?real_total_integrand_graph.
  by rewrite real_total_integrand_graph.
have hF := @compact_represented_current_finite_mass R h2 N m U hU T hT hComp.
exact: (@federer_4_1_17_measurable_contraction R h2 N 0 m U hU K T hT cform hCForm
  hTK hF hCForm.1 hL).
Qed.

(** Source for [slice_transverse_weight_test]: the continuous
    chart pullback law, 4.1.14, p. 372, applied before the
    scalar restriction in Federer 4.3.11, p. 449. *)
Lemma slice_transverse_weight_test (K : smooth_compact_set hNX U) (hS : Rep S) (phi : X->A m) :
  spt T `<=` smooth_compact_carrier K -> norm_class_zero NX (NA m) U phi ->
  Body S hS (total phi)=Body T hT (total (fun x=>alpha x*:phi x)).
Proof.
move=> hTK hPhi.
exact: (@slice_transverse_weight_continuous R h2 N m U hU K T hT hTK alpha hAlpha hS phi hPhi).
Qed.
End Weight.
