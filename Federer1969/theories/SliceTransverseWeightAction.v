(** Federer (1969), 4.3.11, pp. 448–449: the measurable scalar
    restriction by α has the continuous test action on αψ. Use
    the degree-zero restriction of 4.1.7, pp. 355–356, and the
    continuous-form extension of 4.1.14, p. 372. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormClassOneUP NormClassZeroTopology NormScalarClassZeroTopology NormClassZeroScalarProduct
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  AlternatingForms AlternatingZero AlternatingProduct AlternatingPairing PairingLinear
  ScalarCoefficients ZeroFormScalarProduct
  CurrentSpaces CurrentDomain CurrentPointEvaluation CurrentCoefficientNorms
  CurrentIntegrationCriterion CurrentMassUP CurrentMassSealed NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentOriginalBallFormula CurrentLoneExtension CompactCurrentContinuousLoneMember
  CurrentMeasurableProducts CurrentSliceFlatError CurrentMultivectorDual MultivectorDualSealed
  SmoothTestSpaces SmoothTestEvaluation MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightAction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation A := (A_m X R^o m).
Local Notation NA := (@current_form_comass R h2 N m).
Local Notation hNA := (@current_form_comass_real_norm R h2 N m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R N U).
Local Notation C := (@current_space R h2 N U hU m).
Local Notation D := (@current_test_space R h2 N U hU m).
Local Notation ev := (@current_value R h2 N U hU m).
Local Notation tv := (@current_test_value R h2 N U hU m).
Variable T : C.
Hypotheses (hT : @is_integration_representable_current R h2 N m U hU T)
  (hCompact : @compact XT (@current_support R h2 N U hU m T)).
Local Notation mu := (@NormalisedCurrent.measure R h2 N m U hU T hT).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 N m U hU T hT).
Local Notation laws := (@NormalisedCurrent.laws R h2 N m U hU T hT).
Local Notation base := (normalised_distribution_representation_laws laws).
Local Notation Body := (@current_representation_lone_integral R h2 N m U hU T mu xi laws).
Variable alpha : X->R.
Hypothesis hAlpha : norm_class_zero NX (fun t:R^o=>`|t|) U alpha.
Local Notation cform := (fun x : UT=>@zero_form R X R^o (alpha (set_val x))).
Let hCForm := @current_slice_continuous_zero_form_locally_summable R h2 N U mu
  (distribution_representation_measure base) (distribution_representation_radon base)
  (fun x : UT=>alpha (set_val x))
  (@norm_class_zero_scalar_restriction_continuous R X NX hNX U alpha hAlpha).
Local Notation S := (@current_measurable_contraction R h2 N 0 m U hU T hT cform hCForm).

(** Source for [slice_transverse_weight_action]: the actual
    measurable restriction in Federer 4.3.11, p. 449, on each
    compact smooth test. *)
Theorem slice_transverse_weight_action (psi : D) :
  ev S psi=Body (partial_function_total
    (fun x : UT=>(alpha (set_val x)*:tv psi (set_val x):real_norm_metric_space hNA))).
Proof.
have hTest : norm_class_zero NX NA U (tv psi).
  exact: (norm_class_continuous (@smooth_test_value_smooth R X A NX NA hNX hNA U
    (@current_smooth_space R h2 N U hU m) (@current_smooth_value R h2 N U hU m)
    (@current_smooth_space_laws R h2 N U hU m) psi 0%N)).
pose phi x := alpha x*:tv psi x.
have hPhi := @norm_class_zero_scalar_product R X A NX NA hNA U alpha (tv psi) hAlpha hTest.
have hL := @compact_represented_current_continuous_lone_member R h2 N m U hU T hT hCompact phi hPhi.
have hI := @current_representation_lone_total_action R h2 N m U hU T mu xi laws
  (fun x : UT=>phi (set_val x)) hL.
have hW := @current_measurable_contraction_action R h2 N 0 m U hU T hT cform hCForm psi.
have eW : (fun x : UT=>pairing (xi x)
    (form_wedge h2 (scalar_bilinear R) (cform x) (tv psi (set_val x)))) =
    (fun x : UT=>@MultivectorDual.evaluation R X m (xi x) (phi (set_val x))).
  by apply: funext=> x; rewrite MultivectorDual.laws original_zero_form_wedge_scalar.
rewrite eW in hW.
exact: (congr1 (@fine R) (measure_integral_unique hW hI)).
Qed.
End WeightAction.
