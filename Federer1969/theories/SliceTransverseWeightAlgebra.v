(** Federer (1969), 4.3.11, p. 449: finite scalar localization
    of the weighted current, using the measurable scalar
    contraction of 4.1.7, pp. 355–356, and the signed integral
    addition law of 2.4.4(4), pp. 82–83. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormScalarClassZeroTopology HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm NormOpenTopology AlternatingForms AlternatingZero
  AlternatingProduct ScalarCoefficients ZeroFormScalarProduct AlternatingPairing
  CurrentSpaces CurrentDomain CurrentPointEvaluation CurrentEvaluation CurrentCoefficientNorms
  CurrentIntegrationCriterion CurrentSupportGeometry CurrentTestSupportValueZero
  CurrentMeasurableProducts CurrentSliceFlatError NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP CurrentRadonSupport
  FunctionalSupportUP CompactSupportFunctionUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral LatticeL1ApproximationLaws
  SliceTransverseWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightAlgebra.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NC := (fun t:R^o=>`|t|).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R N U).
Local Notation C := (@current_space R h2 N U hU m).
Local Notation D := (@current_test_space R h2 N U hU m).
Local Notation spt := (@current_support R h2 N U hU m).
Local Notation st := (@current_test_support R h2 N m U hU).
Local Notation cv := (@current_value R h2 N U hU m).
Local Notation tv := (@current_test_value R h2 N U hU m).
Variables (T : C) (hT : @is_integration_representable_current R h2 N m U hU T).
Local Notation mu := (@NormalisedCurrent.measure R h2 N m U hU T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 N m U hU T hT).
Local Notation base := (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 N m U hU T hT)).
Local Notation hm := (distribution_representation_measure base).
Local Notation W alpha hAlpha := (@slice_transverse_weight R h2 N m U hU T hT alpha hAlpha).
Local Notation sp alpha := (@real_function_support R XT alpha).
Local Notation rho alpha psi x :=
  (alpha (set_val x)*pairing (eta x) (tv psi (set_val x))).

(** Source for [slice_transverse_weight_integral]: the exact scalar
    restriction test identity of 4.1.7, pp. 355–356, used in
    Federer 4.3.11, p. 449. *)
Lemma slice_transverse_weight_integral (alpha : X->R) (hAlpha : norm_class_zero NX NC U alpha) (psi : D) :
  is_measure_integral mu (real_total_integrand (fun x=>rho alpha psi x)) (cv (W alpha hAlpha) psi)%:E.
Proof.
pose c (x : UT) := @zero_form R X R^o (alpha (set_val x)).
pose hc := @current_slice_continuous_zero_form_locally_summable R h2 N U mu hm
  (distribution_representation_radon base) (fun x : UT=>alpha (set_val x))
  (@norm_class_zero_scalar_restriction_continuous R X NX hNX U alpha hAlpha).
have h := @current_measurable_contraction_action R h2 N 0 m U hU T hT c hc psi.
have e : (fun x : UT=>pairing (eta x) (form_wedge h2 (scalar_bilinear R) (c x) (tv psi (set_val x)))) =
    (fun x : UT=>rho alpha psi x).
  by apply: funext=> x; rewrite /c original_zero_form_wedge_scalar
    (bilZr (@pairing_bilinear R X R^o m)).
by rewrite e in h.
Qed.

(** Source for [slice_transverse_weight_function_support]: each
    piece in Federer 4.3.11, p. 449, is carried by the support
    of its scalar as well as that of the original current. *)
Lemma slice_transverse_weight_function_support (alpha : X->R) (hAlpha : norm_class_zero NX NC U alpha) :
  spt (W alpha hAlpha) `<=` spt T `&` sp alpha.
Proof.
move=> x hx; split.
- exact: (@slice_transverse_weight_support R h2 N m U hU T hT alpha hAlpha x hx).
apply: contrapT=> hOut.
case: hx=> _ hNonzero; apply: hNonzero; exists (~` sp alpha); split; last exact: hOut.
split.
- exact: (closed_openC (@real_function_support_closed R XT alpha)).
move=> psi hPsi.
have hAction := slice_transverse_weight_integral hAlpha psi.
have e : (fun t : UT=>rho alpha psi t)=(fun _=>0).
  apply: funext=> t.
  case: (pselect (sp alpha (set_val t)))=> ht.
  - have hZero := @current_test_value_outside_support_bound R h2 N m U hU psi (~` sp alpha)
      hPsi (set_val t) (fun hn=>hn ht).
    by rewrite hZero (lin0 ((@pairing_bilinear R X R^o m).2 (eta t))) mulr0.
  by rewrite (@real_function_zero_off_support R XT alpha (set_val t) ht) mul0r.
rewrite e in hAction.
exact: (EFin_inj (measure_integral_unique hAction (@real_total_zero_integral R UT mu hm))).
Qed.

(** Source for [slice_transverse_weight_agrees_on_support]:
    the scalar plateau used in the coordinates of Federer
    4.3.11, p. 449, only needs to contain the actual compact
    source support, by 4.1.7, pp. 355–358. *)
Lemma slice_transverse_weight_agrees_on_support (alpha beta : X->R)
    (hAlpha : norm_class_zero NX NC U alpha) (hBeta : norm_class_zero NX NC U beta) :
  (forall x,spt T x -> alpha x=beta x) -> W alpha hAlpha=W beta hBeta.
Proof.
move=> hEqual; apply: (@current_values_extensional R h2 N m U hU)=> psi.
have hA := @current_radon_outside_support_null R h2 N m U hU T hT.
have hI := slice_transverse_weight_integral hAlpha psi.
have hB : is_measure_integral mu (real_total_integrand (fun x=>rho beta psi x))
    (cv (W alpha hAlpha) psi)%:E.
  apply: (@measure_integral_almost_equal R UT mu hm _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R UT mu hm _ _ _ hA)=> x hx.
  exists (rho beta psi x)%:E; split; last by rewrite real_total_integrand_graph.
  by rewrite real_total_integrand_graph (hEqual (set_val x) hx).
exact: (EFin_inj (measure_integral_unique hB (slice_transverse_weight_integral hBeta psi))).
Qed.

(** Source for [slice_transverse_weight_sum]: the actual
    localized currents sum to the original weighted current
    of Federer 4.3.11, p. 449. Equality of the weights on
    the original support is sufficient. *)
Theorem slice_transverse_weight_sum (I : finType) (a : I->X->R)
    (ha : forall i, norm_class_zero NX NC U (a i))
    (alpha : X->R) (hAlpha : norm_class_zero NX NC U alpha) :
  (forall x,spt T x -> alpha x=\sum_i a i x) ->
  W alpha hAlpha=\sum_(i : I) W (a i) (ha i).
Proof.
move=> hSum; apply: (@current_values_extensional R h2 N m U hU)=> psi.
rewrite current_value_finite_sum.
have hI := @finite_signed_real_sum_integral R UT I mu hm (index_enum I)
  (fun i x=>rho (a i) psi x) (fun i=>cv (W (a i) (ha i)) psi)
  (fun i _=>slice_transverse_weight_integral (ha i) psi).
have hA := @current_radon_outside_support_null R h2 N m U hU T hT.
have hTotal : is_measure_integral mu (real_total_integrand (fun x =>rho alpha psi x))
    (\sum_(i : I) cv (W (a i) (ha i)) psi)%:E.
  apply: (@measure_integral_almost_equal R UT mu hm _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R UT mu hm _ _ _ hA)=> x hx.
  exists (rho alpha psi x)%:E; split; last by rewrite real_total_integrand_graph.
  rewrite real_total_integrand_graph (hSum (set_val x) hx) big_distrl.
  reflexivity.
exact: (EFin_inj (measure_integral_unique (slice_transverse_weight_integral hAlpha psi) hTotal)).
Qed.
End WeightAlgebra.
