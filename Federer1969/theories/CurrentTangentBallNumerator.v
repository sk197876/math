(** Federer (1969), 4.3.17(1), p. 458. The original signed
    ball numerators differ by the action of the ordinary error
    cut, bounded by its variation on that ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology functions.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  AlternatingForms AlternatingPairing ExteriorGrading CurrentSpaces
  CurrentDomain CurrentIntegrationCriterion CurrentCoefficientNorms
  CurrentOpenAmbientVariationSealed CurrentMassSealed CurrentMassTestBound
  CurrentMeasurableRestriction NormalisedCurrentSealed MultivectorDualSealed
  CurrentPointEvaluation
  SmoothCompactSet NormalTopCoefficient NuRepresentativePlaneRestriction
  CurrentTangentClosedCutLinear PartialFunctionUP PartialZeroExtension
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureRestriction
  CurrentOpenAmbientVariationLaws MeasureSubsetIntegral
  SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentBallNumerator.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation DT := (@current_test_space R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m
  Full hFull).
Local Notation action := (@current_value R h2 n Full hFull m).
Local Notation ev := (@current_test_value R h2 n Full hFull m).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n m
  Full hFull T hT).
Local Notation xi T hT := (@NormalisedCurrent.auxiliary_density R h2 n m
  Full hFull T hT).
Local Notation ed := (@MultivectorDual.evaluation R X m).
Local Notation Gamma T hT := (@CurrentOpenAmbientVariation.value
  R h2 n m Full hFull T hT).
Variable K : smooth_compact_set hNX Full.
Local Notation A := (smooth_compact_carrier K).
Local Notation AU := (@set_val XT Full @^-1` A : set UT).
Local Notation hClosed := (compact_closed (@metric_hausdorff R XT)
  (smooth_compact_is_compact K)).
Local Notation Cut T hT :=
  (@nu_closed_restriction R h2 n m T hT A hClosed).

(** Source for [current_tangent_cut_constant_covector_action]:
    the signed numerator of the original orientation quotient
    in 4.1.7, p. 357, is the action of the compact cut on any
    test equal to the original covector throughout that cut. *)
Lemma current_tangent_cut_constant_covector_action (T : C) (hT : Rep T)
    (y : Y) (phi : DT) :
  (forall x, A x -> ev phi x = y) ->
  is_measure_subset_integral (mu T hT) AU
    (real_total_integrand (fun z : UT => ed (xi T hT z) y))
    (action (Cut T hT) phi)%:E.
Proof.
move=> hVal.
have hI := @current_measurable_restriction_action R h2 n m Full hFull
  T hT AU (@nu_closed_restriction_measurable R h2 n m T hT A hClosed) phi.
apply: (measure_integral_graph_equivalent _ hI) => z v.
case: (pselect (AU z)) => hz.
- by rewrite !partial_function_zero_extension_on //
    !real_total_integrand_graph MultivectorDual.laws hVal.
by rewrite !partial_function_zero_extension_off.
Qed.

(** Source for [current_tangent_cut_numerator_difference]: the
    small error in the original normalized ball numerators in
    Federer 4.3.17(1), p. 458, before division by the ball size. *)
Lemma current_tangent_cut_numerator_difference (T S : C)
    (hT : Rep T) (hS : Rep S) (hD : Rep (T - S))
    (phi : DT) (c u : R) :
  Gamma (T - S) hD A = u%:E -> 0 < c ->
  (forall x, @current_form_comass R h2 n m (ev phi x) <= c) ->
  `|action (Cut T hT) phi - action (Cut S hS) phi| <= c * u.
Proof.
move=> hMass hc hPhi.
have e : T - S = (-1 : R) *: S + T by rewrite scaleN1r addrC.
have hA : Rep ((-1 : R) *: S + T) by rewrite -e.
have hCut := @current_tangent_compact_cut_linear R h2 n m K (-1) S T
  hS hT hA.
have eCut : Cut (T - S) hD = Cut T hT - Cut S hS.
  clear hMass.
  move: hD; rewrite e=> hD.
  by rewrite (Prop_irrelevance hD hA) hCut scaleN1r addrC.
pose P := Cut (T - S) hD.
have hP := @current_measurable_restriction_representable R h2 n m
  Full hFull (T - S) hD AU
  (@nu_closed_restriction_measurable R h2 n m (T - S) hD A hClosed).
have eMass : @CurrentMass.value R h2 n m Full hFull P = u%:E.
  rewrite -(@current_open_ambient_variation_total R h2 n m Full hFull P hP).
  by rewrite (@nu_closed_restriction_variation R h2 n m (T - S) hD
    A hClosed hP) /measure_restrict setIT.
have hBound := @current_finite_mass_test_bound R h2 n m Full hFull P
  phi c u eMass hc (fun x _ => hPhi x).
by rewrite /P eCut linearB in hBound.
Qed.
End CurrentTangentBallNumerator.
