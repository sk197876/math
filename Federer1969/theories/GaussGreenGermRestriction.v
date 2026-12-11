(** Federer (1969), 4.5.6, pp. 478–479. Two represented currents
    with the same germ on a neighbourhood give the same cut and
    variation on each smaller Borel set. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  CurrentSpaces CurrentDomain CurrentEvaluation CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentSupportAgreement CurrentSupportGeometry
  CurrentMeasurableRestriction CurrentMeasurableRestrictionWhole
  CurrentMeasurableRestrictionVariation CurrentMeasurableRestrictionIntersection
  CurrentSlicesUP CurrentSliceFlatLength CurrentOpenCarriedRestriction
  CurrentOpenAmbientVariationSealed CurrentAmbientVariation
  CurrentOpenAmbientVariationLaws DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  MeasureRestriction
  MeasureFiniteClosure MeasurePushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenGermRestriction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation FT := (current_domain R n F).
Local Notation C := (@current_space R h2 n F hF j).
Local Notation spt := (@current_support R h2 n F hF j).
Local Notation rep := (@is_integration_representable_current R h2 n j F hF).
Local Notation mu Q hQ := (@NormalisedCurrent.measure R h2 n j F hF Q hQ).
Local Notation cut Q hQ B hB := (@current_measurable_restriction R h2 n j F hF Q
  hQ B hB).
Local Notation lift B := ([set x : FT | B (set_val x)]).
Variable W : set XT.
Hypothesis hW : open W.
Variables T S : C.
Hypothesis (hT : rep T) (hS : rep S).
Hypothesis hSame : spt (T - S) `<=` ~` W.
Hypothesis (hWT : measure_measurable (mu T hT) (lift W))
  (hWS : measure_measurable (mu S hS) (lift W)).

(** Source for [gauss_green_germ_open_cut]: the original represented
    currents agreeing on an open neighbourhood give the same measure
    restriction there, as in the localization for 4.5.6, p. 479. *)
Lemma gauss_green_germ_open_cut : cut T hT (lift W) hWT = cut S hS (lift W) hWS.
Proof.
pose P := cut T hT (lift W) hWT.
have hP := @current_measurable_restriction_representable R h2 n j F hF T hT
  (lift W) hWT.
have hSP : spt (S - P) `<=` F `\` W.
  apply: (@current_support_difference_agreement R h2 n j F hF S P W hW).
  move=> phi hPhi.
  have eTP := @current_measurable_restriction_test_inside R h2 n j F hF T hT
    (lift W) hWT phi (fun x hx=> hPhi (set_val x) hx).
  rewrite eTP.
  have eTS := @current_test_disjoint_support_zero R h2 n j F hF (T-S) phi
    (fun x hx hp => (@hSame x hx) (@hPhi x hp)).
  rewrite linearB in eTS.
  by move/eqP: eTS; rewrite subr_eq0=> /eqP <-.
have hCarried : @CurrentOpenAmbientVariation.value R h2 n j F hF P hP (~` W) =
  0%E.
  rewrite current_open_ambient_variation_actual /measure_pushforward
    (@current_measurable_restriction_variation R h2 n j F hF T hT (lift W) hWT
      hP)
    /measure_restrict -preimage_setI setICr preimage_set0.
  exact: measure_empty (distribution_representation_measure
    (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n
      j F hF T hT))).
symmetry; exact: (@current_open_carried_restriction R h2 n j F W hF hW S P hS hP
  hWS hSP hCarried).
Qed.

(** Source for [gauss_green_germ_cut]: restricting once more within
    the neighbourhood preserves the equality of currents, as used
    for the compact characteristic cut in 4.5.6, p. 479. *)
Lemma gauss_green_germ_cut (B : set XT)
    (hB : B `<=` W) (hBT : measure_measurable (mu T hT) (lift B))
    (hBS : measure_measurable (mu S hS) (lift B)) :
  cut T hT (lift B) hBT = cut S hS (lift B) hBS.
Proof.
pose U := cut T hT (lift W) hWT.
pose V := cut S hS (lift W) hWS.
have hU := @current_measurable_restriction_representable R h2 n j F hF T hT
  (lift W) hWT.
have hV := @current_measurable_restriction_representable R h2 n j F hF S hS
  (lift W) hWS.
have hBU := @current_measurable_restriction_set_measurable R h2 n j F hF T hT
  (lift W) hWT hU (lift B) hBT.
have hBV := @current_measurable_restriction_set_measurable R h2 n j F hF S hS
  (lift W) hWS hV (lift B) hBS.
have eB : (lift W `&` lift B) = lift B.
  apply/seteqP; split=> x; first by move=> [_].
  by move=> hx; split; first exact: hB _ hx.
have hIntT := measure_measurable_intersection
  (distribution_representation_measure
    (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n j F hF T hT))) hWT hBT.
have hIntS := measure_measurable_intersection
  (distribution_representation_measure
    (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n j F hF S hS))) hWS hBS.
have eT := @current_measurable_restriction_intersection R h2 n j F hF T hT (lift
  W)
  hWT hU (lift B) hBT hBU hIntT.
have eS := @current_measurable_restriction_intersection R h2 n j F hF S hS (lift
  W)
  hWS hV (lift B) hBS hBV hIntS.
have eCuts : cut U hU (lift B) hBU = cut V hV (lift B) hBV.
  have hUV : U = V := gauss_green_germ_open_cut.
  exact: (@current_measurable_restriction_congruence R h2 n j F hF (lift B)
    U V hU hV hBU hBV hUV).
have eT' := @current_measurable_restriction_set_congruence R h2 n j F hF T hT
  (lift W `&` lift B) (lift B) hIntT hBT eB.
have eS' := @current_measurable_restriction_set_congruence R h2 n j F hF S hS
  (lift W `&` lift B) (lift B) hIntS hBS eB.
exact: eq_trans (esym (eq_trans eT eT')) (eq_trans eCuts (eq_trans eS eS')).
Qed.

(** Source for [gauss_green_germ_variation]: equality on the fixed
    open neighbourhood gives the same variation on every smaller
    set, as used for the shells in 4.5.6, p. 479. *)
Lemma gauss_green_germ_variation (B : set XT) : B `<=` W ->
  @current_ambient_variation R h2 n j T hT B = @current_ambient_variation R h2 n
    j S hS B.
Proof.
move=> hB.
have hU := @current_measurable_restriction_representable R h2 n j F hF T hT
  (lift W) hWT.
have hV := @current_measurable_restriction_representable R h2 n j F hF S hS
  (lift W) hWS.
have e := gauss_green_germ_open_cut.
have eMu : mu _ hU = mu _ hV.
  move: hU; rewrite e=> hU; by rewrite (Prop_irrelevance hU hV).
rewrite !(@current_measurable_restriction_variation R h2 n j F hF) in eMu.
have eB : (lift W `&` lift B) = lift B.
  apply/seteqP; split=> x; first by move=> [_].
  by move=> hx; split; first exact: hB _ hx.
have h := congr1 (fun m => m (lift B)) eMu.
by rewrite /measure_restrict eB in h.
Qed.
End GaussGreenGermRestriction.
