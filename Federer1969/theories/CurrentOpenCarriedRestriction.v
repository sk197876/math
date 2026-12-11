(** Federer (1969), 4.2.29, p. 435. Agreement of open test
    actions gives the literal ambient measurable restriction
    whenever the current on the right is carried by the patch. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  CurrentSpaces CurrentDomain CurrentIntegrationCriterion
  CurrentRepresentableLinear
  CurrentSupportGeometry CurrentSupportAgreement CurrentRadonSupport
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentSlicesUP CurrentVariationSubadditive CurrentMassZeroDetection
  CurrentScaledVariationAndOrientation CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MeasureUP MeasureBasic MeasureRestriction MeasureScaleIntegral
  MeasurePushforward
  MeasureAlmostBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentOpenCarriedRestriction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Variables W V : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Hypothesis hV : @open XT V.
Local Notation WT := (current_domain R n W).
Local Notation C := (@current_space R h2 n W hW p).
Local Notation spt := (@current_support R h2 n W hW p).
Local Notation Rep := (@is_integration_representable_current R h2 n p W hW).
Local Notation mu Q hQ := (@NormalisedCurrent.measure R h2 n p W hW Q hQ).
Local Notation var Q hQ := (@CurrentOpenAmbientVariation.value R h2 n p W hW
  Q hQ).
Local Notation B := [set x : WT | V (set_val x)].
Variables T P : C.
Variables (hT : Rep T) (hP : Rep P).
Hypothesis hb : measure_measurable (mu T hT) B.
Local Notation Q := (@current_measurable_restriction R h2 n p W hW T hT B hb).

(** Source for [current_open_carried_restriction]: the
    literal measurable current identity of Federer 4.2.29,
    p. 435, for an ambient current whose variation is
    carried by the actual open patch. *)
Theorem current_open_carried_restriction :
  spt (T-P) `<=` W `\` V -> var P hP (~` V) = 0%E -> Q = P.
Proof.
move=> hSupp hCarried.
have hQ := @current_measurable_restriction_representable R h2 n p W hW T hT B
  hb.
have hS : spt (Q-P) `<=` W `\` V.
  apply: (@current_support_difference_agreement R h2 n p W hW Q P V hV).
  move=> phi hPhi.
  rewrite (@current_measurable_restriction_test_inside R h2 n p W hW T hT B
  hb phi).
  - have h := @current_test_disjoint_support_zero R h2 n p W hW (T-P) phi
      (fun x hx hp => (@hSupp x hx).2 (@hPhi x hp)).
    rewrite linearB in h.
    by move/eqP: h; rewrite subr_eq0=> /eqP.
  by move=> x hx; exact: (@hPhi (set_val x) hx).
have hD := @represented_current_difference R h2 n p W hW Q P hQ hP.
have hN : Rep (-P).
  have h := @represented_current_difference R h2 n p W hW 0 P
    (@represented_current_zero R h2 n p W hW) hP.
  by rewrite sub0r in h.
have hScale : mu (-P) hN = mu P hP.
  have hN' : Rep ((-1 : R) *: P) by rewrite scaleN1r.
  have h := @current_scaled_variation R h2 n p W hW P hP (-1) hN'.
  move: hN' h; rewrite scaleN1r=> hh h.
  rewrite (Prop_irrelevance hh hN) /measure_scale normrN1 in h.
  rewrite h; by apply: funext=> A; rewrite mul1e.
have hMuP : mu P hP (~` B) = 0%E.
  by move: hCarried; rewrite (@current_open_ambient_variation_actual R h2 n p
  W hW P hP)
    /measure_pushforward.
have hMuQ : mu Q hQ (~` B) = 0%E.
  rewrite (@current_measurable_restriction_variation R h2 n p W hW T hT B hb hQ)
    /measure_restrict setICr.
  exact: measure_empty (distribution_representation_measure
    (normalised_distribution_representation_laws (@NormalisedCurrent.laws R
  h2 n p W hW T hT))).
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2
  n p W hW (Q-P) hD)).
have hOut : mu (Q-P) hD (~` B) = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
  have h := @current_variation_subadditive R h2 n p W hW Q (-P) hQ hN hD (~` B).
  by rewrite hScale hMuP hMuQ add0e in h.
have hIn : mu (Q-P) hD B = 0%E.
  apply: (@measure_null_subset R WT _ hm _ _ _
    (@current_radon_outside_support_null R h2 n p W hW (Q-P) hD)).
  by move=> x hx hs; exact: (@hS (set_val x) hs).2 hx.
have hMass : mu (Q-P) hD setT = 0%E.
  rewrite -(setUCr B).
  exact: (@measure_null_union R WT _ hm B (~` B) hIn hOut).
have e : Q-P = 0.
  apply: (@current_mass_zero_implies_zero R h2 n p W hW (Q-P)).
  rewrite -(@current_open_ambient_variation_total R h2 n p W hW (Q-P) hD)
    (@current_open_ambient_variation_actual R h2 n p W hW (Q-P) hD)
    /measure_pushforward preimage_setT; exact hMass.
by move/eqP: e; rewrite subr_eq0=> /eqP.
Qed.
End CurrentOpenCarriedRestriction.
