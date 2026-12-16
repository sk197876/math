(** OpenAI (2026), Proposition 4.3. The test on
    the ball at the root of the descent. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP FiniteSignedRealIntegral MeasureIntegralUniqueness
  RadonCompactScalarIntegral CompactSupportFunctionUP.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities RealNormUP NormMetric InnerNormTopologyAdapters
  NormClassZeroTopology NormDifferentialUP NormClassOneUP NormRegularity
  HilbertFormCompactness MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP
  MeasureScaleIntegral MeasureRestriction MeasurePushforward RestrictedIntegralIdentity
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  NormCoordinateSystemUP TensorUP Hom MeasureSubsetIntegral RealMetricBackground
  RealSubsetIntegralGraph.
From OpenAI2026aer Require Import BaseDilation DilationBall CoordinateGradient MassVariation
  VariationOpen ScalarSelection ScalarScale RealIntegrals CompactCoordinates.
From OpenAI2026aer Require Import TotalVariation VariationTest.

From Federer Require Import NormMetricScaleContinuity.
From OpenAI2026aer Require Import InwardSignedWeight SeparationDilation ContactCombination.

From Allard Require Import AllardRadonMeasures AllardWeakTopology.

From Federer Require Import ProperMapUP RadonProperPushforward.
From OpenAI2026aer Require Import SeparationIsomorphism SeparationActionTransfer
  SeparationCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationUnitBall.
Variables (R : realType) (n m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation N := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Variables (a : T) (s : R).
Hypothesis sp : 0 < s.
Local Notation F := (aer_base_dilation a s).
Local Notation G := (aer_base_inverse a s).
Local Notation measure := (set Y -> \bar R).
Local Notation value := (@radon_value R Y).
Local Notation push u := (measure_pushforward (G : Y -> Y) u).
Local Notation act := (@aer_contact_combination R [the metricType R of Y]).

Local Notation fg := (@aer_base_dilationK R T a s sp).
Local Notation gf := (@aer_base_inverseK R T a s sp).
Local Notation unit := (C 0 4).
Local Notation scale := ((s^+m)^-1).
Local Notation total := (@aer_contact_total R [the metricType R of Y]).
Local Notation test := (@aer_inward_signed_weight R Y).
Variables (rho M H P Q D : measure) (q K c : R).

(** Source for [aer_separation_unit_mass]: blueprint
    eq:ct:node-hypotheses. The left side of the mass
    inequality on the unit ball includes the reciprocal
    of the volume factor. *)
Lemma aer_separation_unit_mass (d : R) :
  (total rho P Q (C a (4*s)%R) <= (d*s^+m)%:E)%E ->
  (scale%:E * total (push rho) (push P) (push Q) unit <= d%:E)%E.
Proof.
move=> size.
have eqn : G @^-1` unit = C a (4*s).
  rewrite (@aer_separation_inverse_image R Y F G fg gf)
    (@aer_separation_dilation_closed R m a s sp 0 4).
  by rewrite /aer_base_dilation scaler0 add0r mulrC.
have pos := exprn_gt0 m sp.
have sn : (0 <= scale%:E)%E by rewrite lee_fin invr_ge0 (ltW pos).
rewrite /aer_contact_total /measure_pushforward eqn.
apply: (le_trans (lee_wpmul2l sn size)).
have ne : s^+m != 0 by rewrite (gt_eqF pos).
by rewrite -EFinM lee_fin mulrCA (mulVf ne) mulr1.
Qed.

Hypotheses (mm : is_measure M) (rm : is_radon_measure M)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (md : is_measure D) (rd : is_radon_measure D).

(** Source for [aer_separation_unit_action]: blueprint
    eq:ct:separated-estimate. Return to the physical
    test without altering the far threshold. *)
Theorem aer_separation_unit_action (z : R) :
  (forall w, test 0 1 w ->
    scale * act (push M) (push H) (push P) (push Q) (push D) q K c w <= z) ->
  forall w, test a s w -> act M H P Q D q K c w <= z*s^+m.
Proof.
move=> bound w test0.
have unit0 := (@aer_inward_signed_dilation R m a s sp w).1 test0.
have hi := bound _ unit0.
rewrite (@aer_separation_action_transfer R m a s sp 0 1 (fun x => w (F x))
  ltr01 unit0 M H P Q D q K c mm rm mh rh mp pr mq rq md rd) in hi.
have eqn : (fun x => w (F (G x))) = w by apply: funext=> x; rewrite gf.
by rewrite eqn mulrC ler_pdivrMr ?exprn_gt0 in hi.
Qed.
End SeparationUnitBall.
