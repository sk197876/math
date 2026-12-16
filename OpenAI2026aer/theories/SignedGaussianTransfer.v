(** OpenAI (2026), Lemma 5.3. Pullback on the comparison ball. *)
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
From OpenAI2026aer Require Import InwardSignedWeight SeparationDilation ContactCombination SeparationActionTransfer.

From Allard Require Import AllardRadonMeasures AllardWeakTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedGaussianTransfer.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation N := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Variables (a : T) (s : R).
Hypothesis sp : 0 < s.
Local Notation F := (aer_base_dilation a s).
Local Notation G := (aer_base_inverse a s).
Local Notation measure := (set Y -> \bar R).
Local Notation value := (@radon_value R Y).
Local Notation push u := (measure_pushforward (G : Y -> Y) u).
Local Notation act := (@aer_contact_combination R [the metricType R of Y]).
Variables (x : Y) (r : R).
Hypothesis rp : 0 < r.
Variables (M H P Q D : measure) (q K c : R).
Hypotheses (mm : is_measure M) (rm : is_radon_measure M)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (md : is_measure D) (rd : is_radon_measure D).

(** Source for [aer_signed_gaussian_transfer]: blueprint
    eq:ct:separated-estimate and eq:ex:threshold-cells.
    The volume factor of the original ball cancels.
    The radius r remains in unit coordinates. *)
Theorem aer_signed_gaussian_transfer (U : R) :
  (forall f, @aer_inward_signed_weight R Y (F x) (s* r) f ->
    act M H P Q D q K c f <= U*(s* r)^+m) ->
  forall w, @aer_inward_signed_weight R Y x r w ->
    (s^+m)^-1* act (push M) (push H) (push P) (push Q) (push D) q K c w <= U* r^+m.
Proof.
move=> physical w test.
have wt := @aer_separation_dilation_weight R m a s sp x r w test.
rewrite (@aer_separation_action_transfer R m a s sp x r w rp test M H P Q D q K c
  mm rm mh rh mp pr mq rq md rd).
have hp := exprn_gt0 m sp.
apply: (le_trans (ler_wpM2l (ltac:(by rewrite invr_ge0 ltW) : 0 <= (s^+m)^-1) (physical _ wt))).
by rewrite exprMn mulrCA [_^-1*(_*_)]mulrA mulVf ?(gt_eqF hp) // mul1r.
Qed.
End SignedGaussianTransfer.
