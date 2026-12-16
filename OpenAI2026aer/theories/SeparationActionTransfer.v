(** OpenAI (2026), Proposition 4.3. The five terms of
    the signed test in physical coordinates. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationActionTransfer.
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
Variables (x : Y) (r : R) (w : Y -> R).
Hypotheses (rp : 0 < r) (test : @aer_inward_signed_weight R Y x r w).
Local Notation W := (fun z : Y => w (G z)).

(** Source for [aer_separation_value_transfer]: blueprint
    eq:ct:node-hypotheses. The pullback has compact support
    in the physical chart. *)
Lemma aer_separation_value_transfer (u : measure) :
  is_measure u -> is_radon_measure u -> value (push u) w = value u W.
Proof.
move=> mu ru.
have wt := @aer_separation_dilation_weight R m a s sp x r w test.
have kw := (aer_inward_signed_compact (mulr_gt0 sp rp) wt).1.
exact (radon_valueP (@aer_real_pushforward R Y u mu Y G w _
  (radon_value_integral mu ru kw))).
Qed.

Variables (M H P Q D : measure) (q K c : R).
Hypotheses (mm : is_measure M) (rm : is_radon_measure M)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (md : is_measure D) (rd : is_radon_measure D).

(** Source for [aer_separation_action_transfer]: blueprint
    eq:ct:node-conclusion. The far part of the tilt uses
    the same change of variables as the whole tilt. *)
Theorem aer_separation_action_transfer :
  act (push M) (push H) (push P) (push Q) (push D) q K c w =
  act M H P Q D q K c W.
Proof.
by rewrite /aer_contact_combination (aer_separation_value_transfer mm rm)
  (aer_separation_value_transfer mh rh) (aer_separation_value_transfer mp pr)
  (aer_separation_value_transfer mq rq) (aer_separation_value_transfer md rd).
Qed.
End SeparationActionTransfer.
