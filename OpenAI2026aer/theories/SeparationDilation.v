(** OpenAI (2026), Proposition 4.3. Physical balls
    corresponding to the cells and the nodes. *)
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
From OpenAI2026aer Require Import InwardSignedWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationDilation.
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
Let fg := aer_base_dilationK a sp.
Let gf := aer_base_inverseK a sp.

(** Source for [aer_separation_inverse_distance]: blueprint
    eq:st:scaling. The inverse map has ratio one over s. *)
Lemma aer_separation_inverse_distance (x y : Y) :
  @mdist R Y (G x) (G y) = s^-1 * mdist x y.
Proof.
have eqn := aer_inward_scaled_distance a sp (G x) (G y).
by rewrite !gf in eqn; rewrite eqn mulrA mulVf ?gt_eqF // mul1r.
Qed.

(** Source for [aer_separation_dilation_continuous]: blueprint
    eq:st:scaling. *)
Lemma aer_separation_dilation_continuous : continuous (F : Y -> Y).
Proof.
apply: (@metric_fixed_lipschitz_continuous R Y Y _ s (ltW sp))=> x y.
by rewrite (aer_inward_scaled_distance a sp).
Qed.

(** Source for [aer_separation_inverse_continuous]: blueprint
    eq:st:scaling. *)
Lemma aer_separation_inverse_continuous : continuous (G : Y -> Y).
Proof.
have pos : 0 <= s^-1 by rewrite invr_ge0 (ltW sp).
apply: (@metric_fixed_lipschitz_continuous R Y Y _ _ pos)=> x y.
by rewrite aer_separation_inverse_distance.
Qed.

(** Source for [aer_separation_dilation_closed]: blueprint
    eq:ct:node-hypotheses. The centre of the physical ball
    need not coincide with the origin of the chart. *)
Lemma aer_separation_dilation_closed (x : Y) (r : R) :
  F @` (C x r) = C (F x) (s*r).
Proof.
have eqn y : C (F x) (s*r) (F y) <-> C x r y.
  by rewrite /metric_closed_ball /= (aer_inward_scaled_distance a sp) (ler_pM2l sp).
apply/seteqP; split.
- by move=> _ [y cy <-]; exact ((eqn y).2 cy).
move=> y cy; exists (G y); last exact (gf y).
by apply/(eqn _).1; rewrite gf.
Qed.

(** Source for [aer_separation_dilation_open]: blueprint
    ct:new-matching. The open inner balls carry the lists. *)
Lemma aer_separation_dilation_open (x : Y) (r : R) :
  F @` (B x r) = B (F x) (s*r).
Proof.
have eqn y : B (F x) (s*r) (F y) <-> B x r y.
  by rewrite /metric_open_ball /= (aer_inward_scaled_distance a sp) (ltr_pM2l sp).
apply/seteqP; split.
- by move=> _ [y cy <-]; exact ((eqn y).2 cy).
move=> y cy; exists (G y); last exact (gf y).
by apply/(eqn _).1; rewrite gf.
Qed.

(** Source for [aer_separation_dilation_weight]: blueprint
    eq:ct:separated-estimate. A weight at a node of radius
    r corresponds to a physical weight of radius s times r. *)
Theorem aer_separation_dilation_weight (x : Y) (r : R) (w : Y -> R) :
  @aer_inward_signed_weight R Y x r w ->
  @aer_inward_signed_weight R Y (F x) (s*r) (fun u => w (G u)).
Proof.
move=> [size diff off]; constructor=> //.
- move=> y z.
  have hi := ler_wpM2l (ltW sp) (diff (G y) (G z)).
  rewrite -(aer_inward_scaled_distance a sp) !gf in hi.
  by rewrite mulrCA.
move=> y far; apply: off.
rewrite -(ler_pM2l sp) -(aer_inward_scaled_distance a sp) gf.
exact far.
Qed.
End SeparationDilation.
