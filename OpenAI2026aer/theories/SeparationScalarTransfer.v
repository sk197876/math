(** OpenAI (2026), Proposition 4.3. The mass bound and
    the two radii in the scalar estimate after dilation. *)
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
From OpenAI2026aer Require Import InwardSignedWeight SeparationDilation SeparationIsomorphism.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationScalarTransfer.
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
Local Notation v := (s^+m).
Local Notation w := (v^-1).

(** Source for [aer_separation_inverse_volume]: blueprint
    eq:ct:cell-density. Remove the inverse volume after
    estimating the mass of a rescaled ball. *)
Lemma aer_separation_inverse_volume (p : \bar R) (u D g : R) :
  (w%:E * p <= (D*u^+m*g)%:E)%E ->
  (p <= (D*g*(s*u)^+m)%:E)%E.
Proof.
move=> cap.
have vp := exprn_gt0 m sp.
have vn : (0 <= v%:E)%E by rewrite lee_fin; exact: ltW vp.
have bound := lee_wpmul2l vn cap.
rewrite muleA -EFinM mulfV ?gt_eqF // mul1e -EFinM in bound.
have eqn : D*g*(s*u)^+m = v*(D*u^+m*g) by rewrite exprMn; ring.
by rewrite eqn.
Qed.

Variables (rho sigma P Q P1 Q1 : measure).
Hypotheses (tv : forall B0, sigma B0 = rho (F @` B0))
  (pp : P1 = measure_pushforward (G : Y -> Y) P)
  (qq : Q1 = measure_pushforward (G : Y -> Y) Q).
Local Notation total := (fun Z => (sigma Z+P1 Z+Q1 Z)%E).
Local Notation mass := (fun Z => (rho Z+P Z+Q Z)%E).
Local Notation energy Z := ((P Z+Q Z)%E).
Local Notation en Z := ((P1 Z+Q1 Z)%E).

(** Source for [aer_separation_scalar_coordinates]: blueprint
    eq:ct:cell-density. The same change of variables applies
    to all three summands, including the variation. *)
Lemma aer_separation_scalar_coordinates (x : Y) (r : R) :
  total (C x r) = mass (C (F x) (s*r)%R) /\
  en (C x r) = energy (C (F x) (s*r)%R).
Proof.
have pre := @aer_separation_inverse_image R [the metricType R of Y] F G
  (@aer_base_dilationK R T a s sp) (@aer_base_inverseK R T a s sp) (C x r).
by rewrite tv pp qq /measure_pushforward pre (@aer_separation_dilation_closed R m a s sp x r).
Qed.

(** Source for [aer_separation_scalar_transfer]: blueprint
    eq:ct:nearhit-scalar. The scalar estimate on the physical
    chart compares the two masses with a common volume factor. *)
Theorem aer_separation_scalar_transfer (x : Y) (r D g K : R) :
  (w%:E * total (C x (20*r)%R) <= (D*r^+m*g)%:E)%E ->
  ((mass (C (F x) (20*(s*r))%R) <= (D*g*(s*r)^+m)%:E)%E ->
    (mass (C (F x) (s*r)%R) <= K%:E * energy (C (F x) (20*(s*r))%R))%E) ->
  (w%:E * total (C x r) <= K%:E * (w%:E * en (C x (20*r)%R)))%E.
Proof.
move=> cap cost.
have tr := aer_separation_scalar_coordinates x (20*r)%R.
rewrite mulrCA in tr.
rewrite tr.1 in cap.
have wn : (0 <= w%:E)%E by rewrite lee_fin invr_ge0; exact: exprn_ge0 _ (ltW sp).
rewrite (aer_separation_scalar_coordinates x r).1 tr.2 muleCA.
exact (lee_wpmul2l wn (cost (aer_separation_inverse_volume cap))).
Qed.
End SeparationScalarTransfer.
