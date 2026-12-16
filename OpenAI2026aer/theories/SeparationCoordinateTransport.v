(** OpenAI (2026), Proposition 4.3. Measures on
    the parameter domain of a dilated chart. *)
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

Section SeparationCoordinateTransport.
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
Local Notation cf := (@aer_separation_dilation_continuous R m a s sp).
Local Notation cg := (@aer_separation_inverse_continuous R m a s sp).
Local Notation unit := (C 0 4).

(** Source for [aer_separation_transport_domain]: blueprint
    eq:ct:node-hypotheses. Retain the whole compact set,
    including the part outside the ball of radius four. *)
Lemma aer_separation_transport_domain (K : set Y) :
  compact K -> C a (4*s) `<=` K ->
  let Z : set Y := G @` K in [ /\ compact Z, F @` Z = K & unit `<=` Z ].
Proof.
move=> ck room Z.
have eqn : F @` Z = K.
  apply/seteqP; split.
  - by move=> _ [_ [x kx <-] <-]; rewrite gf.
  by move=> x kx; exists (G x); [exists x|exact (gf x)].
split=> //; first exact (continuous_compact (continuous_subspaceT cg) ck).
move=> x bx; exists (F x); last exact (fg x).
apply: room.
have sub := @aer_separation_dilation_closed R m a s sp 0 4.
have zero : F 0 = a by rewrite /aer_base_dilation scaler0 add0r.
rewrite zero mulrC in sub; by rewrite -sub; exists x.
Qed.

(** Source for [aer_separation_transport_coordinates]: blueprint
    eq:st:scaling. The two coordinate restrictions agree
    also on the boundary of the compact set. *)
Lemma aer_separation_transport_coordinates (phi : E -> T) (psi : T -> E)
    (K Z : set Y) (mu : set X -> \bar R) :
  F @` Z = K ->
  measure_pushforward (fun x : X => (G (phi x) : Y))
    (measure_restrict mu ((fun y => psi (F y)) @` Z)) =
  push (measure_pushforward (phi : X -> Y) (measure_restrict mu (psi @` K))).
Proof.
by move=> <-; exact: aer_separation_coordinates.
Qed.

(** Source for [aer_separation_transport_radon]: blueprint
    eq:st:scaling. The inverse coordinate dilation is
    proper, with inverse the direct dilation. *)
Lemma aer_separation_transport_radon (mu : measure) :
  is_measure mu -> is_radon_measure mu ->
  is_measure (push mu) /\ is_radon_measure (push mu).
Proof.
move=> mm rm; split; first exact: measure_pushforward_is_measure.
apply: (@proper_continuous_radon_pushforward R Y Y mu mm rm G
  (radon_hausdorff rm) (radon_locally_compact rm) cg).
move=> K ck.
rewrite (@aer_separation_inverse_image R Y F G fg gf).
exact (continuous_compact (continuous_subspaceT cf) ck).
Qed.

Variables (M H rho : measure) (q : R).
Hypotheses (mm : is_measure M) (rm : is_radon_measure M)
  (mh : is_measure H) (rh : is_radon_measure H)
  (tv : aer_total_variation (aer_mass_action mm rm mh rh q) rho).

(** Source for [aer_separation_transport_variation]: blueprint
    eq:st:variation and eq:ct:node-hypotheses. Transport
    the variation itself before dividing by the volume. *)
Lemma aer_separation_transport_variation :
  0 <= q ->
  exists (m1 : is_measure (push M)) (r1 : is_radon_measure (push M))
    (m2 : is_measure (push H)) (r2 : is_radon_measure (push H)),
    aer_total_variation (aer_mass_action m1 r1 m2 r2 q) (push rho).
Proof.
move=> qn.
have [m1 r1] := aer_separation_transport_radon mm rm.
have [m2 r2] := aer_separation_transport_radon mh rh.
have [sigma ts] := aer_mass_variation m1 r1 m2 r2 qn.
have eqn : push rho = sigma.
  apply: funext=> B0; rewrite /measure_pushforward
    (@aer_separation_inverse_image R Y F G fg gf).
  symmetry; exact (@aer_separation_variation_image R Y M H rho q
    mm rm mh rh qn tv _ _ sigma m1 r1 m2 r2 ts F G cf cg fg gf
    (fun _ => erefl) (fun _ => erefl) B0).
by exists m1,r1,m2,r2; rewrite eqn.
Qed.
End SeparationCoordinateTransport.
