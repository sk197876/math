(** OpenAI (2026), Proposition 4.3. Variation on the
    compact parameter patch. *)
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
From OpenAI2026aer Require Import InwardSignedWeight SeparationDilation SeparationIsomorphism SeparationPullback.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationCoordinates.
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
Variables (phi : E -> T) (psi : T -> E) (Z : set Y).
Local Notation original K mu :=
  (measure_pushforward (phi : X -> Y) (measure_restrict mu (psi @` K))).
Local Notation cur mu := (original (F @` Z) mu).
Local Notation rescaled mu :=
  (measure_pushforward (fun x : X => (G (phi x) : Y))
    (measure_restrict mu ((fun y => psi (F y)) @` Z))).

(** Source for [aer_separation_coordinates]: blueprint
    eq:st:scaling. The change of variables precedes
    multiplication by the inverse volume. *)
Lemma aer_separation_coordinates (mu : set X -> \bar R) :
  rescaled mu = measure_pushforward (G : Y -> Y) (cur mu).
Proof.
by apply: funext=> B0; rewrite /measure_pushforward /measure_restrict image_comp.
Qed.

Variables (nu mu : set X -> \bar R) (rho sigma : set Y -> \bar R).
Hypotheses (mn : is_measure (cur nu)) (rn : is_radon_measure (cur nu))
  (mh : is_measure (cur mu)) (rh : is_radon_measure (cur mu)).
Variable q : R.
Hypotheses (qp : 0 <= q) (tv : aer_total_variation (aer_mass_action mn rn mh rh q) rho).

(** Source for [aer_separation_coordinate_variation]: blueprint
    eq:ct:node-hypotheses. The equality applies to each of
    the smaller balls appearing in the recursion. *)
Theorem aer_separation_coordinate_variation
    (mn1 : is_measure (rescaled nu)) (rn1 : is_radon_measure (rescaled nu))
    (mh1 : is_measure (rescaled mu)) (rh1 : is_radon_measure (rescaled mu)) :
  aer_total_variation (aer_mass_action mn1 rn1 mh1 rh1 q) sigma ->
  forall B0, sigma B0 = rho (F @` B0).
Proof.
move=> tv1.
refine (@aer_separation_variation_image R [the metricType R of Y]
  _ _ rho q mn rn mh rh qp tv _ _ sigma mn1 rn1 mh1 rh1 tv1 F G
  (@aer_separation_dilation_continuous R m a s sp) (@aer_separation_inverse_continuous R m a s sp)
  (@aer_base_dilationK R T a s sp) (@aer_base_inverseK R T a s sp) _ _).
all: by move=> B0; rewrite aer_separation_coordinates.
Qed.

Variables (S W : set X) (A P : set Y).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (pa : P `<=` A) (zp : F @` Z `<=` P).

(** Source for [aer_separation_coordinate_restriction]: blueprint
    eq:sx:signed:small. Restricting the two base measures
    controls the new variation by the given one. *)
Theorem aer_separation_coordinate_restriction
    (mn0 : is_measure (original P nu)) (rn0 : is_radon_measure (original P nu))
    (mh0 : is_measure (original P mu)) (rh0 : is_radon_measure (original P mu)) :
  aer_total_variation (aer_mass_action mn0 rn0 mh0 rh0 q) sigma ->
  forall B0, (rho B0 <= sigma B0)%E.
Proof.
move=> tv0.
have sub := subset_trans zp pa.
have eqn (m0 : set X -> \bar R) B0 :
    cur m0 B0 = original P m0 ((F @` Z) `&` B0).
  by rewrite (aer_compact_coordinate_mass chart sub)
    (aer_compact_coordinate_mass chart pa) setIA (setIidr zp).
exact (@aer_separation_restrict_variation R [the metricType R of Y] _ _ sigma q
  mn0 rn0 mh0 rh0 qp tv0 _ _ rho mn rn mh rh tv
  (fun B0 => (F @` Z) `&` B0) (fun B0 y h => h.2) (eqn nu) (eqn mu)).
Qed.
End SeparationCoordinates.
