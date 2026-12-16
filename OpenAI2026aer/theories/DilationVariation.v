(** OpenAI (2026), Corollary 2.8. The mass estimate
    on a ball in the original coordinates. *)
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
From OpenAI2026aer Require Import TotalVariation VariationTest DilationTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationVariation.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation N := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation K := (@compactly_supported_continuous_functions R Y).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Variables (a : T) (s : R).
Hypothesis sp : 0 < s.
Local Notation F := (aer_base_dilation a s).
Local Notation G := (aer_base_inverse a s).
Local Notation U := [set x : Y | N x < 1].
Local Notation D := (C a (4*s)).
Local Notation c := ((s^+m)^-1).
Local Notation shift mu := (measure_pushforward (G : Y -> Y) (measure_restrict mu D)).
Local Notation loc mu := (measure_scale c (shift mu)).
Variables (nu mu rho : set Y -> \bar R).
Hypotheses (mn : is_measure nu) (rn : is_radon_measure nu)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Variables (q : nat).
Local Notation M := (aer_mass_action mn rn mm rm q%:R).
Hypothesis tv : aer_total_variation M rho.
Variables (b : T -> R) (count : T -> \bar R) (A delta d L J w : R).
Variables (ln : is_measure (loc nu)) (pn : is_radon_measure (loc nu))
  (lm : is_measure (loc mu)) (pm : is_radon_measure (loc mu)).
Local Notation M0 := (aer_mass_action ln pn lm pm q%:R).
Local Notation err := ((J+A*((8+4*q%:R)*L))*d).

(** Source for [aer_dilation_action]: blueprint st:scaling
    and eq:st:ML. The same factor occurs in both terms of the
    signed mass excess. *)
Lemma aer_dilation_action (g : Y -> R) :
  K g -> real_function_support g `<=` B a s ->
  M0 (fun x => g (F x)) = c * M g.
Proof.
move=> kg sg.
have [kf _] := aer_dilation_test sp kg sg.
have iv := aer_dilation_integral sp sg mn rn (radon_compact_integral_laws mn rn kg).
have iw := aer_dilation_integral sp sg mm rm (radon_compact_integral_laws mm rm kg).
rewrite (aer_mass_action_value ln pn lm pm q%:R kf iv iw) /aer_mass_action.
by ring.
Qed.

(** Source for [aer_dilation_variation]: blueprint eq:lt:weighted-scalar.
    Apply Lemma 2.5 in the normalised coordinates. Take the
    supremum in the original coordinates, with the integer fixed. *)
Theorem aer_dilation_variation :
  aer_ball_selection b ln pn lm pm count A delta d L J w q ->
  (rho (B a s) <= (s^+m * err)%:E)%E.
Proof.
move=> sel.
apply: (aer_total_variation_open tv (@metric_open_ball_open R Y a s))=> g kg gb sg.
have [kf sf] := aer_dilation_test sp kg sg.
have hi := aer_selected_test sel kf (fun x => gb (F x)) sf.
have rp := exprn_gt0 m sp.
have cp : 0 < c by rewrite invr_gt0.
rewrite (aer_dilation_action kg sg) normrM (ger0_norm (ltW cp)) in hi.
have hi' := ler_wpM2l (ltW rp) hi.
by rewrite mulrA (mulfV (lt0r_neq0 rp)) mul1r in hi'.
Qed.
End DilationVariation.
