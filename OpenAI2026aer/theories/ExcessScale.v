(** OpenAI (2026), Lemma 5.1. Dilation of the exceptional set. *)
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

From Federer Require Import HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  TopologicalBorel BorelFunctionUP BorelFunctionBasic.
From OpenAI2026aer Require Import ExcessProtection ContactCombination.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessScale.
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
Local Notation vol := (@euclidean_lebesgue_measure R m).

(** Source for [aer_excess_scale_volume]: blueprint
    eq:st:scaling. Only the upper bound for the
    inverse image volume is needed. *)
Lemma aer_excess_scale_volume (Z : set Y) :
    ((s^+m)%:E * vol Z <= vol (G @^-1` Z))%E.
Proof.
have map : @is_metric_lipschitz_bound R Y Y setT G s^-1.
  split; first by rewrite invr_ge0 (ltW sp).
  by move=> x y _ _; rewrite (aer_separation_inverse_distance a sp).
have sub : Z `<=` G @` (G @^-1` Z).
  move=> x zx; exists (F x); last exact (aer_base_dilationK a sp x).
  by rewrite /preimage /= (aer_base_dilationK a sp).
have le := le_trans (measure_mono (@hausdorff_measure_is_measure R Y m) sub)
  (@hausdorff_lipschitz_on_bound R Y Y setT G s^-1 m (G @^-1` Z)
    map (subsetT _)).
rewrite (@euclidean_hausdorff_spherical_lebesgue R m Z).1
  (@euclidean_hausdorff_spherical_lebesgue R m (G @^-1` Z)).1 in le.
have vp := exprn_gt0 m sp.
have vn : (0 <= (s^+m)%:E)%E by rewrite lee_fin (ltW vp).
have high := lee_wpmul2l vn le.
by rewrite muleA -EFinM exprVn mulfV ?gt_eqF // mul1e in high.
Qed.

Variables (M H rho P Q : measure) (q K h b : R).

(** Source for [aer_excess_scale_split]: blueprint ex:bottom.
    The pushforward measures have yet to be multiplied
    by the inverse volume. The threshold absorbs this
    factor in the meantime. *)
Theorem aer_excess_scale_split :
    0 < b -> aer_excess_split M H rho P Q q K h b ->
    aer_excess_split (push M) (push H) (push rho) (push P) (push Q)
      q K h (s^+m*b).
Proof.
move=> bp [Z [bz pay good]].
exists (F @^-1` Z); split.
- exact (borel_function_preimage
    (continuous_borel_function (@aer_separation_dilation_continuous R m a s sp)) bz).
- move=> U sub.
  have keep : G @^-1` U `<=` Z.
    by move=> x gx; have := sub _ gx; rewrite /preimage /= (aer_base_inverseK a sp).
  have bn : (0 <= b%:E)%E by rewrite lee_fin (ltW bp).
  have le := lee_wpmul2l bn (aer_excess_scale_volume U).
  rewrite muleA -EFinM [b*_]mulrC in le.
  exact (le_trans le (pay _ keep)).
move=> U bu sub.
have keep : G @^-1` U `<=` ~` Z.
  move=> x gx zx; apply: (sub _ gx).
  by rewrite /preimage /= (aer_base_inverseK a sp).
have bg := borel_function_preimage
  (continuous_borel_function (@aer_separation_inverse_continuous R m a s sp)) bu.
exact (good _ bg keep).
Qed.
End ExcessScale.
