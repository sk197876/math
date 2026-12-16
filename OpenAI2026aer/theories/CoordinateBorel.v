(** OpenAI (2026), Corollary 2.8. Borel sets for
    the two terms of the defect measure on the chart. *)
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
From Federer Require Import PushforwardMeasurableSets BorelFunctionUP BorelFunctionBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateBorel.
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
Variables (S W : set X) (A P : set Y) (phi : E -> T) (psi : T -> E).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cp : compact P) (pa : P `<=` A).
Variable mu : set X -> \bar R.
Local Notation coordinate :=
  (measure_pushforward (phi : X -> Y) (measure_restrict mu (psi @` P))).

(** Source for [aer_coordinate_borel]: blueprint eq:lt:weighted-scalar.
    Measurability of Borel sets transfers to the coordinate measure
    without a finiteness assumption on the defect. *)
Lemma aer_coordinate_borel :
  (forall Z, borel_set Z -> measure_measurable mu Z) ->
  forall L, borel_set L -> measure_measurable coordinate L.
Proof.
move=> bm L bl.
have [p [c agree]] := aer_compact_coordinates chart cp pa.
have same : coordinate = measure_pushforward p (measure_restrict mu (psi @` P)).
  apply: funext=> Z; rewrite /measure_pushforward /measure_restrict.
  congr (mu _); apply/seteqP; split=> y [dy hy]; split=> //;
    by move: hy; rewrite /preimage /= (agree y dy).
rewrite same; apply: pushforward_measurable_from_preimage.
apply: measure_restrict_measurable.
exact (bm _ (borel_function_preimage (continuous_borel_function c) bl)).
Qed.

(** Source for [aer_coordinate_patch]: blueprint eq:lt:polynomial-dilation.
    A subset of the chosen compact parameter set represents its
    entire image. *)
Lemma aer_coordinate_patch (L : set Y) :
  L `<=` P -> coordinate L = mu (psi @` L).
Proof.
move=> sub.
have eq : P `&` L = L by apply/seteqP; split; [exact: subIsetr|move=> y ly; split=> //; exact (sub y ly)].
by rewrite (aer_compact_coordinate_mass chart pa) eq.
Qed.
End CoordinateBorel.
