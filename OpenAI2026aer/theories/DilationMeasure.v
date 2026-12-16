(** OpenAI (2026), Corollary 2.8. Restriction and
    dilation of the measures in the parameter space. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationMeasure.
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
Local Notation Z := (C (0:T) 4).
Local Notation D := (C a (4*s)).
Local Notation c := ((s^+m)^-1).
Local Notation shift mu := (measure_pushforward (G : Y -> Y) (measure_restrict mu D)).
Local Notation loc mu := (measure_scale c (shift mu)).
Variables (S W : set X) (A P : set Y) (phi : E -> T) (psi : T -> E).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (pa : P `<=` A) (dp : D `<=` P).
Local Notation original mu :=
  (measure_pushforward (phi : X -> Y) (measure_restrict mu (psi @` P))).
Local Notation rescaled mu :=
  (measure_pushforward (fun x : X => (G (phi x) : Y))
    (measure_restrict mu ((fun y => psi (F y)) @` Z))).

(** Source for [aer_dilation_intersection]: blueprint st:scaling
    and eq:lt:weighted-scalar. The larger parameter set P contains
    the closed ball used to define the local measures. *)
Lemma aer_dilation_intersection (L : set Y) :
  P `&` (D `&` (G @^-1` L)) = F @` (Z `&` L).
Proof.
have eq y : D (F y) <-> Z y.
  rewrite /metric_closed_ball /= (aer_dilation_distance a sp)
    [s*_]mulrC (ler_pM2r sp).
  by rewrite metric_sym inner_metric_distanceE subr0.
apply/seteqP; split.
- move=> y [_ [dy ly]].
  exists (G y); last exact (aer_base_inverseK a sp y).
  split=> //; apply: (eq _).1; by rewrite (aer_base_inverseK a sp).
move=> _ [y [zy ly] <-].
have dy := (eq y).2 zy.
split; first exact (@dp _ dy).
by split=> //; rewrite /preimage /= (aer_base_dilationK a sp).
Qed.

(** Source for [aer_dilation_measure]: blueprint eq:lt:weighted-scalar.
    The measure computed in the smaller chart is the restriction
    of the original coordinate measure followed by the inverse
    dilation and the volume normalisation. *)
Theorem aer_dilation_measure (mu : set X -> \bar R) :
  measure_scale c (rescaled mu) = loc (original mu).
Proof.
have da : D `<=` A by move=> y dy; exact (@pa _ (@dp _ dy)).
have [_ sub _] := aer_dilation_closed sp da.
have sys := aer_base_coordinate_system a sp chart.
apply: funext=> L.
rewrite /measure_scale (aer_compact_coordinate_mass sys sub).
have eq : shift (original mu) L = original mu (D `&` (G @^-1` L)) by [].
rewrite eq (aer_compact_coordinate_mass chart pa) aer_dilation_intersection.
by rewrite image_comp.
Qed.
End DilationMeasure.
