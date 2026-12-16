(** Calderón–Zygmund (1952), Chapter I. Integration of
    coordinate derivatives of compactly supported functions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From CalderonZygmund1952 Require Import CellIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactPartial.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).

(** Source for [cz_partial]: blueprint eq:weak:L2. Use the
    ordinary derivative in the indicated coordinate direction. *)
Definition cz_partial (i : 'I_m) (f g : V -> R) :=
  forall x, der f x i (g x).

(** Source for [cz_supported]: blueprint eq:weak:support. *)
Definition cz_supported (s : R) (f : V -> R) :=
  forall x, s < N x -> f x = 0.

Variables (f g : V -> R) (i : 'I_m) (s : R).
Local Notation K := (@Build_smooth_compact_set R V N hN (fun _ => True)
  [set x : V | N (x-0) <= s] (fun _ _ => I)
  (@finite_norm_closed_ball_compact R V m e (@coordinate_basisP R m) N hN 0 s)).

(** Source for [cz_compact_integral]: blueprint eq:weak:L2.
    Compact support gives summability before any integration
    by parts. *)
Lemma cz_compact_integral :
  norm_class_zero N abs (fun _ => True) f -> cz_supported s f ->
  exists b, int f b.
Proof.
move=> cf off.
apply: (@norm_compact_scalar_summable R V N hN vol mv
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m) K f cf).
move=> x nx; apply: off; rewrite ltNge; apply/negP=> le.
by apply: nx; rewrite /= subr0.
Qed.

(** Source for [cz_partial_value]: blueprint eq:weak:L2 and
    Federer 3.1.1. Identify a partial derivative with evaluation
    at the corresponding basis vector. *)
Lemma cz_partial_value (D : V -> Hom V R^o) :
  (forall x, diff f x (D x)) -> cz_partial i f g ->
  (fun x => D x (e i)) = g.
Proof.
move=> df pg; apply: funext=> x.
exact (norm_partial_derivative_unique hR
  (norm_differential_partial hN hR (df x) i) (pg x)).
Qed.

(** Source for [cz_partial_exists]: blueprint eq:weak:L2 and
    Federer 4.1.2. The same compact ball contains the support
    of every partial derivative. *)
Lemma cz_partial_exists :
  smooth f -> cz_supported s f ->
  exists u, [ /\ smooth u, cz_supported s u & cz_partial i f u ].
Proof.
move=> sf off.
have [u [D [su [ou [df eq]]]]] :=
  @compact_scalar_kernel_directional_exists R m f s (e i) sf off.
exists u; split=> // x; rewrite -eq.
exact (norm_differential_partial hN hR (df x) i).
Qed.

(** Source for [cz_partial_integral_zero]: blueprint eq:weak:L2.
    The integral of a derivative vanishes by translation
    invariance, Federer 4.1.1, p. 346. *)
Lemma cz_partial_integral_zero :
  norm_class hN hR (fun _ => True) f 1%N -> cz_supported s f ->
  cz_partial i f g -> int g 0.
Proof.
move=> cf off pg.
have [D cd] := (@norm_class_firstP R V R^o N abs hN hR (fun _ => True) f).1 cf.
have df x := @norm_class_one_differential R V R^o N abs _ _ _ cd x I.
rewrite -(cz_partial_value df pg).
apply: (@compact_scalar_directional_integral_zero R V N hN m e (@coordinate_basisP R m)
  vol mv (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m)
  (@euclidean_distribution_measure_translation R m) K f D (e i) cd).
move=> x nx; apply: off; rewrite ltNge; apply/negP=> le.
by apply: nx; rewrite /= subr0.
Qed.
End CompactPartial.
