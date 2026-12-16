(** MK2, Lemma 6.11, p. 18. The affine map x |-> a+r*x
    sends the unit ball to the original ball and multiplies
    Lebesgue measure by r to the power of the dimension. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormTopologyAdapters InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  EuclideanLebesgueTranslation AffineDilation ProjectedVolumeDilation
  MeasureUP MeasureRestriction PartialZeroExtension MeasurePushforward MeasureScaleIntegral MeasureSubsetIntegral
  ScaledSubsetIntegralTransport MeasureIntegralGraphEquivalence PartialFunctionPrecomposition
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  MeasurableFunctionUP MeasurableGraphEquivalence MeasureAlmostUP
  PushforwardMeasurabilityTransfer.
Import Order.TTheory GRing.Theory Num.Theory.
From Giusti2003 Require Import InteriorAffineBallMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAffineVolumeTransport.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : X) (r : R).
Hypothesis hr : 0 < r.
Definition mk2_6_11_ball_coordinate (x : E) : E := a+r*:x.
Definition mk2_6_11_ball_coordinate_inverse (x : E) : E := r^-1*:(x-a).
Local Notation f := mk2_6_11_ball_coordinate.
Local Notation g := mk2_6_11_ball_coordinate_inverse.
Local Notation B := [set x : E | `|x|<1].
Local Notation U := [set x : E | NX (x-a)<r].

Lemma mk2_6_11_ball_coordinate_cancel : cancel f g.
Proof. exact: giusti_10_35_ball_coordinate_cancel. Qed.
Lemma mk2_6_11_ball_coordinate_inverse_cancel : cancel g f.
Proof. exact: giusti_10_35_ball_coordinate_inverse_cancel. Qed.

Lemma mk2_6_11_ball_coordinate_membership x : B x <-> U (f x).
Proof. exact: giusti_10_35_ball_coordinate_membership. Qed.

Lemma mk2_6_11_ball_coordinate_image_measure (S : set E) :
  Leb (f @` S) = ((r^+m)%:E*Leb S)%E.
Proof. exact: giusti_10_35_ball_coordinate_image_measure. Qed.

Lemma mk2_6_11_ball_coordinate_pushforward :
  measure_pushforward f Leb = measure_scale (r^+m)^-1 Leb.
Proof. exact: giusti_10_35_ball_coordinate_pushforward. Qed.

Theorem mk2_6_11_ball_coordinate_integral (u : E -> R) v :
  is_measure_subset_integral Leb U (real_total_integrand u) v%:E ->
  is_measure_subset_integral Leb B (real_total_integrand (fun x => u (f x))) ((r^+m)^-1*v)%:E.
Proof. exact: giusti_10_35_ball_coordinate_integral. Qed.
Lemma mk2_6_11_restricted_ball_coordinate_pushforward :
  measure_pushforward f (measure_restrict Leb B) = measure_scale (r^+m)^-1 (measure_restrict Leb U).
Proof. exact: giusti_10_35_restricted_ball_coordinate_pushforward. Qed.

Lemma mk2_6_11_ball_coordinate_measurable (T : topologicalType) (u : E -> T) :
  is_measure_measurable_function (measure_restrict Leb U) (partial_function_total u) ->
  is_measure_measurable_function (measure_restrict Leb B) (partial_function_total (fun x => u (f x))).
Proof. exact: giusti_10_35_ball_coordinate_measurable. Qed.

Lemma mk2_6_11_ball_coordinate_almost_everywhere (P : set E) :
  measure_almost_everywhere (measure_restrict Leb U) P ->
  measure_almost_everywhere (measure_restrict Leb B) (f @^-1` P).
Proof. exact: giusti_10_35_ball_coordinate_almost_everywhere. Qed.
End DirichletAffineVolumeTransport.
