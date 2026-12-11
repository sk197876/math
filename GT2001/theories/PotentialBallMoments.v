(** Gilbarg and Trudinger (2001), Theorem 7.17, pp. 163–164.
    A class-one field on a neighbourhood of a closed ball has
    bounded values and bounded classical gradient there. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanNormClosedBalls HilbertFormCompactness RealNormUP NormMetric
  NormClassOneUP NormClassOneDirectionalField NormCompactFunctionBound
  NormClassZeroTopology EuclideanDistributionMeasureContext LocalUniquenessExample
  Hom FiniteCoordinates FieldCoordinateExpansion RealMetricBackground BorelFunctionUP BorelFunctionBasic
  TopologicalBorel.
From GT2001 Require Import SobolevClassicalGradient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallMoments.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation M := (real_line_metric R).
Local Notation ex := (@coordinate_basis R n).
Variables (u : X -> R^o) (D : X -> Hom X R^o).
Hypothesis hD : is_norm_class_one_field NX NS setT u D.
Local Notation G := (@gt_classical_gradient R n D).
Variables (c : T) (r : R).
Local Notation K := [set y : XT | NX (y-c) <= r].

Local Lemma gt_7_17_closed_norm_ball_compact : compact K.
Proof.
by rewrite -(@euclidean_norm_closed_ballE R n c r); exact: euclidean_norm_closed_ball_compact.
Qed.

Lemma gt_7_17_value_borel : @is_borel_function T M u.
Proof.
apply: continuous_borel_function=> x.
have hx := @norm_class_zero_continuous_at R X R^o NX NS GX GS setT u x
  (norm_class_one_zero hD) Logic.I.
exact: (continuous_comp (@euclidean_distribution_inner_to_norm R n x)
  (continuous_comp hx (@scalar_norm_to_line_continuous R (u x)))).
Qed.

Lemma gt_7_17_value_bound :
  exists B : R, 0 < B /\ forall y, NX (y-c) <= r -> `|u y| <= B.
Proof.
exact: (@norm_class_zero_compact_bounded R X R^o NX NS GX GS setT K u
  gt_7_17_closed_norm_ball_compact (fun _ _ => Logic.I) (norm_class_one_zero hD)).
Qed.

Theorem gt_7_17_gradient_length_bound_on_ball :
  exists B : R, 0 <= B /\ forall y, NX (y-c) <= r -> NX (G y) <= B.
Proof.
have hComponents (i : 'I_n) : exists M : R, 0 < M /\ forall y, K y -> `|D y (ex i)| <= M.
  exact: (@norm_class_zero_compact_bounded R X R^o NX NS GX GS setT K
    (fun y => D y (ex i)) gt_7_17_closed_norm_ball_compact (fun _ _ => Logic.I)
    (@norm_class_one_directional_continuous R X R^o NX NS GX GS setT u D (ex i) hD)).
have [B hB] := choice hComponents.
exists (\sum_(i < n) B i*NX (ex i)); split.
- apply: sumr_ge0=> i _; exact: mulr_ge0 (ltW (hB i).1) (inner_norm_nonnegative hX _).
move=> y hy.
have e : G y = \sum_(i < n) (D y (ex i))*:ex i.
  rewrite -{1}(@field_coordinate_expansion R n (G y)).
  by apply: eq_bigr=> i _; rewrite /gt_classical_gradient ffunE.
rewrite e.
apply: le_trans (@real_seminorm_sum R X NX GX.1 'I_n (fun i => (D y (ex i))*:ex i)) _.
apply: ler_sum=> i _; rewrite inner_normZ.
exact: (@ler_wpM2r R (NX (ex i)) (inner_norm_nonnegative hX _) _ _ ((hB i).2 y hy)).
Qed.
End BallMoments.
