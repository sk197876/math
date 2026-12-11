(** Federer (1969), 4.1.31(2), p. 390:
    Hausdorff measure is positive on every
    nonempty relatively open manifold patch.
    Its actual trace therefore has full
    support on the original point type B.
    Use the original measure-support laws
    of 2.2.1, p. 60. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  InnerOwnNormTopology HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanSubmanifoldUP HausdorffMeasure
  SubmanifoldHausdorffOpenMass OpenSubspaceMeasure SubspaceBorelRegularMeasure
  MeasureUP MeasureAlmostBasic MeasureSupportUP MeasureSupportLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory.
Local Open Scope classical_set_scope.

Section SubmanifoldTraceSupport.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation H := (@hausdorff_measure R XT m).
Local Notation source := (@open_subspace_measure R XT B H).

(** Source for [submanifold_hausdorff_trace_full_support]:
    the original positive relative-open-mass
    sentence in 4.1.31(2), p. 390,
    on the actual relative point type.
    Ambient closedness and finite global
    Hausdorff measure are unnecessary. *)
Theorem submanifold_hausdorff_trace_full_support :
  @is_euclidean_submanifold R n m 1 B ->
  is_measure_support source (@setT BT).
Proof.
move=> hB; constructor; first exact: closedT.
move=> b; split; last by move=> _.
move=> _ O hO hOb hNull.
have hNear := open_nbhs_nbhs (conj hO hOb).
rewrite (@nbhsE BT) in hNear.
have [V [[W hW hWV] hVb hVO]] := hNear.
have hWb : W (set_val b).
  have h : (set_val @^-1` W) b by rewrite hWV.
  exact h.
have hNonnull := @submanifold_relative_open_hausdorff_nonzero R n m B W
  (set_val b) hB hW (set_valP b) hWb.
apply: hNonnull.
rewrite -inner_own_norm_hausdorff.
change (H (B `&` W) = 0%E).
apply: (measure_null_subset (@hausdorff_measure_is_measure R XT m) _ hNull).
move=> x [hBX hWX].
pose a : BT := exist _ x (mem_set hBX).
exists a; last reflexivity.
apply: hVO; by rewrite -hWV.
Qed.

(** Source for [submanifold_hausdorff_trace_open_positive]:
    the precise positive mass used to
    upgrade the overlap equation to
    every point in 4.1.31(2),
    p. 390. Empty carriers are included. *)
Theorem submanifold_hausdorff_trace_open_positive :
  @is_euclidean_submanifold R n m 1 B ->
  forall O : set BT, open O -> O !=set0 -> (0 < source O)%E.
Proof.
move=> hB O hO [b hOb].
have hMeasure := @subspace_image_measure_laws R XT B H
  (@hausdorff_measure_is_measure R XT m).
exact: (measure_support_positive_neighborhood hMeasure
  (submanifold_hausdorff_trace_full_support hB) b).1 Logic.I O hO hOb.
Qed.
End SubmanifoldTraceSupport.
