(** Federer (1969), 4.1.31(2), pp.389–390:
    the chosen precompact chart patch has
    finite Hausdorff measure. This is derived
    from the earlier compact-submanifold theorem
    on the actual compact inverse-chart image;
    finiteness of an entire original component
    is neither assumed nor asserted. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP LipschitzBasic
  MetricLipschitzCompactImage MetricClosedBalls NormCoordinateSystemUP
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction CompactSubmanifoldRectifiable
  RectifiableSetUP HausdorffMeasure MeasureUP MeasureBasic
  SubmanifoldCompactChartUP SubmanifoldCompactChartExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CompactChartMeasure.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation S := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation SI := (inner_metric_space (@euclidean_inner_productP R m)).
Variables U B : set X.
Variable b : X.
Variables T0 : set X.
Variables V0 : set S.
Variables (phi : X->S) (psi : S->X).
Variables (T : set X) (Z : set S) (c : S) (r : R).
Variables (Phi : X->S) (F : S->X).
Hypothesis hPatch : @is_submanifold_compact_coordinate_patch R n m U B b
  T0 V0 phi psi T Z c r Phi F.
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Variable W : set X.
Hypothesis hW : @open XT W.
Hypothesis hWT : W `<=` T.
Local Notation Q := (B `&` W).
Local Notation A := (@metric_closed_ball R SI c r).
Local Notation H := (@hausdorff_measure R XT m).

(** Source for [submanifold_compact_chart_finite_patch]:
    the actual local patch used in
    the constancy comparison is a class-one
    submanifold of finite Hausdorff measure.
    The containing compact image is only
    an internal witness.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem submanifold_compact_chart_finite_patch :
  @is_euclidean_submanifold R n m 1%N Q /\ (H Q< +oo)%E.
Proof.
have hA : @compact SI A := @euclidean_inner_closed_ball_compact R m c r.
have hLip : @is_metric_lipschitz R SI IT A F.
  have [L [hL hBound]] := compact_coordinate_inverse_extension_lipschitz hPatch.
  exists L; split; first exact: hL.
  exact: (@metric_lipschitz_bound_restrict R SI IT setT A F L
    (fun _ _=>Logic.I) hBound).
have hImageCompact := @metric_lipschitz_compact_image R SI IT A F hA hLip.
have hImageB : F @` A `<=` B.
  move=> x [u hu <-].
  rewrite (compact_coordinate_inverse_extension_agreement hPatch hu).
  exact: (norm_coordinate_backward_membership (compact_coordinate_original_chart hPatch)
    (compact_coordinate_source_subset hPatch
      (compact_coordinate_source_compact_inside hPatch hu))).1.
have hFinite := @compact_submanifold_measure_rectifiable R n m 1%N B (F @` A)
  (leqnn 1) hB hImageB hImageCompact.
have hQImage : Q `<=` F @` A.
  move=> x [hBx hxW].
  have hxT := @hWT x hxW.
  have hParameter := compact_coordinate_forward_image hPatch hxT.
  have hParameterA : A (phi x) := ltW hParameter.
  exists (phi x); first exact: hParameterA.
  rewrite (compact_coordinate_inverse_extension_agreement hPatch hParameterA).
  have hInclusion : T `<=` T0 := compact_coordinate_target_subset hPatch.
  exact (@norm_coordinate_base_inverse R X S NX
    (inner_norm (@euclidean_inner_productP R m)) hNX
    (inner_norm_real_norm (@euclidean_inner_productP R m)) B T0 V0 phi psi 1%N
    (compact_coordinate_original_chart hPatch) x hBx (@hInclusion x hxT)).
split; first exact: euclidean_submanifold_open_restriction hB hW.
rewrite inner_own_norm_hausdorff.
exact: le_lt_trans (measure_mono (@hausdorff_measure_is_measure R IT m) hQImage) hFinite.2.
Qed.

(** Source for [submanifold_compact_chart_patch_compact_finite]:
    the preceding finite local patch supplies
    exactly the original compact-test finiteness
    hypothesis for its orientation current.
    This concerns Q alone, not the
    whole component of the original B.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem submanifold_compact_chart_patch_compact_finite :
  forall K : set XT,compact K->K `<=` U->(H (Q `&` K)< +oo)%E.
Proof.
move=> K _ _.
apply: (le_lt_trans _ submanifold_compact_chart_finite_patch.2).
apply: (measure_mono (@hausdorff_measure_is_measure R XT m)).
by move=> x hx; exact: hx.1.
Qed.
End CompactChartMeasure.
