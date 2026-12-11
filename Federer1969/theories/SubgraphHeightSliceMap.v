(** Federer (1969), 4.5.9 (12)–(13), p. 489. The height target of
    4.3.1 is R^1, and its volume form pulls back to DY_{n+1}. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityOperations NormFiniteLinearBound
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockLinearMaps EuclideanCoordinateForms FiniteCoordinates
  AlternatingForms AlternatingDual AlternatingSum AlternatingProduct
  AlternatingUnit AlternatingZero ScalarCoefficients CovectorProductNaturality
  OneFormIdentification OneFormProductHead OneFormPullbackIdentification
  EuclideanScalarCoordinateMaps NormDifferentialLinear
  NormalTopSlab NormalTopSlabForm NormalTopForms LipschitzUP LipschitzBasic
  MapSliceBallForm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightSliceMap.
Variable R : realType.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation hU := (@normal_top_whole_interior R n).

(** Source for [subgraph_height_map]: the last-coordinate function
    of Federer 4.5.9 (12), p. 489, presented on the R^1 target of
    4.3.1, p. 437. *)
Definition subgraph_height_map : Hom X Y :=
  @euclidean_last_block_map R n 1.

(** Source for [subgraph_height_map_value]: the last coordinate
    Y_{n+1} of Federer 4.5.9 (12), p. 489, is the unique real
    coordinate of the height map. *)
Lemma subgraph_height_map_value x :
  subgraph_height_map x ord0 = @normal_top_height R n x.
Proof.
by rewrite /subgraph_height_map /euclidean_last_block_map /=
  /euclidean_last_block ffunE.
Qed.

(** Source for [subgraph_height_map_bounded]: the coordinate
    projection in Federer 4.5.9 (12), p. 489, is a bounded linear
    map by the finite-dimensional result of 3.1.1, p. 209. *)
Lemma subgraph_height_map_bounded : norm_bounded_linear NX NY
  subgraph_height_map.
Proof.
exact: (norm_finite_linear_bounded hNX hNY (@coordinate_basisP R N)
  subgraph_height_map).
Qed.

(** Source for [subgraph_height_map_local_lipschitz]: the last
    coordinate in Federer 4.5.9 (12), p. 489, satisfies the local
    Lipschitz hypothesis of 4.3.1, p. 435. *)
Lemma subgraph_height_map_local_lipschitz : @is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) setT
  subgraph_height_map.
Proof.
apply: metric_lipschitz_is_local.
have [M [hM hB]] := subgraph_height_map_bounded.
have hM1 : 0 < M + 1 := ltr_wpDl hM ltr01.
exists (M + 1); split; first exact: hM1.
split; first exact: ltW hM1.
move=> x y _ _.
rewrite !real_norm_metric_distanceE -linearB.
apply: le_trans (hB _) _; apply: ler_wpM2r.
- exact: (real_seminorm_nonnegative hNX.1 _).
- by rewrite lerDl ler01.
Qed.

(** Source for [subgraph_height_map_smooth]: the coordinate map in
    Federer 4.5.9 (12), p. 489, is smooth by the linear case of
    3.1.11, p. 221. *)
Lemma subgraph_height_map_smooth :
  norm_class_all_orders hNX hNY setT subgraph_height_map.
Proof.
move=> j; exact: (@norm_class_linear R X Y NX NY hNX hNY setT
  subgraph_height_map j hU subgraph_height_map_bounded).
Qed.

Hypothesis h2 : (1 + 1 : R) != 0.

(** Source for [subgraph_height_volume_covector]: the constant
    4.3.1 volume form of R^1 consists of its single coordinate
    covector. This is the volume form used in 4.5.9 (12), p. 489. *)
Lemma subgraph_height_volume_covector :
  @map_slice_volume_form R h2 1 = @euclidean_coordinate_form R 1 ord0.
Proof.
rewrite /map_slice_volume_form omega_lambda_top_product
  original_one_forms_wedge_head original_one_forms_wedge_empty.
apply: (can_inj (@form_includeK R Y R^o 1)).
rewrite (@form_wedge_include R h2 Y R^o _ (scalar_bilinear R) 1 0
  (@euclidean_coordinate_form R 1 ord0) (@zero_form R Y R^o 1)).
change (alternating_wedge h2 (scalar_bilinear R)
  (form_include (@euclidean_coordinate_form R 1 ord0))
  (coefficient_form Y (1 : R^o)) =
  form_include (@euclidean_coordinate_form R 1 ord0)).
exact: (@alternating_unit_right R h2 Y R^o (fun a b : R^o => a * b)
  (scalar_bilinear R) 1 (@mulr1 R)).
Qed.

(** Source for [subgraph_height_volume_pullback]: the pullback of
    the one-dimensional Omega of 4.3.1, p. 437, is the last-coordinate
    covector used in Federer 4.5.9 (12)–(13), p. 489. *)
Lemma subgraph_height_volume_pullback :
  A_m_dual (hom_as_linear subgraph_height_map)
    (@map_slice_volume_form R h2 1) = @normal_top_last_covector R n.
Proof.
rewrite subgraph_height_volume_covector /normal_top_last_covector
  /euclidean_coordinate_form original_pullback_one_form.
congr (one_form _).
apply: hom_ext => x; rewrite hom_compE.
change (subgraph_height_map x ord0 = x (rshift n ord0)).
by rewrite subgraph_height_map_value normal_top_height_value.
Qed.
End SubgraphHeightSliceMap.
