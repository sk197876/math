(** Federer (1969), 4.1.31, p.391:
    the original middle face has
    positive finite j-dimensional Hausdorff
    measure. Its actual last-coordinate
    isometry identifies this measure with
    the volume 2^j of the
    original transverse cube. No current
    representation or regularity assumption is
    used in this supporting measure calculation. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness NormMetric
  EuclideanBlockLinearMaps EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  EuclideanHausdorffLebesgue InnerOwnNormTopology HausdorffMeasure
  HausdorffIsometricEmbedding GaussGreenHalfBoxUP GaussGreenMiddleFaceGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [gauss_green_unit_cube_volume]:
    the actual open cube W
    of 4.1.31, p.391,
    has its original Lebesgue volume
    2^j. The empty coordinate product
    at j=0 has volume one. *)
Theorem gauss_green_unit_cube_volume (R:realType) j:
  @euclidean_lebesgue_measure R j (@gauss_green_unit_cube R j)=
    ((2:R)^+j)%:E.
Proof.
have hCube:@gauss_green_unit_cube R j=
    [set x:R_n R j|forall i,(-1:R)<x i<1].
  apply/seteqP;split=>x hx i.
  - by rewrite -ltr_norml;exact:hx i.
  - by rewrite ltr_norml;exact:hx i.
have hBounds:forall i:'I_j,(-1:R)<=1.
  move=> i; exact: (le_trans (@lerN10 R) (@ler01 R)).
rewrite hCube (@euclidean_open_box R j (fun _=>(-1:R)) (fun _=>(1:R)) hBounds).
have hWidth:(1:R)-(-1)= 2 by ring.
by rewrite hWidth prodr_const card_ord.
Qed.

(** Source for [gauss_green_middle_face_hausdorff_volume]:
    exact Hausdorff measure of the
    original face in 4.1.31,
    p.391, using its unchanged
    isometric parametrisation and the old
    H^j=L^j theorem. The norm
    metric is the actual current-space
    metric, identified by its proved
    own-norm Hausdorff law. *)
Theorem gauss_green_middle_face_hausdorff_volume (R:realType) j:
  @hausdorff_measure R (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) j
    (@gauss_green_middle_face R j)=((2:R)^+j)%:E.
Proof.
have [hLeft hDistance]:=@gauss_green_middle_face_isometry R j.
have hMeasure:=@hausdorff_isometric_embedding_invariance R
  (inner_metric_space (@euclidean_inner_productP R j))
  (inner_metric_space (@euclidean_inner_productP R j.+1))
  (@euclidean_last_injection R 1%N j) (@euclidean_last_block_map R 1%N j)
  hLeft hDistance j (@gauss_green_unit_cube R j).
rewrite gauss_green_middle_face_image in hMeasure.
rewrite inner_own_norm_hausdorff hMeasure.
rewrite (@euclidean_hausdorff_spherical_lebesgue R j
  (@gauss_green_unit_cube R j)).1.
exact:gauss_green_unit_cube_volume.
Qed.

(** Source for [gauss_green_middle_face_hausdorff_positive_finite]:
    the nonzero finite measure needed
    for the literal coefficient comparison
    in 4.1.31, p.391.
    No positive-degree premise is needed
    for this supporting measure fact. *)
Theorem gauss_green_middle_face_hausdorff_positive_finite (R:realType) j:
  (0<@hausdorff_measure R (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) j
    (@gauss_green_middle_face R j)< +oo)%E.
Proof.
rewrite gauss_green_middle_face_hausdorff_volume.
apply/andP;split;last exact:ltry.
rewrite lte_fin;apply:exprn_gt0;by rewrite ltr0n.
Qed.
