(** Federer (1969), 4.1.31, p. 391:
    the original middle-face orientation is
    e_2 wedge ... wedge e_n.
    Its actual parametrisation is the
    existing last-coordinate inclusion, an isometry
    with inverse the original last-block
    projection. Dimension n=1 retains the
    empty exterior product. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanBlockCoordinates EuclideanBlockLinearMaps
  EuclideanBlockMetricIsometries ExteriorGrading FiniteExteriorPowers ExteriorMaps
  ExteriorMapNormContinuity CurrentCartesianCoordinateOrientation
  CurrentCartesianPointInclusion GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry
  GaussGreenHalfBoxProductGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [gauss_green_middle_face_vector]: the
    literal ordered e_2 wedge ...
    wedge e_n in the half-box
    boundary display of 4.1.31,
    p. 391. The index shift
    preserves every original transverse coordinate. *)
Definition gauss_green_middle_face_vector (R : realType) j :
    exterior_power (R_n R j.+1) j :=
  e_lambda (fun i : 'I_j=>@coordinate_basis R j.+1 (rshift 1%N i))
    (ord_tuple j).

(** Source for [gauss_green_middle_face_exterior_inclusion]:
    the literal middle-face orientation is
    the actual image of the
    original transverse coordinate orientation,
    supporting 4.1.31, p. 391. *)
Theorem gauss_green_middle_face_exterior_inclusion (R : realType) j :
  exterior_power_map (hom_as_linear (@euclidean_last_injection_map R 1%N j)) j
    (e_lambda (@coordinate_basis R j) (ord_tuple j))=
    @gauss_green_middle_face_vector R j.
Proof.
rewrite exterior_power_map_e_lambda /gauss_green_middle_face_vector.
have hFamily : (hom_as_linear (@euclidean_last_injection_map R 1%N j) \o
    @coordinate_basis R j)=
    (fun i : 'I_j=>@coordinate_basis R j.+1 (rshift 1%N i)).
  apply: funext=> i; exact: current_cartesian_last_coordinate_basis.
by rewrite hFamily.
Qed.

(** Source for [gauss_green_middle_face_image]: the
    actual middle face of W
    is exactly the image of
    its original transverse cube,
    4.1.31, p. 391. No point
    of the face is removed
    through a support or closure
    replacement. *)
Theorem gauss_green_middle_face_image (R : realType) j :
  (@euclidean_last_injection R 1%N j) @` (@gauss_green_unit_cube R j)=
    @gauss_green_middle_face R j.
Proof.
apply/seteqP; split=> x.
- move=> [y hy <-]; split.
  + apply:(@gauss_green_unit_cube_join R 1%N j (0:R_n R 1%N) y).2;split;last exact hy.
    move=> i; by rewrite ffunE normr0 ltr01.
  + change (euclidean_block_join ((0:R_n R 1%N),y) ord0=0).
    rewrite -(@gauss_green_first_block_coordinate R j
      (euclidean_block_join ((0:R_n R 1%N),y))).
    by rewrite euclidean_block_joinK ffunE.
- move=> [hCube hFirst].
  pose y := @euclidean_last_block_map R 1%N j x.
  exists y.
  + have hBlocks := (gauss_green_unit_cube_join
      (@euclidean_block_split R 1%N j x).1
      (@euclidean_block_split R 1%N j x).2).1.
    have hJoin:gauss_green_unit_cube (euclidean_block_join (@euclidean_block_split R 1%N j x)).
      by rewrite euclidean_block_splitK.
    exact:(hBlocks hJoin).2.
  + have hZero : @euclidean_first_block_map R 1%N j x=0.
      apply/ffunP=> i; rewrite (ord1 i).
      change ((@euclidean_block_split R 1%N j x).1 ord0=(0:R_n R 1%N) ord0).
      by rewrite (@gauss_green_first_block_coordinate R j x) hFirst ffunE.
    have hDecomposition := @euclidean_block_linear_decomposition R 1%N j x.
    change (x=@euclidean_first_injection_map R 1%N j
      (@euclidean_first_block_map R 1%N j x)+@euclidean_last_injection R 1%N j y)
      in hDecomposition.
    rewrite hZero linear0 add0r in hDecomposition.
    exact: esym hDecomposition.
Qed.

(** Source for [gauss_green_middle_face_isometry]: the
    Hausdorff action on the original
    coordinate face in 4.1.31,
    p. 391, uses precisely the
    old Euclidean isometry of its
    transverse factor. *)
Theorem gauss_green_middle_face_isometry (R : realType) j :
  cancel (@euclidean_last_injection R 1%N j)
    (@euclidean_last_block_map R 1%N j) /\
  forall x y : inner_metric_space (@euclidean_inner_productP R j),
    @mdist R (inner_metric_space (@euclidean_inner_productP R j.+1))
      (@euclidean_last_injection R 1%N j x)
      (@euclidean_last_injection R 1%N j y)=mdist x y.
Proof.
split.
- exact: euclidean_last_block_injectionK.
- move=> x y; exact: (@euclidean_last_injection_metric R 1%N j x y).
Qed.
