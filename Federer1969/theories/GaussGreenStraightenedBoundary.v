(** Federer (1969), 4.1.31, p. 391:
    transfer the original open set
    and its connected boundary through
    the actual 3.1.23 coordinate change.
    The exact face identity is
    derived from the opaque coordinate
    laws, not assumed for the
    transformed source. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormRegularity NormDiffeomorphismUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct HomeomorphismUP
  NormGlobalDiffeomorphismTopology HomeomorphismClosureImage
  CoveringFamilyUP FiniteNormContinuousBoundedImage
  GaussGreenHalfBoxUP GaussGreenBoundaryStraighteningUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Section StraightenedBoundary.
Variable R : realType.
Variable j : nat.
Local Notation X := (R_n R (j+1)%N).
Local Notation Y := (R_n R j.+1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (j+1)%N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R j.+1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R (j+1)%N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R j.+1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variables A B : set X.
Variable b : X.
Variables (F : X->Y) (g : Y->X).
Hypothesis hMaps : @is_gauss_green_boundary_straightening R j B b F g.

(** Source for [gauss_green_straightened_boundary_face]:
    the actual image of B
    intersects W in exactly x_1=0,
    as required by 4.1.31,
    p. 391. All original face
    points and both inverse laws
    are used. *)
Theorem gauss_green_straightened_boundary_face :
  (F @` B) `&` (@gauss_green_unit_cube R j.+1)=@gauss_green_middle_face R j.
Proof.
have hD := gauss_green_straightening_diffeomorphism hMaps.
apply/seteqP; split=> y.
- move=> [[x hx hFx] hW].
  apply: (@gauss_green_straightening_face R j B b F g hMaps y hW).1.
  by rewrite -hFx (@norm_diffeomorphism_left_inverse R X Y NX NY hNX hNY
    (fun _=>True) (fun _=>True) F g 1%N hD x Logic.I).
- move=> hFace; split; last exact hFace.1.
  exists (g y).
  + exact: (@gauss_green_straightening_face R j B b F g hMaps y hFace.1).2 hFace.
  + exact: (@norm_diffeomorphism_right_inverse R X Y NX NY hNX hNY
      (fun _=>True) (fun _=>True) F g 1%N hD y Logic.I).
Qed.

(** Source for [gauss_green_straightened_open_boundary]:
    the original openness and boundary
    relation remain valid after the
    global coordinate change in 4.1.31,
    p. 391. The image boundary
    is derived from the actual
    inverse, without a new caller
    properness or image hypothesis. *)
Theorem gauss_green_straightened_open_boundary :
  @open XT A -> B=(@closure XT A `\` A) ->
  @open YT (F @` A) /\
    F @` B=(@closure YT (F @` A) `\` (F @` A)).
Proof.
move=> hA hBoundary.
have hH := @norm_global_diffeomorphism_homeomorphism R X Y NX NY hNX hNY F g 1%N
  (gauss_green_straightening_diffeomorphism hMaps).
split; first exact: (@homeomorphism_with_inverse_open_map XT YT F g hH A hA).
rewrite hBoundary; exact (@homeomorphism_open_boundary_image XT YT F g hH A).
Qed.

(** Source for [gauss_green_straightened_boundary_connected]:
    the original connected boundary remains
    connected in the first-coordinate normal
    form, 4.1.31, p. 391. *)
Theorem gauss_green_straightened_boundary_connected :
  @connected XT B -> @connected YT (F @` B).
Proof.
move=> hB.
have hH := @norm_global_diffeomorphism_homeomorphism R X Y NX NY hNX hNY F g 1%N
  (gauss_green_straightening_diffeomorphism hMaps).
exact (@connected_continuous_connected XT YT B F hB
  (continuous_subspaceT (homeomorphism_continuous hH))).
Qed.

(** Source for [gauss_green_straightened_set_bounded]: the
    original bounded A stays bounded
    after the actual global coordinate
    change, 4.1.31, p. 391.
    No global bound on a
    general class-one derivative is presumed. *)
Theorem gauss_green_straightened_set_bounded :
  @metric_set_bounded R XT A -> @metric_set_bounded R YT (F @` A).
Proof.
move=> hA.
exact: (@finite_norm_continuous_bounded_image R X Y NX NY hNX hNY (j+1)%N
  (@coordinate_basis R (j+1)%N) (@coordinate_basisP R (j+1)%N) A F hA
  (norm_class_continuous (norm_diffeomorphism_forward_class
    (gauss_green_straightening_diffeomorphism hMaps)))).
Qed.
End StraightenedBoundary.
