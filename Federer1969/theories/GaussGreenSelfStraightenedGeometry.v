(** Federer (1969), 4.1.31, p. 391:
    the actual whole-space class-one
    straightening preserves all original
    bounded-open and connected-boundary hypotheses.
    Its exact middle face and
    support point are derived from
    the preceding original map laws. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormRegularity NormClassOneUP
  NormDiffeomorphismUP NormGlobalDiffeomorphismTopology HomeomorphismUP
  HomeomorphismClosureImage FiniteNormContinuousBoundedImage
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates CoveringFamilyUP EuclideanSubmanifoldUP
  NormDiffeomorphismSubmanifoldImage GaussGreenHalfBoxUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SelfStraightenedGeometry.
Variable R : realType.
Variable j : nat.
Local Notation n := j.+2.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Variables A : set X.
Hypothesis hOpen : @open XT A.
Hypothesis hBound : @metric_set_bounded R XT A.
Hypothesis hNonempty : exists x, A x.
Local Notation B := (@closure XT A `\` A).
Hypothesis hConnected : @connected XT B.
Hypothesis hB : @is_euclidean_submanifold R n j.+1 1 B.
Variable b : X.
Hypothesis hBb : B b.
Variables F g : X -> X.
Hypothesis hD : is_norm_diffeomorphism hNX hNX Full Full F g 1%N.
Hypothesis hCentre : F b = 0.
Hypothesis hFace : forall y, @gauss_green_unit_cube R n y ->
  (B (g y) <-> @gauss_green_middle_face R j.+1 y).
Local Notation Aimage := (F @` A).
Local Notation Bimage := (F @` B).

(** Source for [gauss_green_self_straightened_geometry]:
    all original geometric hypotheses
    survive the supported C1 coordinate
    change in 4.1.31, p. 391.
    Boundedness follows from finite-dimensional
    compact continuity, not from a
    false global Lipschitz bound for F. *)
Theorem gauss_green_self_straightened_geometry :
  @open XT Aimage /\ @metric_set_bounded R XT Aimage /\
  (exists y, Aimage y) /\
  Bimage = (@closure XT Aimage `\` Aimage) /\
  @connected XT Bimage /\
  @is_euclidean_submanifold R n j.+1 1 Bimage /\
  Bimage `&` (@gauss_green_unit_cube R n) = @gauss_green_middle_face R j.+1 /\
  Bimage 0.
Proof.
have hHomeomorphism := @norm_global_diffeomorphism_homeomorphism R X X NX NX
  hNX hNX F g 1%N hD.
have hOpenImage := @homeomorphism_with_inverse_open_map XT XT F g
  hHomeomorphism A hOpen.
have hBoundImage := @finite_norm_continuous_bounded_image R X X NX NX hNX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) A F hBound
  (norm_class_continuous (norm_diffeomorphism_forward_class hD)).
have hSomeImage : exists y, Aimage y.
  have [x hx] := hNonempty; exists (F x); by exists x.
have hBoundaryImage := @homeomorphism_open_boundary_image XT XT F g hHomeomorphism A.
have hConnectedImage : @connected XT Bimage.
  exact (@connected_continuous_connected XT XT B F hConnected
    (continuous_subspaceT (homeomorphism_continuous hHomeomorphism))).
have hManifoldImage := @norm_diffeomorphism_submanifold_image R n j.+1
  Full Full B F g hD (fun _ _ => Logic.I) hB.
have hFaceImage : Bimage `&` (@gauss_green_unit_cube R n) =
    @gauss_green_middle_face R j.+1.
  apply/seteqP; split.
  - move=> y [[x hBx hFx] hWy].
    apply ((@hFace y hWy).1).
    rewrite -hFx (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX
      Full Full F g 1%N hD x Logic.I); exact hBx.
  - move=> y hFy; split; last exact hFy.1.
    exists (g y); first exact ((@hFace y hFy.1).2 hFy).
    exact: (@norm_diffeomorphism_right_inverse R X X NX NX hNX hNX
      Full Full F g 1%N hD y Logic.I).
have hZeroImage : Bimage 0 by exists b.
split; first exact hOpenImage.
split; first exact hBoundImage.
split; first exact hSomeImage.
split; first exact hBoundaryImage.
split; first exact hConnectedImage.
split; first exact hManifoldImage.
by split.
Qed.
End SelfStraightenedGeometry.
