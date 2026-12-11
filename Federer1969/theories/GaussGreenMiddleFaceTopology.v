(** Federer (1969), 4.1.31, p.391:
    the middle face used to
    compare the two original boundary
    coefficients is connected and contains
    the original coordinate origin. Convexity
    of W and the first-coordinate
    equation prove connectedness directly. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerConvex NormConvexConnected GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [gauss_green_middle_face_connected]:
    connectedness of the original face
    in the orientation comparison of
    4.1.31, p.391. The
    zero-dimensional singleton face is retained. *)
Theorem gauss_green_middle_face_connected (R:realType) j:
  @connected (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R j.+1)))
    (@gauss_green_middle_face R j).
Proof.
have hConvex:is_inner_convex (@gauss_green_middle_face R j).
  move=>x y [hx hxFirst] [hy hyFirst] t ht htOne;split.
  - exact:(@gauss_green_unit_cube_convex R j.+1 x y hx hy t ht htOne).
  - change (((1-t)*:x+t*:y) ord0=0).
    rewrite !ffunE.
    change ((1-t)*(x ord0)+t*(y ord0)=0).
    by rewrite hxFirst hyFirst !mulr0 add0r.
exact:(@norm_inner_convex_connected R (R_n R j.+1)
  (inner_norm (@euclidean_inner_productP R j.+1))
  (inner_norm_real_norm (@euclidean_inner_productP R j.+1))
  (@gauss_green_middle_face R j) hConvex).
Qed.

(** Source for [gauss_green_middle_face_contains_origin]:
    the selected original boundary point
    is the origin of the
    exact middle face, 4.1.31,
    p.391. This supplies nonemptiness
    without choosing a new point. *)
Theorem gauss_green_middle_face_contains_origin (R:realType) j:
  @gauss_green_middle_face R j 0.
Proof. exact:(@gauss_green_cube_origin R j).2. Qed.
