(** Federer (1969), 4.1.31, p. 391:
    the linear coordinate change puts
    the affine tangent hyperplane into
    x_1=0. These independent laws use
    the actual tangent cone, bounded
    inverse linear maps and the
    literal first coordinate. Existence is
    proved from the earlier adapted
    basis and coordinate interchange. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct TangentConeUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [is_gauss_green_first_normal_chart]:
    the first-coordinate normal form used
    after 3.1.23 in the Gauss–Green
    proof of 4.1.31, p. 391.
    The two arithmetic ambient presentations
    have equal dimension; no orientation
    sign is silently identified. *)
Record is_gauss_green_first_normal_chart
    (R : realType) j (B : set (R_n R (j+1)%N)) b
    (beta : Hom (R_n R (j+1)%N) (R_n R j.+1))
    (gamma : Hom (R_n R j.+1) (R_n R (j+1)%N)) : Prop := {
  (** Source for [gauss_green_chart_forward_bounded]: the
      finite linear coordinate bound, 4.1.31,
      p. 391, by 1.7.9, p. 35. *)
  gauss_green_chart_forward_bounded : norm_bounded_linear
    (inner_norm (@euclidean_inner_productP R (j+1)%N))
    (inner_norm (@euclidean_inner_productP R j.+1)) beta;
  (** Source for [gauss_green_chart_inverse_bounded]: the
      inverse coordinate bound, 4.1.31,
      p. 391, by 1.7.9, p. 35. *)
  gauss_green_chart_inverse_bounded : norm_bounded_linear
    (inner_norm (@euclidean_inner_productP R j.+1))
    (inner_norm (@euclidean_inner_productP R (j+1)%N)) gamma;
  (** Source for [gauss_green_chart_left_inverse]: the
      actual linear inverse identity in
      the coordinate change, 4.1.31,
      p. 391. *)
  gauss_green_chart_left_inverse : cancel beta gamma;
  (** Source for [gauss_green_chart_right_inverse]: the
      reverse original coordinate identity,
      4.1.31, p. 391. *)
  gauss_green_chart_right_inverse : cancel gamma beta;
  (** Source for [gauss_green_chart_tangent_kernel]: the
      actual tangent cone becomes the
      literal first-coordinate kernel,
      4.1.31, p. 391. *)
  gauss_green_chart_tangent_kernel : forall v,
    norm_tangent_cone (inner_norm (@euclidean_inner_productP R (j+1)%N)) B b v <->
      beta v ord0=0
}.
