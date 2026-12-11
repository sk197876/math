(** Federer (1969), 4.1.31, p. 390:
    the original horizontal axis and unit
    segment in the actual Euclidean plane.
    Coordinate numbers here are the original
    first and second coordinates, represented by
    the existing finite-coordinate basis. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [planar_nonflat_first_vector]: the
    original first coordinate vector in p.390.
    See Federer 4.1.31, p. 390. *)
Definition planar_nonflat_first_vector (R : realType) : R_n R 2%N :=
  @coordinate_basis R 2%N ord0.

(** Source for [planar_nonflat_second_vector]: the
    original second coordinate vector in p.390.
    See Federer 4.1.31, p. 390. *)
Definition planar_nonflat_second_vector (R : realType) : R_n R 2%N :=
  @coordinate_basis R 2%N ord_max.

(** Source for [planar_nonflat_axis_point]: the
    literal point (t,0) in the printed integral.
    See Federer 4.1.31, p. 390. *)
Definition planar_nonflat_axis_point (R : realType) (t : R) : R_n R 2%N :=
  t*:planar_nonflat_first_vector R.

(** Source for [planar_nonflat_domain_open]: the
    original U is the whole plane.
    See Federer 4.1.31, p. 390. *)
Definition planar_nonflat_domain_open (R : realType) (x : R_n R 2%N) (_ : True) :=
  @norm_full_domain_interior R (R_n R 2%N)
    (inner_norm (@euclidean_inner_productP R 2%N)) x.

(** Source for [planar_nonflat_axis]: the
    original B={x:x2=0} in p.390.
    See Federer 4.1.31, p. 390. *)
Definition planar_nonflat_axis (R : realType) : set (R_n R 2%N) :=
  [set x | x ord_max=0].

(** Source for [planar_nonflat_unit_segment]: the
    literal support set printed in p.390.
    See Federer 4.1.31, p. 390. *)
Definition planar_nonflat_unit_segment (R : realType) : set (R_n R 2%N) :=
  [set x | (0<=x ord0<=1) /\ x ord_max=0].
