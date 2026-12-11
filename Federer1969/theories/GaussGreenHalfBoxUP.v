(** Federer (1969), 4.1.31, p. 391:
    the original cube W and
    its two coordinate half-boxes W+
    and W-. Their carrier definitions
    retain the printed first coordinate
    and every strict face inequality.
    The affine coordinate reduction is
    proved separately from these sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [gauss_green_unit_cube]: the literal
    W={x:|x_i|<1 for every i}
    in the Gauss–Green proof of
    4.1.31, p. 391. *)
Definition gauss_green_unit_cube (R : realType) n : set (R_n R n) :=
  [set x | forall i,`|x i|<1].

(** Source for [gauss_green_positive_half_box]: the original
    W+={x in W:x_1>0},
    4.1.31, p. 391. *)
Definition gauss_green_positive_half_box (R : realType) j :
    set (R_n R j.+1) :=
  @gauss_green_unit_cube R j.+1 `&` [set x | 0<x ord0].

(** Source for [gauss_green_negative_half_box]: the original
    W-={x in W:x_1<0},
    4.1.31, p. 391. *)
Definition gauss_green_negative_half_box (R : realType) j :
    set (R_n R j.+1) :=
  @gauss_green_unit_cube R j.+1 `&` [set x | x ord0<0].

(** Source for [gauss_green_middle_face]: the straightened
    B intersect W={x in W:x_1=0},
    4.1.31, p. 391. *)
Definition gauss_green_middle_face (R : realType) j :
    set (R_n R j.+1) :=
  @gauss_green_unit_cube R j.+1 `&` [set x | x ord0=0].
