(** Federer (1969), 4.1.31, p. 391:
    the global class-one coordinate change
    obtained from 3.1.23 sends the
    chosen boundary point to zero
    and the boundary inside W
    to its literal first-coordinate face.
    These laws are specified before
    any maps are selected. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import RealNormUP NormDiffeomorphismUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct GaussGreenHalfBoxUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [is_gauss_green_boundary_straightening]: the
    actual coordinate normal form in
    the Gauss–Green proof, 4.1.31,
    p. 391. Both original global
    inverse maps, the centre and
    every point of the printed
    cube are retained. *)
Record is_gauss_green_boundary_straightening
    (R : realType) j (B : set (R_n R (j+1)%N)) b
    (F : R_n R (j+1)%N->R_n R j.+1)
    (g : R_n R j.+1->R_n R (j+1)%N) : Prop := {
  (** Source for [gauss_green_straightening_diffeomorphism]:
      the original global class-one diffeomorphism
      used after 3.1.23, 4.1.31,
      p. 391. *)
  gauss_green_straightening_diffeomorphism : is_norm_diffeomorphism
    (inner_norm_real_norm (@euclidean_inner_productP R (j+1)%N))
    (inner_norm_real_norm (@euclidean_inner_productP R j.+1))
    (fun _=>True) (fun _=>True) F g 1%N;
  (** Source for [gauss_green_straightening_centre]: the
      chosen original boundary point is
      the centre of W,
      4.1.31, p. 391. *)
  gauss_green_straightening_centre : F b=0;
  (** Source for [gauss_green_straightening_face]: every
      original point in W satisfies
      the exact boundary/first-coordinate equivalence,
      4.1.31, p. 391. *)
  gauss_green_straightening_face : forall y,@gauss_green_unit_cube R j.+1 y ->
    (B (g y)<->@gauss_green_middle_face R j y)
}.
