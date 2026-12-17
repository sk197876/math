(** Federer (1969), 4.3.20, pp. 460–461: subtraction,
    the diagonal, and its translates in the ordered product. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import Hom EuclideanInnerProduct GrassmannAbbreviations
  EuclideanBlockCoordinates EuclideanBlockLinear EuclideanBlockLinearMaps EuclideanCartesianSwapLinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionMaps.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation XX := (R_n R (n+n)).
Local Notation J := (@euclidean_block_join R n n).
Local Notation P := (@euclidean_first_block_map R n n).
Local Notation Q := (@euclidean_last_block_map R n n).

(** Source for [current_intersection_difference]: the subtraction
    map f(x,y)=x-y of Federer 4.3.20, p. 460. *)
Definition current_intersection_difference : Hom XX X := P-Q.

(** Source for [current_intersection_diagonal]: the diagonal
    g(x)=(x,x) in Federer 4.3.20, p. 460. *)
Definition current_intersection_diagonal : Hom X XX :=
  @euclidean_first_injection_map R n n + @euclidean_last_injection_map R n n.

(** Source for [current_intersection_shifted_diagonal]: the
    translated diagonal g_z(x)=(x,x-z) of Federer 4.3.20, p. 461. *)
Definition current_intersection_shifted_diagonal (z x : X) : XX := J (x,x-z).

(** Source for [current_intersection_differenceE]: subtraction
    in the explicit ordered coordinates of Federer 4.3.20, p. 460. *)
Lemma current_intersection_differenceE x y :
  current_intersection_difference (J (x,y)) = x-y.
Proof.
change ((euclidean_block_split (J (x,y))).1 - (euclidean_block_split (J (x,y))).2 = x-y).
by rewrite euclidean_block_joinK.
Qed.

(** Source for [current_intersection_diagonalE]: diagonal
    in the explicit ordered coordinates of Federer 4.3.20, p. 460. *)
Lemma current_intersection_diagonalE x : current_intersection_diagonal x = J (x,x).
Proof.
change (J (x,(0:X)) + J ((0:X),x) = J (x,x)).
have h := @euclidean_block_join_linear R n n 1 (x,(0:X)) ((0:X),x).
rewrite !scale1r in h.
change (J (x+0,0+x) = J (x,(0:X)) + J ((0:X),x)) in h.
by rewrite addr0 add0r in h; symmetry.
Qed.

(** Source for [current_intersection_diagonal_section]: the
    first projection is the inverse along the diagonal in
    Federer 4.3.20, p. 460, as used in 4.1.15, p. 372. *)
Lemma current_intersection_diagonal_section :
  cancel current_intersection_diagonal P.
Proof.
move=> x; rewrite current_intersection_diagonalE.
change ((euclidean_block_split (J (x,x))).1=x).
by rewrite euclidean_block_joinK.
Qed.

(** Source for [current_intersection_fibre]: \(f^{-1}\{z\}=g_z(\mathbf R^n)\)
    in Federer 4.3.20, pp. 460–461. In particular at zero this is
    the diagonal that carries the slice. *)
Lemma current_intersection_fibre z :
  [set w | current_intersection_difference w=z] =
  [set current_intersection_shifted_diagonal z x | x in setT].
Proof.
apply/seteqP; split.
- move=> w hw.
  have he := @euclidean_block_splitK R n n w.
  pose x := (euclidean_block_split w).1.
  pose y := (euclidean_block_split w).2.
  change (J (x,y) = w) in he.
  change (current_intersection_difference w = z) in hw.
  rewrite -he current_intersection_differenceE in hw.
  exists x; first exact: Logic.I.
  change (J (x,x-z) = w).
  by rewrite -hw subKr.
- move=> w [x _ <-].
  change (current_intersection_difference (J (x,x-z)) = z).
  by rewrite current_intersection_differenceE subKr.
Qed.

(** Source for [current_intersection_kernel_diagonal]: the
    support carrier in the definition of the current
    intersection, Federer 4.3.20, p. 460. *)
Lemma current_intersection_kernel_diagonal :
  [set w | current_intersection_difference w=0] =
  [set current_intersection_diagonal x | x in setT].
Proof.
rewrite current_intersection_fibre.
have -> : current_intersection_shifted_diagonal 0 = current_intersection_diagonal.
  apply: funext=> x.
  by rewrite /current_intersection_shifted_diagonal current_intersection_diagonalE subr0.
by [].
Qed.

(** Source for [current_intersection_subtraction_swap]: the
    coordinate interchange in Federer 4.3.20, p. 460, negates f. *)
Lemma current_intersection_subtraction_swap w :
  current_intersection_difference (@euclidean_cartesian_swap_map R n n w) =
    -current_intersection_difference w.
Proof.
change (P (@euclidean_cartesian_swap_map R n n w) -
        Q (@euclidean_cartesian_swap_map R n n w) = -(P w - Q w)).
by rewrite euclidean_cartesian_swap_first euclidean_cartesian_swap_last opprB.
Qed.
End CurrentIntersectionMaps.
