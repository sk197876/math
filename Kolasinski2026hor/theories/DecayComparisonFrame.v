(** Kolasiński, standing coordinates in 9.2. The canonical
    adjoints of the two projections give the horizontal and
    normal isometries used for the comparison graphs. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom Bilinear InnerProductUP InnerProductLaws
  EuclideanRectangularAdjoint OrthogonalMaps AdjointUP AdjointCriteria AdjointLaws.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonFrame.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation B d := (@euclidean_inner_product R d).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).

Theorem mk2_9_2_comparison_frame :
  mk2_8_2_projections T p q ->
  is_orthogonal_map (B k) (B n) (hom_as_linear j) /\
  is_orthogonal_map (B l) (B n) (hom_as_linear i) /\
  (forall x y, B n (j x) (i y) = 0) /\
  (forall z, z = j (p z)+i (q z)) /\
  cancel j p /\ cancel i q /\ (forall y, p (i y) = 0) /\ (forall x, q (j x) = 0) /\
  (set_val T : Hom (E n) (E n)) = hom_comp j p.
Proof.
move=> frame.
have [j' [i' [[j_ortho j_adj] [i_ortho i_adj] T_range pi0]]] := mk2_8_2_projections_menne frame.
have j_eq : j' = j.
  apply: hom_ext=> x; apply: (@inner_vectors_ext R (E n) _ (IP n))=> z.
  change (B n z (hom_as_linear j' x) = B n z (j x)).
  by rewrite (inner_symmetric (IP n) z (hom_as_linear j' x)) -j_adj hom_as_linearE
    euclidean_rectangular_adjoint_pairing (inner_symmetric (IP k) x (p z)).
have i_eq : i' = i.
  apply: hom_ext=> y; apply: (@inner_vectors_ext R (E n) _ (IP n))=> z.
  change (B n z (hom_as_linear i' y) = B n z (i y)).
  by rewrite (inner_symmetric (IP n) z (hom_as_linear i' y)) -i_adj hom_as_linearE
    euclidean_rectangular_adjoint_pairing (inner_symmetric (IP l) y (q z)).
have j_p : cancel j p.
  by rewrite -j_eq; exact: (orthogonal_iff_adjoint_left_inverse (IP k) j_adj).1 j_ortho.
have i_q : cancel i q.
  by rewrite -i_eq; exact: (orthogonal_iff_adjoint_left_inverse (IP l) i_adj).1 i_ortho.
have orth x y : B n (j x) (i y) = 0.
  rewrite -j_eq -i_eq.
  change (B n (hom_as_linear j' x) (i' y) = 0).
  by rewrite -j_adj hom_as_linearE pi0 (bil0r (inner_bilinear (IP k))).
have q_j x : q (j x) = 0.
  apply: (@inner_vectors_ext R (E l) _ (IP l))=> y.
  change (B l y (hom_as_linear q (j x)) = B l y 0).
  by rewrite i_adj hom_as_linearE i_eq (bil0r (inner_bilinear (IP l))) (inner_symmetric (IP n) (i y)) orth.
have decomposition z : z = j (p z)+i (q z).
  rewrite -j_eq -i_eq.
  exact: (@menne_projection_pair_decomposition R k l p q j' i' j_ortho j_adj i_ortho i_adj pi0 z).
have plane : (set_val T : Hom (E n) (E n)) = hom_comp j p.
  apply: hom_ext=> z; rewrite hom_compE -j_eq.
  exact: (@menne_projection_pair_T R k l T p q j' i' j_ortho j_adj i_ortho i_adj T_range pi0 z).1.
have j_ortho' : is_orthogonal_map (B k) (B n) (hom_as_linear j) by rewrite -j_eq.
have i_ortho' : is_orthogonal_map (B l) (B n) (hom_as_linear i) by rewrite -i_eq.
have p_i y : p (i y) = 0 by rewrite -i_eq.
by split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split.
Qed.

End ComparisonFrame.
