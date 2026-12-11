(** Allard (1972), 8.9(3). All four cross projection
    compositions have the operator norm of the
    difference of the original projectors. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerProductUP EuclideanHomOperator FiniteCoordinates HomSpaceTopology
  AdjointUP OperatorNorm OperatorNormAdjoint.
From Allard Require Import AllardOrthogonalProjectors.
From Allard Require Import AllardProjectionGapDecomposition AllardProjectionCrossNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section AllardProjectionDifferenceNorm.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation pf f := (Id-f).
Local Notation proj := (is_orthogonal_projector hP (@coordinate_basisP R n) k).

Lemma allard_projection_cross_adjoint_norm (s t : H) :
  proj s -> proj t ->
  ON (hom_comp (pf s) t) = ON (hom_comp t (pf s)).
Proof.
move=> hS hT.
have hSS := orthogonal_projector_symmetric hS.
have hTS := orthogonal_projector_symmetric hT.
have hPS u v : P (pf s u) v = P u (pf s v).
  rewrite !(linB (hom_eval_linear _)) !hom_of_linearE /=.
  by rewrite (bilBl (inner_bilinear hP)) (bilBr (inner_bilinear hP)) hSS.
pose L := hom_comp (pf s) t.
pose M := hom_comp t (pf s).
have hA : is_adjoint P P (hom_as_linear L) (hom_as_linear M).
  move=> u v; change (P u (t (pf s v)) = P (pf s (t u)) v).
  by rewrite hPS hTS.
exact (@operator_norm_adjoint_equal R X X P P hP hP (hom_as_linear L) (hom_as_linear M)
  (ON L) (ON M) hA
  (@linear_operator_normP R X X P P hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) (hom_as_linear L))
  (@linear_operator_normP R X X P P hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) (hom_as_linear M))).
Qed.

Theorem allard_8_9_3 (s t : H) :
  proj s -> proj t ->
  [/\ ON (s-t) = ON (hom_comp (pf s) t),
    ON (s-t) = ON (hom_comp s (pf t)),
    ON (s-t) = ON (hom_comp (pf t) s),
    ON (s-t) = ON (hom_comp t (pf s)) &
    ON (s-t) = ON (pf s-pf t)].
Proof.
move=> hS hT.
have hD := @allard_projection_gap_maximum R n s t
  (orthogonal_projector_idempotent hS) (orthogonal_projector_symmetric hS)
  (orthogonal_projector_idempotent hT) (orthogonal_projector_symmetric hT).
have hEq : ON (hom_comp (pf t) s) = ON (hom_comp (pf s) t).
  apply/eqP; rewrite eq_le; apply/andP; split.
  - exact: allard_projection_cross_norm_le hS hT.
  - exact: allard_projection_cross_norm_le hT hS.
rewrite -(allard_projection_cross_adjoint_norm hS hT) hEq maxxx in hD.
constructor=> //.
- by rewrite hD -hEq (allard_projection_cross_adjoint_norm hT hS).
- by rewrite hD -hEq.
- by rewrite hD (allard_projection_cross_adjoint_norm hS hT).
- have he : pf s-pf t = -(s-t).
    by rewrite !opprB (addrC t (-Id)) addrACA subrr add0r addrC.
  rewrite he; exact: esym (hom_operator_norm_opp hP hP (@coordinate_basisP R n) (s-t)).
Qed.
End AllardProjectionDifferenceNorm.
