(** Menne (2010), 3.13, p. 386. In orthonormal coordinates on
    the two planes, A represents the restriction of the projection.
    Its squared Jacobian is the determinant of A* A. The
    complement term I - A* A is the Gram map of the normal
    component of the restriction. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps EuclideanLinearJacobian EuclideanHomOperator
  EuclideanRectangularAdjoint FiniteCoordinates InnerNorm InnerProductUP
  AdjointUP AdjointCriteria AdjointDeterminant ExteriorDeterminant
  OrthogonalMaps ProjectionNorm TensorUP Bilinear
  HomSpaceTopology.
From Menne2010 Require Import DeterminantContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ProjectionJacobianDeficit.
Variables (R : realType) (m n : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R n).
Local Notation P := (@euclidean_inner_productP R m).
Local Notation Q := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation C := (@euclidean_inner_product R n).
Local Notation N := (inner_norm P).
Local Notation M := (inner_norm Q).
Local Notation Op := (@euclidean_operator_norm R m m).
Local Notation Op_W := (@euclidean_operator_norm R n n).
Local Notation adj F := (euclidean_rectangular_adjoint F).
Local Notation det_hom F := (euclidean_det (hom_as_linear F)).
Local Notation Id := (hom_of_linear (linear_id V)).
Variables (s t : Hom V W).
Local Notation S := (hom_comp s (adj s)).
Local Notation T := (hom_comp t (adj t)).
Local Notation A := (hom_comp (adj t) s).

Theorem menne_3_13_projection_jacobian_deficit :
  is_orthogonal_map B C (hom_as_linear s) ->
  is_orthogonal_map B C (hom_as_linear t) ->
  1 - euclidean_linear_jacobian m A ^+ 2 <= m%:R * Op_W (S-T)^+2.
Proof.
move=> isometry_s isometry_t.
have adj_s := euclidean_rectangular_adjoint_pairing s.
have adj_t := euclidean_rectangular_adjoint_pairing t.
have left_s := (orthogonal_iff_adjoint_left_inverse P adj_s).1 isometry_s.
have left_t := (orthogonal_iff_adjoint_left_inverse P adj_t).1 isometry_t.
have length_s := orthogonal_map_norm P Q isometry_s.
have length_t := orthogonal_map_norm P Q isometry_t.
have adjoint_bound (u : Hom V W) :
    is_orthogonal_map B C (hom_as_linear u) ->
    forall x, N (adj u x) <= M x.
  move=> isometry x.
  have hp : is_orthogonal_projection C B (hom_as_linear (adj u)).
    exists (hom_as_linear u); split=> //.
    exact: euclidean_rectangular_adjoint_pairing.
  exact: (@orthogonal_projection_norm_bound R W V C B Q P _ hp x).
pose Astar := hom_comp (adj s) t.
pose G := hom_comp Astar A.
have adjoint_A : is_adjoint B B (hom_as_linear A) (hom_as_linear Astar).
  move=> x y; change (B x (adj s (t y)) = B (adj t (s x)) y).
  rewrite (adj_s x (t y)) (inner_symmetric Q (s x)) -(adj_t y (s x)).
  exact: (inner_symmetric P y (adj t (s x))).
have det_G : det_hom G = euclidean_linear_jacobian m A ^+ 2.
  have e : det_hom G =
      euclidean_det (linear_comp (hom_as_linear Astar) (hom_as_linear A)).
    by apply: det_ext.
  rewrite e euclidean_det_comp /euclidean_det.
  rewrite (adjoint_determinant (euclidean_two_nonzero R) P
    (@coordinate_basisP R m) adjoint_A).
  rewrite euclidean_linear_jacobian_determinant /euclidean_det expr2.
  by rewrite -expr2 -normrX ger0_norm // sqr_ge0.
have bound_G : Op G <= 1.
  apply: hom_operator_norm_least; first exact: ler01.
  move=> x; rewrite mul1r.
  change (N (adj s (t (adj t (s x)))) <= N x).
  apply: le_trans (@adjoint_bound s isometry_s _) _.
  rewrite length_t.
  by have h := @adjoint_bound t isometry_t (s x); rewrite length_s in h.
have bound_Id : Op Id <= 1.
  apply: hom_operator_norm_least; first exact: ler01.
  by move=> x; rewrite hom_of_linearE mul1r.
have sub_hom (p q : Hom W W) x : (p-q) x = p x - q x.
  exact: linB (hom_eval_linear x) p q.
have Sfix x : S (s x) = s x by rewrite hom_compE left_s.
have Tidem x : T (T x) = T x by rewrite !hom_compE left_t.
have squared_gap x : (S-T) ((S-T) (s x)) = s x - S (T (s x)).
  by rewrite !sub_hom Sfix !(linB (hom_linear _)) Sfix Tidem subrr subr0.
have Gram_complement x : (Id-G) x = adj s ((S-T) ((S-T) (s x))).
  rewrite (linB (hom_eval_linear x)) hom_of_linearE /G /Astar !hom_compE /=.
  change (x - adj s (T (s x)) = adj s ((S-T) ((S-T) (s x)))).
  by rewrite squared_gap (linB (hom_linear _)) left_s [S _]hom_compE left_s.
have bound_difference : Op (Id-G) <= Op_W (S-T)^+2.
  apply: hom_operator_norm_least; first exact: sqr_ge0.
  move=> x; rewrite Gram_complement expr2 -mulrA.
  apply: le_trans (@adjoint_bound s isometry_s _) _.
  have hop y : M ((S-T) y) <= Op_W (S-T) * M y.
    exact: hom_operator_norm_bound.
  apply: le_trans (hop _) _; apply: ler_wpM2l.
  - exact: hom_operator_norm_nonnegative.
  - by rewrite -(length_s x); exact: hop.
have estimate := menne_determinant_contraction_difference
  (sqr_ge0 (Op_W (S-T))) bound_Id bound_G bound_difference.
rewrite det_G in estimate.
have det_Id : det_hom Id = 1.
  have e : det_hom Id = euclidean_det (linear_id V).
    by apply: det_ext.
  by rewrite e euclidean_det_id.
rewrite det_Id in estimate.
exact: le_trans (ler_norm _) estimate.
Qed.

End ProjectionJacobianDeficit.
