(** Menne (2012), 3.13, p. 16, and the Jacobian estimate in
    the proof of 5.7(7), p. 30. Apply Menne (2010), 3.13 in
    orthonormal coordinates on the two planes. The Jacobian of
    the restricted projection is between zero and one. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearJacobian EuclideanHomOperator EuclideanRectangularAdjoint
  InnerNorm AdjointUP OrthogonalMaps ProjectionNorm HomSpaceTopology.
From Menne2010 Require Import ProjectionJacobianDeficit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ProjectionJacobianEstimate.
Variables (R : realType) (m n : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation C := (@euclidean_inner_product R n).
Local Notation P := (@euclidean_inner_productP R m).
Local Notation Q := (@euclidean_inner_productP R n).
Local Notation adj F := (euclidean_rectangular_adjoint F).
Variables (s t : Hom V W).
Local Notation S := (hom_comp s (adj s)).
Local Notation T := (hom_comp t (adj t)).
Local Notation A := (hom_comp (adj t) s).
Local Notation tilt := (euclidean_operator_norm (S-T)).
Local Notation J := (euclidean_linear_jacobian m A).

Theorem menne_2012_3_13 :
  is_orthogonal_map B C (hom_as_linear s) ->
  is_orthogonal_map B C (hom_as_linear t) ->
  1-J^+2 <= m%:R * tilt^+2.
Proof. exact: menne_3_13_projection_jacobian_deficit. Qed.

Theorem menne_projection_jacobian_lower_bound epsilon :
  is_orthogonal_map B C (hom_as_linear s) ->
  is_orthogonal_map B C (hom_as_linear t) ->
  0 <= epsilon -> tilt <= epsilon ->
  1-m%:R*epsilon^+2 <= J.
Proof.
move=> isometry_s isometry_t nonnegative_e small_tilt.
have nonnegative_J := euclidean_linear_jacobian_nonnegative m A.
have bound_J : J <= 1.
  apply: le_trans (euclidean_linear_jacobian_bound m A) _.
  have contraction : euclidean_operator_norm A <= 1.
    apply: hom_operator_norm_least; first exact: ler01.
    move=> x; rewrite hom_compE mul1r.
    have adjoint_t : is_orthogonal_projection C B (hom_as_linear (adj t)).
      exists (hom_as_linear t); split=> //.
      exact: euclidean_rectangular_adjoint_pairing.
    have point_bound := @orthogonal_projection_norm_bound R W V C B Q P
      _ adjoint_t (s x).
    by rewrite (orthogonal_map_norm P Q isometry_s x) in point_bound.
  exact: exprn_ile1 _ (hom_operator_norm_nonnegative _ _ _ _) contraction.
have square_J : J^+2 <= J.
  have h := ler_wpM2r nonnegative_J bound_J.
  by move: h; rewrite mul1r -expr2.
have nonnegative_tilt : 0 <= tilt by exact: hom_operator_norm_nonnegative.
have square_tilt : tilt^+2 <= epsilon^+2.
  by rewrite (ler_sqr nonnegative_tilt nonnegative_e).
have deficit := menne_2012_3_13 isometry_s isometry_t.
have scaled := ler_wpM2l (ler0n R m) square_tilt.
lra.
Qed.

End ProjectionJacobianEstimate.
