(** MK2, Remark 4.9. The distance to the tangent plane is the
    norm of the actual normal projection. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities InnerMetric InnerNearestUP
  FiniteCoordinates TangentConeUP EuclideanSubmanifoldUP SubspaceCarrier GrassmannSubspaces.
From Allard Require Import AllardFiniteTangentProjector AllardOrthogonalProjectors
  AllardProjectionGapDecomposition AllardFiniteMeanCurvature.
From Federer1959 Require Import ReachDefinition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightTangentDistance.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation X := (R_n R n).
Local Notation Tan M a := (norm_tangent_cone N M a).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation nu := (@allard_finite_normal_projector R n m).
Local Notation D := (@federer1959_distance R n).

Lemma mk2_height_normal_projectorE (M : set X) (a z : X) :
  nu M a z=z-tau M a z.
Proof. by rewrite /allard_finite_normal_projector (linB (hom_eval_linear z)) hom_of_linearE. Qed.

Lemma mk2_height_tangent_distance (M : set X) (a z : X) :
  @is_euclidean_submanifold R n m 2%N M -> M a ->
  D (Tan M a) z=(N (nu M a z))%:E.
Proof.
move=> hM ha.
have [_ [W [hW [hMem hPerp]]]] :=
  @allard_finite_tangent_projector_specification R n m M 2%N a isT hM ha.
pose p := tau M a z.
pose q := z-p.
have hp : Tan M a p by rewrite hW; exact: hMem.
rewrite mk2_height_normal_projectorE -/p -/q.
apply/(federer1959_distance_nearest z hp).
constructor=> // w hw.
have hPp : P q p=0 := hPerp z p (hMem z).
have hQw : P q w=0.
  apply: hPerp; by move: hw; rewrite hW.
pose v := p-w.
have he : z-w=q+v by rewrite /q /v addrA subrK.
have hV : P q v=0 by rewrite /v (bilBr (inner_bilinear hP)) hPp hQw subrr.
have hSq : N (q+v)^+2=N q^+2+N v^+2.
  by rewrite !inner_norm_sqr (inner_sum_square hP) hV !addr0.
rewrite he.
change (N q<=N (q+v)).
rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative // hSq.
have hV0 := sqr_ge0 (N v); lra.
Qed.

Lemma mk2_height_normal_projector_nonexpansion (M : set X) (a z : X) :
  @is_euclidean_submanifold R n m 2%N M -> M a -> N (nu M a z)<=N z.
Proof.
move=> hM ha.
have hT := @allard_finite_tangent_projector_rank R n m M 2%N a isT hM ha.
exact: (@allard_projector_nonexpansion R n (tau M a)
  (orthogonal_projector_idempotent hT) (orthogonal_projector_symmetric hT) z).2.
Qed.
End HeightTangentDistance.
