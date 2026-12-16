(** MK2, Corollary 5.5. The change of tangent planes is bounded
    by the difference of the two graph differentials. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities FiniteCoordinates EuclideanHomOperator HomSpaceTopology
  ModuleQuotient SubspaceCarrier GrassmannSubspaces GrassmannHomogeneousSpace.
From Allard Require Import AllardOrthogonalProjectors AllardProjectionGapDecomposition
  AllardProjectionDifferenceNorm AllardGrassmannSubspaces.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GraphTiltProjection.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom X X).
Local Notation J := (Hom Y X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation bB := (@coordinate_basisP R m).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation proj := (is_orthogonal_projector hP bP m).

Lemma mk2_injective_range_projector (D : J) : injective D ->
  exists S : H, proj S /\ forall z, S z = z <-> range D z.
Proof.
move=> hD.
have hPlane := @linear_image_grassmann_pred R Y X m _ bB (hom_as_linear D) hD.
pose T := GrassmannSubspace hPlane.
pose S := grassmann_projection hB hP bB T.
have hS : proj S := @grassmann_projection_orthogonal_projector R X P hP n _ bP m T.
exists S; split; first exact hS.
move=> z; split.
- move=> hz.
  have he : grassmann_val T (S z) := (grassmann_projectionP hB hP bB T).1 z.
  rewrite hz in he.
  have [v hv] := (linear_image_subspaceE (hom_as_linear D) z).1 he.
  by exists v.
- move=> [v _ hv].
  have he : grassmann_val T z := (linear_image_subspaceE (hom_as_linear D) z).2 (ex_intro _ v hv).
  exact: grassmann_projection_fixed he.
Qed.

Lemma mk2_5_5_graph_projection_gap (p : Hom X Y) (D E : J) (S T : H) :
  cancel D p -> (forall z, NY (p z)<=N z) -> proj S -> proj T ->
  (forall z, S z = z <-> range D z) -> (forall z, T z = z <-> range E z) ->
  ON (S-T)<=OJ (D-E).
Proof.
move=> hp hpN hS hT hD hE.
have [hGap' _ _ _ _] := allard_8_9_3 hT hS.
have hSym : ON (S-T) = ON (T-S) := hom_operator_norm_distC hP hP bP S T.
rewrite hSym hGap'.
apply: (@hom_operator_norm_least R X X P P hP hP n _ bP _ _
  (hom_operator_norm_nonnegative hB hP bB (D-E)))=> z.
rewrite hom_compE.
have [u _ hU] := (hD (S z)).1 (orthogonal_projector_idempotent hS z).
have hu : NY u<=N z.
  rewrite -[u](hp u) hU.
  exact: le_trans (hpN _) (@allard_projector_nonexpansion R n S
    (orthogonal_projector_idempotent hS) (orthogonal_projector_symmetric hS) z).1.
have hTu : T (E u)=E u by apply/hE; exists u.
have hDel : (Id-T) ((D-E) u) = (Id-T) (S z).
  have hZero : (Id-T) (E u) = 0 by rewrite (linB (hom_eval_linear _)) hom_of_linearE hTu subrr.
  change ((Id-T) ((D-E) u) = (Id-T) (S z)).
  rewrite (linB (hom_eval_linear u) D E).
  change ((Id-T) (D u-E u) = (Id-T) (S z)).
  by rewrite (linB (hom_linear (Id-T))) hU hZero subr0.
rewrite -hDel.
have contraction := (@allard_projector_nonexpansion R n T
  (orthogonal_projector_idempotent hT) (orthogonal_projector_symmetric hT) ((D-E) u)).2.
have hb : N ((D-E) u)<=OJ (D-E)*NY u :=
  @hom_operator_norm_bound R Y X _ _ hB hP m _ bB (D-E) u.
have hN0 : 0<=OJ (D-E) := hom_operator_norm_nonnegative hB hP bB (D-E).
exact: le_trans contraction (le_trans hb (ler_wpM2l hN0 hu)).
Qed.
End GraphTiltProjection.
