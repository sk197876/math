(** Allard (1972), 2.3 and 2.5(1), pp. 421 and 423.
    The tangent and perpendicular projections on a finite-class
    submanifold, as used in MK2 Remark 4.1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations GrassmannSubspaces ModuleQuotient SubspaceCarrier EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities FiniteCoordinates GrassmannHomogeneousSpace
  SubmanifoldTangentPlane EuclideanSubmanifoldUP TangentConeUP NormalConeUP
  PartialFunctionUP PartialFunctionExtensionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightTangentProjector.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation Q := (@euclidean_inner_product R m).
Local Notation hQ := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hP).
Local Notation Tan M x := (norm_tangent_cone N M x).
Local Notation Nor M x := (inner_normal_cone N P M x).
Local Notation GP := (@is_grassmann_projection R X P m).

(** The tangent-plane membership and perpendicular residual
    characterise the two projections of Remark 4.1. *)
Definition allard_is_finite_tangent_projector (M : set X) (x : X) (T : H) :=
  M x /\ exists W : G X m, Tan M x = (grassmann_val W : set X) /\ GP W T.

Lemma allard_finite_tangent_projector_unique M x (T U : H) :
  allard_is_finite_tangent_projector M x T -> allard_is_finite_tangent_projector M x U -> T=U.
Proof.
move=> [_ [W [hW hT]]] [_ [Z [hZ hU]]].
have hEq : W=Z by apply: grassmann_ext=> v; rewrite -hW -hZ.
rewrite -hEq in hU.
exact (@grassmann_projection_unique R X P hP m W T U hT hU).
Qed.

Lemma allard_finite_tangent_projector_exists (M : set X) k x :
  (1<=k)%N -> @is_euclidean_submanifold R n m k M -> M x ->
  exists T, allard_is_finite_tangent_projector M x T.
Proof.
move=> hk hM hx.
have [W hW] := @submanifold_tangent_plane R n m k M x hk hM hx.
pose T := @grassmann_projection R Y X Q P hQ hP m (@coordinate_basis R m) (@coordinate_basisP R m) W.
exists T; split=> //; exists W; split=> //.
exact (@grassmann_projectionP R Y X Q P hQ hP m (@coordinate_basis R m) (@coordinate_basisP R m) W).
Qed.

Definition allard_finite_tangent_projector_graph (M : set X) : partial_function X H :=
  @Build_partial_function X H (allard_is_finite_tangent_projector M)
    (fun x T U=>@allard_finite_tangent_projector_unique M x T U).

Definition allard_finite_tangent_projector (M : set X) : X->H :=
  @PartialFunctionExtension.value X H (allard_finite_tangent_projector_graph M) 0.

Definition allard_finite_normal_projector (M : set X) (x : X) : H :=
  hom_of_linear (linear_id X)-allard_finite_tangent_projector M x.

Lemma allard_finite_tangent_projector_specification (M : set X) k x :
  (1<=k)%N -> @is_euclidean_submanifold R n m k M -> M x ->
  allard_is_finite_tangent_projector M x (allard_finite_tangent_projector M x).
Proof.
move=> hk hM hx.
have [T hT] := @allard_finite_tangent_projector_exists M k x hk hM hx.
have he := @PartialFunctionExtension.laws X H (allard_finite_tangent_projector_graph M) 0 x T hT.
by rewrite /allard_finite_tangent_projector he.
Qed.

Lemma allard_finite_normal_projector_specification (M : set X) k x :
  (1<=k)%N -> @is_euclidean_submanifold R n m k M -> M x ->
  forall v, Nor M x (allard_finite_normal_projector M x v) /\
    Tan M x (v-allard_finite_normal_projector M x v).
Proof.
move=> hk hM hx v.
have [_ [W [hW [hMem hPerp]]]] := @allard_finite_tangent_projector_specification M k x hk hM hx.
have he : allard_finite_normal_projector M x v=v-allard_finite_tangent_projector M x v.
  by rewrite /allard_finite_normal_projector (linB (hom_eval_linear v)) hom_of_linearE.
rewrite he; split.
- move=> t ht.
  have hPt : grassmann_val W t by rewrite -hW.
  by rewrite (hPerp v t hPt).
- by rewrite opprB addrCA subrr addr0 hW; exact: hMem.
Qed.
End HeightTangentProjector.
