(** MK2, Remark 4.2. The tangent projector is self-adjoint,
    its relative derivative is self-adjoint at each direction,
    and the tangent-tangent evaluation gives a normal vector. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator
  GrassmannSubspaces ModuleQuotient SubspaceCarrier GrassmannHomogeneousSpace
  EuclideanSubmanifoldUP TangentConeUP NormalConeUP PartialFunctionUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector.
From KolasinskiMenne2017 Require Import SecondFundamentalFormProjector.
From MK2 Require Import HeightCurvatureSecondForm.
From MK2 Require Import HeightCurvatureBound NormalFrameShapeDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightProjectorPairings.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation Nor M z := (inner_normal_cone N P M z).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation dtau := (@mk2_height_tangent_projector_differential R n m).

Lemma mk2_4_2_tangent_projector_self_adjoint (M : set X) x :
  @is_euclidean_submanifold R n m 2 M -> M x ->
  forall u v, P (tau M x u) v = P u (tau M x v).
Proof.
move=> hM hx u v.
have [_ [W [_ [hT hPerp]]]] :=
  @allard_finite_tangent_projector_specification R n m M 2%N x (ltac:(by [])) hM hx.
pose p := tau M x.
have /eqP h1 := @hPerp u (p v) (hT v).
have /eqP h2 := @hPerp v (p u) (hT u).
move: h1 h2; rewrite !(bilBl (inner_bilinear hP)) !subr_eq0=> /eqP h1 /eqP h2.
by rewrite (inner_symmetric hP (p u) v) h2 (inner_symmetric hP (p v) (p u)) h1.
Qed.

Lemma mk2_4_2_projector_differential_pairings (M : set X) x :
  @is_euclidean_submanifold R n m 2 M -> M x ->
  exists (d : partial_function X H) (D : Hom X H),
    partial_function_graph (dtau M) x d /\
    (forall u, Tan M x u -> partial_function_graph d u (D u)) /\
    (forall u v w, P (D u v) w = P v (D u w)) /\
    (forall u w, Tan M x u -> Tan M x w -> Nor M x (D u w) /\ D u w = D w u) /\
    (forall u w v, Tan M x u -> Tan M x w -> P (D u v) w = P v (D w u)).
Proof.
move=> hM hx.
have [B hB] := @allard_2_5_1_local_second_fundamental_form R n m M x hM hx.
have [d [D [hD [hd [hVal [hEq [hPair _]]]]]]] :=
  @kolasinski_menne_2017_3_1 R n m M x B hM hx hB.
have hSym u v w : P (D u v) w = P v (D u w).
  rewrite (hPair u v w) (inner_symmetric hP v) (hPair u w v).
  exact: addrC.
have [hBSym _ hNormal _] := hB.
have hTan u w (hu : Tan M x u) (hw : Tan M x w) : Nor M x (D u w) /\ D u w = D w u.
  rewrite -(hEq w u hw hu) -(hEq u w hu hw).
  split; last exact: hBSym hw hu.
  apply/(@mk2_submanifold_normal_pairing R n m M x _ hM hx).
  by move=> v hv; exact: hNormal hw hu hv.
exists d,D; split=> //; split.
- move=> u hu; have h := hVal u.
  by rewrite (height_projector_fixed hM hx hu) in h.
- split=> //; split=> // u w v hu hw.
  by rewrite hSym (hTan u w hu hw).2.
Qed.
End HeightProjectorPairings.
