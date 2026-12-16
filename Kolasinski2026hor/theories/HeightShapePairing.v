(** MK2, Lemma 4.7. The actual shape operator from the
    displacement formula has the stated second-form pairings. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm EuclideanSubmanifoldUP TangentConeUP
  NormalConeUP PartialFunctionUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector.
From MK2 Require Import HeightShapeOperator HeightCurvatureSecondForm.
From MK2 Require Import HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightShapePairing.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation dtau := (@mk2_height_tangent_projector_differential R n m).
Local Notation Nor M a := (inner_normal_cone N P M a).

Lemma mk2_height_shape_pairing (M : set X) (a v : X) (B : X -> X -> X)
    (d : partial_function X H) (D : Hom X H) (g : H) :
  @is_euclidean_submanifold R n m 2 M -> M a -> Nor M a v ->
  @is_local_second_fundamental_form R n M a B ->
  partial_function_graph (dtau M) a d ->
  (forall u, partial_function_graph d (tau M a u) (D u) /\ g u=D u v) ->
  (forall u w, P (g u) w = P (B (tau M a u) (tau M a w)) v) /\
  (forall u w, P (g u) w = P u (g w)) /\
  (forall u, g (tau M a u)=g u).
Proof.
move=> hM ha hv hB hd hD.
have [e [E [q [he [hE [hq [hT [hPair hBound]]]]]]]] :=
  @mk2_height_normal_shape_operator R n m M a v B hM ha hv hB.
have hEq : d=e := partial_function_single_valued hd he.
have hQ u : g u=q u.
  have heq : E u=D u := partial_function_single_valued (hE u) (ltac:(by rewrite -hEq; exact: (hD u).1)).
  by rewrite hq heq (hD u).2.
have hG u w : P (g u) w = P (B (tau M a u) (tau M a w)) v by rewrite hQ hPair.
have [_ [W [hW [hMem _]]]] :=
  @allard_finite_tangent_projector_specification R n m M 2%N a isT hM ha.
have hTan u : norm_tangent_cone N M a (tau M a u) by rewrite hW.
split=> //; split.
- have [hBS _ _ _] := hB.
  move=> u w; rewrite (inner_symmetric hP u (g w)) !hG.
  by rewrite (hBS _ _ (hTan u) (hTan w)).
- move=> u.
  have hf := height_projector_fixed hM ha (hTan u).
  have h := (hD (tau M a u)).1.
  rewrite hf in h.
  by rewrite !(fun z=> (hD z).2) (partial_function_single_valued h (hD u).1).
Qed.
End HeightShapePairing.
