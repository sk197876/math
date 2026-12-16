(** MK2, Corollary 3.17. The norm of the second fundamental
    form of the graph is bounded by the norm of the second
    differential of the graphing function. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities EuclideanHomOperator
  NormDifferentialUP EuclideanBlockNorms EuclideanBlockLinear EuclideanBlockLinearMaps
  EuclideanSubmanifoldUP TangentConeUP NormalConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import ShapeOperatorContraction.
From MK2 Require Import ReachGraphCharts ReachGraphNormalPairing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphCurvature.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation H := (Hom V W).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation P := (@euclidean_inner_product R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NX := (inner_norm hX).
Local Notation ON := (@euclidean_operator_norm R m q).
Local Notation e := (@euclidean_last_injection_map R m q).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation Diota := (@mk2_graph_differential R m q).
Local Notation Tan M x := (norm_tangent_cone NX M x).
Local Notation Nor M x := (inner_normal_cone NX P M x).
Local Notation form := (@is_local_second_fundamental_form R (m+q)).

Lemma mk2_graph_differential_square (D : H) (u : V) :
  NX (Diota D u)^+2 = NV u^+2+NW (D u)^+2.
Proof.
by rewrite mk2_graph_differentialE !inner_norm_sqr euclidean_block_join_inner.
Qed.

Lemma mk2_graph_differential_norm_lower (D : H) (u : V) : NV u <= NX (Diota D u).
Proof.
rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative //.
by rewrite mk2_graph_differential_square lerDl exprn_ge0 ?inner_norm_nonnegative.
Qed.

Lemma mk2_graph_second_fundamental_norm (A : set V) (f : V -> W)
    (D : V -> H) (x : V) (K : Hom V H) (b : X -> X -> X) (Delta : R) :
  let M := Iota f @` A in
  @is_euclidean_submanifold R (m+q) m 2 M -> A x ->
  (forall z, A z -> has_norm_differential NV NW A f z (D z)) ->
  has_norm_differential NV ON A D x K -> form M (Iota f x) b -> 0 <= Delta ->
  (forall u w, NW (K w u) <= Delta*(NV u*NV w)) ->
  (mk2_second_fundamental_form_norm (Tan M (Iota f x)) b <= Delta%:E)%E.
Proof.
move=> M hM hx hD hK hb hDelta hSecond.
apply: ge_ereal_sup=> r [->|[s [t [hs [ht [hs1 [ht1 ->]]]]]]]; first by rewrite lee_fin.
rewrite lee_fin.
have hTan := @mk2_graph_tangent R m q A f x (D x) (hD x hx).
have [u _ hu] : range (Diota (D x)) s by rewrite -hTan.
have [w _ hw] : range (Diota (D x)) t by rewrite -hTan.
have hu1 : NV u <= 1.
  have he := mk2_graph_differential_norm_lower (D x) u.
  by rewrite hu hs1 in he.
have hw1 : NV w <= 1.
  have he := mk2_graph_differential_norm_lower (D x) w.
  by rewrite hw ht1 in he.
pose c := b s t.
have hNor : Nor M (Iota f x) c.
  move=> z hz; rewrite (inner_symmetric hX).
  case: hb=> _ _ hNormal _.
  by rewrite (hNormal s t z hs ht hz).
have hPair := @mk2_graph_second_fundamental_normal_pairing R m q A f D x K b u w c
  hM hx hD hK hb hNor.
rewrite hu hw in hPair.
change (P c c = P (e (K w u)) c) in hPair.
have hProjectionBound : NX c <= NX (e (K w u)).
  case: (eqVneq c 0)=> [->|hc].
  - by rewrite inner_norm0; exact: inner_norm_nonnegative.
  have hcP : 0 < NX c by rewrite inner_norm_gt0.
  have hCS := inner_cauchy_upper hX (e (K w u)) c.
  have hSq : P c c = NX c * NX c by rewrite -(@inner_norm_sqr R X P hX c) expr2.
  rewrite -hPair hSq in hCS.
  by move: hCS; rewrite (ler_pM2r hcP).
apply: le_trans hProjectionBound _.
rewrite euclidean_last_injection_norm.
apply: le_trans (hSecond u w) _.
have hProd : NV u*NV w <= 1.
  rewrite -[1]mulr1.
  exact: ler_pM (inner_norm_nonnegative hV _) (inner_norm_nonnegative hV _) hu1 hw1.
by have h := ler_wpM2l hDelta hProd; rewrite mulr1 in h.
Qed.
End ReachGraphCurvature.
