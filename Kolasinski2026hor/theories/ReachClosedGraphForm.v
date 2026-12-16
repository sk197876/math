(** MK2, Corollary 3.17. The local ambient graph defines
    the same second fundamental form at a closed-base
    point for every class-two extension of the graph. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities EuclideanHomOperator EuclideanBlockLinearMaps
  TangentConeUP NormalConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import ReachClosedGraphJets ReachClosedGraphJetUniqueness
  ReachGraphDomain ReachGraphCharts ReachGraphNormalPairing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachClosedGraphForm.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation H := (Hom V W).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation PX := (@euclidean_inner_product R (m+q)).
Local Notation NX := (inner_norm hX).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation Diota := (@mk2_graph_differential R m q).
Local Notation Tan M z := (norm_tangent_cone NX M z).
Local Notation Nor M z := (inner_normal_cone NX PX M z).
Local Notation form := (@is_local_second_fundamental_form R (m+q)).

Lemma mk2_closed_graph_form_agrees (c x : V) (r : \bar R) (f : V->W)
    (U1 U2 : set V) (F1 F2 : V->W) (D1 D2 : V->H) (K1 K2 : V->Hom V H)
    (b1 b2 : X->X->X) :
  let A := mk2_graph_closed_base c r in
  let M1 := Iota F1 @` U1 in let M2 := Iota F2 @` U2 in
  (0<r)%E -> A x -> U1 x -> U2 x ->
  mk2_closed_graph_extension A U1 f F1 D1 K1 -> mk2_closed_graph_extension A U2 f F2 D2 K2 ->
  form M1 (Iota F1 x) b1 -> form M2 (Iota F2 x) b2 ->
  Tan M1 (Iota F1 x) = Tan M2 (Iota F2 x) /\
  forall v w, Tan M1 (Iota F1 x) v -> Tan M1 (Iota F1 x) w -> b1 v w=b2 v w.
Proof.
move=> A M1 M2 hr hx hU1 hU2 hE1 hE2 hB1 hB2.
have hJ1 : mk2_closed_graph_jet A f x (D1 x) (K1 x) by exists U1,F1,D1,K1.
have hJ2 : mk2_closed_graph_jet A f x (D2 x) (K2 x) by exists U2,F2,D2,K2.
have [hD hK] := @mk2_closed_graph_jet_unique R m q c x r f (D1 x) (D2 x) (K1 x) (K2 x)
  hr hx hJ1 hJ2.
have hT1 := @mk2_graph_tangent R m q U1 F1 x (D1 x) (hE1.2.2.2.1 x hU1).
have hT2 := @mk2_graph_tangent R m q U2 F2 x (D2 x) (hE2.2.2.2.1 x hU2).
have hT : Tan M1 (Iota F1 x)=Tan M2 (Iota F2 x) by rewrite hT1 hT2 hD.
split=> // v w hv hw.
have [s _ hs] : range (Diota (D1 x)) v by rewrite -hT1.
have [t _ ht] : range (Diota (D1 x)) w by rewrite -hT1.
have hv2 : Tan M2 (Iota F2 x) v by rewrite -hT.
have hw2 : Tan M2 (Iota F2 x) w by rewrite -hT.
pose d := b1 v w-b2 v w.
have hN1 : Nor M1 (Iota F1 x) d.
  move=> a ha.
  have [_ _ hb1 _] := hB1.
  have [_ _ hb2 _] := hB2.
  rewrite (inner_symmetric hX) /d (bilBr (inner_bilinear hX)) (hb1 _ _ _ hv hw ha).
  by rewrite (hb2 _ _ _ hv2 hw2) // -hT.
have hN2 : Nor M2 (Iota F2 x) d by move=> a; rewrite -hT; exact: hN1.
have hM1 := @mk2_graph_submanifold R m q U1 F1 2%N hE1.1.
have hM2 := @mk2_graph_submanifold R m q U2 F2 2%N hE2.1.
have hp1 := @mk2_graph_second_fundamental_normal_pairing R m q U1 F1 D1 x (K1 x) b1 s t d
  hM1 hU1 hE1.2.2.2.1 (hE1.2.2.2.2.1 x hU1) hB1 hN1.
have hp2 := @mk2_graph_second_fundamental_normal_pairing R m q U2 F2 D2 x (K2 x) b2 s t d
  hM2 hU2 hE2.2.2.2.1 (hE2.2.2.2.2.1 x hU2) hB2 hN2.
rewrite hs ht hK in hp1.
rewrite -hD hs ht in hp2.
have hsq : NX d ^+2=0 by rewrite inner_norm_sqr /d {1}(bilBl (inner_bilinear hX)) -/d hp1 hp2 subrr.
have hd : d=0 by apply/eqP; move/eqP: hsq; rewrite expf_eq0 inner_norm_eq0.
by apply/eqP; move/eqP: hd; rewrite /d subr_eq0.
Qed.
End ReachClosedGraphForm.
