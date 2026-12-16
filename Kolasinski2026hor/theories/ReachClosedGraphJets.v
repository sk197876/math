(** MK2, Corollary 3.17. The first and second differentials
    on the closed base ball come from a local class-two
    extension. On its interior they are the actual open
    domain differentials. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator NormRegularity
  NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional NormLinearDomainLaws RelativeClassUP.
From MK2 Require Import ReachDerivativeFields ReachGraphDomain.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachClosedGraphJets.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation H := (Hom V W).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation NH := (@euclidean_operator_norm R m q).
Local Notation GH := (@euclidean_operator_norm_is_norm R m q).

Definition mk2_closed_graph_extension (A U : set V) (f F : V->W)
    (D : V->H) (K : V->Hom V H) :=
  norm_class GV GW U F 2%N /\ norm_class GV GH U D 1%N /\
  (forall z, A z -> U z -> f z=F z) /\
  (forall z, U z -> has_norm_differential NV NW U F z (D z)) /\
  (forall z, U z -> has_norm_differential NV NH U D z (K z)) /\
  (forall w, norm_class GV GH U (fun x=>K x w) 0%N).

Definition mk2_closed_graph_jet (A : set V) (f : V->W) x (L : H) (B : Hom V H) :=
  exists U F D K, U x /\ mk2_closed_graph_extension A U f F D K /\ D x=L /\ K x=B.

Lemma mk2_closed_graph_jet_exists (A : set V) (f : V->W) x :
  @norm_class_relative R V W NV NW GV GW A A f 2%N -> A x ->
  exists L B, mk2_closed_graph_jet A f x L B.
Proof.
move=> hF hx.
have [U [F [hxU [hFC hEq]]]] := hF x hx.
have [D [hDC hD]] := @mk2_graph_operator_derivative_field R m q U F 1%N hFC.
have [K [hK hKC]] := @mk2_class_directional_fields R V H NV NH GV GH U D 0%N hDC.
exists (D x),(K x),U,F,D,K; split=> //; split; last by split.
split; first exact hFC.
split; first exact hDC.
split; last by do 2 (split=> //).
by move=> z hz hzU; exact: (hEq z hz hzU).2.
Qed.

Lemma mk2_graph_extension_derivatives_agree (A O U : set V) (f F : V->W)
    (D E : V->H) (K L : V->Hom V H) x :
  O `<=` A -> O x -> U x ->
  (forall z, O z -> has_norm_differential NV NW O f z (D z)) ->
  (forall z, O z -> has_norm_differential NV NH O D z (K z)) ->
  mk2_closed_graph_extension A U f F E L -> D x=E x /\ K x=L x.
Proof.
move=> hOA hxO hxU hD hK [hClass [hEC [hF [hE [hL hLC]]]]].
pose B := O `&` U.
have hBO : B `<=` O by move=> z hz; exact hz.1.
have hBU : B `<=` U by move=> z hz; exact hz.2.
have hxB : B x by split.
have hB z (hz : B z) : norm_domain_interior NV B z.
  apply: norm_domain_intersection_interior.
  - exact: norm_differential_interior (hD z hz.1).
  - exact: norm_differential_interior (hE z hz.2).
have hEq z (hz : B z) : D z=E z.
  have hd := norm_differential_restrict hBO (hB z hz) (hD z hz.1).
  have he := norm_differential_restrict hBU (hB z hz) (hE z hz.2).
  have hdF := @norm_differential_domain_agreement R V W NV NW GV B f F z (D z)
    (fun y hy=>hF y (hOA _ hy.1) hy.2) hd.
  exact (@norm_differential_unique R V W NV NW GV GW B F z (D z) (E z) hdF he).
split; first exact: hEq.
have hk := norm_differential_restrict hBO (hB x hxB) (hK x hxO).
have hl := norm_differential_restrict hBU (hB x hxB) (hL x hxU).
have hkE := @norm_differential_domain_agreement R V H NV NH GV B D E x (K x) hEq hk.
exact (@norm_differential_unique R V H NV NH GV GH B E x (K x) (L x) hkE hl).
Qed.

Lemma mk2_graph_interior_jet (c : V) (r : \bar R) (f : V->W)
    (D : V->H) (K : V->Hom V H) x :
  let A := mk2_graph_closed_base c r in
  let O := mk2_graph_open_base c r in
  @norm_class_relative R V W NV NW GV GW A A f 2%N -> O x ->
  (forall z, O z -> has_norm_differential NV NW O f z (D z)) ->
  (forall z, O z -> has_norm_differential NV NH O D z (K z)) ->
  mk2_closed_graph_jet A f x (D x) (K x).
Proof.
move=> A O hRel hx hD hK.
have hOA : O `<=` A by move=> z hz; exact: ltW hz.
have [L [B [U [F [E [J [hxU [hExt [hL hB]]]]]]]]] := mk2_closed_graph_jet_exists hRel (hOA x hx).
have [hDE hKJ] := @mk2_graph_extension_derivatives_agree A O U f F D E K J x
  hOA hx hxU hD hK hExt.
by exists U,F,E,J; rewrite hDE hKJ.
Qed.
End ReachClosedGraphJets.
