(** MK2, Corollary 3.17. A normal acceleration is the
    graph's second fundamental form evaluated on the
    velocity twice. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerNormalization HilbertFormCompactness RealNormUP EuclideanHomOperator
  NormDifferentialUP EuclideanBlockNorms EuclideanBlockLinearMaps
  EuclideanSubmanifoldUP TangentConeUP NormalConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import ShapeOperatorContraction.
From MK2 Require Import ReachGraphCharts ReachGraphNormalPairing ReachGraphCurvature.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphAcceleration.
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

Lemma mk2_graph_normal_acceleration_form (A : set V) (f : V -> W)
    (D : V -> H) (x : V) (K : Hom V H) (b : X -> X -> X) (v a : V) :
  let M := Iota f @` A in
  let w := Diota (D x) v in
  let z := Diota (D x) a + e (K v v) in
  @is_euclidean_submanifold R (m+q) m 2 M -> A x ->
  (forall y, A y -> has_norm_differential NV NW A f y (D y)) ->
  has_norm_differential NV ON A D x K -> form M (Iota f x) b ->
  (forall u, P z (Diota (D x) u)=0) -> z=b w w.
Proof.
move=> M w z hM hx hD hK hb hNormal.
have hTan := @mk2_graph_tangent R m q A f x (D x) (hD x hx).
have hw : Tan M (Iota f x) w by rewrite hTan; exists v.
have ha : Tan M (Iota f x) (Diota (D x) a) by rewrite hTan; exists a.
pose c := z-b w w.
have hcz u (hu : Tan M (Iota f x) u) : P c u=0.
  have [t _ <-] : range (Diota (D x)) u by rewrite -hTan.
  have [hSym hLin hbN hTest] := hb.
  rewrite /c (bilBl (inner_bilinear hX)) hNormal (inner_symmetric hX (b w w))
    (hbN _ _ _ hw hw); last by rewrite hTan; exists t.
  by rewrite subrr.
have hc : Nor M (Iota f x) c by move=> u hu; rewrite hcz.
have hPair := @mk2_graph_second_fundamental_normal_pairing R m q A f D x K b v v c
  hM hx hD hK hb hc.
have hA : P (Diota (D x) a) c=0 by rewrite (inner_symmetric hX) hcz.
have hz : P z c = P (e (K v v)) c.
  by rewrite /z (bilDl (inner_bilinear hX)) hA add0r.
have h0 : NX c ^+2=0.
  rewrite inner_norm_sqr /c {1}(bilBl (inner_bilinear hX)).
  by rewrite -/c hz hPair subrr.
have hczero : c=0 by apply/eqP; move/eqP: h0; rewrite expf_eq0 inner_norm_eq0.
by apply/eqP; move/eqP: hczero; rewrite /c subr_eq0.
Qed.

Lemma mk2_graph_form_diagonal_norm (T : set X) (b : X -> X -> X) (w : X) Delta :
  (forall s, T s -> forall r v, T v -> T (r*:s+v)) -> T 0 ->
  (forall s t, T s -> T t -> b s t=b t s) ->
  (forall r s t u, T s -> T t -> T u -> b (r*:s+t) u=r*:b s u+b t u) ->
  T w -> (mk2_second_fundamental_form_norm T b <= Delta%:E)%E ->
  NX (b w w)<=Delta*NX w ^+2.
Proof.
move=> hSpace hZero hSym hLin hw hNorm.
have hb0 t (ht : T t) : b 0 t=0.
  have h := hLin 1 0 0 t hZero hZero ht.
  rewrite scaler0 add0r scale1r in h.
  have he := congr1 (fun z : X=>z-b 0 t) h.
  rewrite /= subrr addrK in he.
  exact: esym he.
have hb r s t (hs : T s) (ht : T t) : b (r*:s) t=r*:b s t.
  have h := hLin r s 0 t hs hZero ht.
  by rewrite !addr0 in h; rewrite (hb0 _ ht) addr0 in h.
case: (eqVneq w 0)=> [->|hw0].
- by rewrite (hb0 _ hZero) inner_norm0 expr0n // mulr0 lexx.
pose u := inner_normalize hX w.
have hu : T u by rewrite /u /inner_normalize -[X in T X]addr0; exact: hSpace w hw _ _ hZero.
have huN : NX u = 1 := inner_normalize_norm hX hw0.
have hB : NX (b u u)<=Delta.
  rewrite -lee_fin; apply: le_trans _ hNorm.
  apply: ereal_sup_ubound; right; exists u,u; by repeat split.
have hwu : NX w*:u=w := inner_normalizeK hX hw0.
have hScale : b w w=(NX w ^+2)*:b u u.
  have he1 : b w w=NX w*:b u w by rewrite -{1}hwu (hb _ _ _ hu hw).
  have he2 : b w u=NX w*:b u u by rewrite -{1}hwu (hb _ _ _ hu hu).
  by rewrite he1 (hSym u w hu hw) he2 scalerA expr2.
rewrite hScale (real_seminorm_scale (inner_norm_real_norm hX).1)
  (ger0_norm (exprn_ge0 2 (inner_norm_nonnegative hX w))) [Delta*_]mulrC.
have hSq : (0:R)<=NX w ^+2 by rewrite exprn_ge0 ?inner_norm_nonnegative.
have he := ler_wpM2l hSq hB.
exact he.
Qed.
End ReachGraphAcceleration.
