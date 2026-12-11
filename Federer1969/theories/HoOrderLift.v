(** MK2.tex, thm:ho, proof, ll. 2985–3020 (eq:ho:psi-bound,
    eq:ho:AO), with Federer (1969), 3.1.11, pp. 219–223: order bounds
    of the partials D_i psi of psi(x) = [x, f(x), Df(x)] (Federer
    5.2.15(3), p. 554) from bounds of the partials D_s f, and the
    resulting order bounds of x |-> <b_w, D^p G(psi x)> for the
    orthonormal coordinate family of R^m x R^(n-m) x Hom(R^m, R^(n-m)).

    - [ho_order_bound_constant]: constant maps;
    - [ho_order_bound_of_partials]: order bounds from size bounds of
      all partials D_s u with size s <= j;
    - [ho_order_bound_differential]: the order-j bound m B of Du from
      order-j bounds B of the partials D_l u;
    - [ho_lift_coordinate], [ho_lift_functional],
      [ho_lift_coordinate_span], [ho_lift_coordinate_norm],
      [ho_lift_functional_norm], [ho_lift_index_card]: the orthonormal
      coordinate family b_l of P and its functionals z |-> z . b_l;
    - [ho_lift_partial_value], [ho_lift_partial_component]:
      D_i psi = [e_i, D_i f, D D_i f], and D_i f has the order-(J+1)
      bound B_f;
    - [ho_lift_partial_order_bound]: D_i psi has the order-J bound
      1 + B_f + m B_f / t if D_s f has the size bound B_f / t^(size s - 1)
      for 1 <= size s <= J + 2;
    - [ho_lift_jet_order_bound]: the order-j bound
      S_max (1 + N 2^j (t + t B_f + m B_f))^j of
      x |-> <b_w, D^p G(psi x)>, N = m + k + m k. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts CoordinateProjection
  EuclideanRankOneInner InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric InnerConvex HilbertFormCompactness ProductInner
  ScalarInnerProduct RealNormUP NormDifferentialUP NormDifferentialLinear
  NormClassOneUP NormRegularity NormRegularityOperations
  ContinuousMultilinearSealed PartialFunctionUP PartialFunctionExtensionSealed
  RealPower HolderConstant CurrentMapDifferential EllipticIntegrationByParts
  RegularityStatement RegularityJetPartials RegularityJetRecursion
  RegularityOmegaClasses RegularityLiftCalculus RegularityLinearCalculus
  RegularitySetup RegularityHolderTwoLocal RegularityOmegaHolder
  ProductInnerPairRegularity EllipticSymbolOperator SphereIntegralParametric
  NormHigherDifferential
  HoOrderBound HoOrderChain HoOrderJet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoOrderGeneric.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation T := (inner_metric_space hX).
Local Notation Dp := (regularity_partial hC).
Variables (U K : set X) (t delta : R).
Hypothesis ht : 0 < t.
Hypothesis hKU : K `<=` U.
Hypothesis hU : forall y, U y -> norm_domain_interior NX U y.

(** Source for [ho_partial_constant]: Federer 3.1.1, p. 210: the
    partials of a constant map vanish on U. *)
Lemma ho_partial_constant (w0 : W) (i : 'I_m) a :
  U a -> Dp U (fun _ => w0) [:: i] a = 0.
Proof.
move=> ha.
have hd := @norm_differential_constant R X W NX NW GX GW U a w0 (hU ha).
by rewrite (regularity_partial_first i hd) hom_zeroE.
Qed.

(** Source for [ho_order_bound_constant]: the constant map w0 has
    every order bound |w0|. *)
Lemma ho_order_bound_constant j (w0 : W) :
  ho_order_bound hC U K t delta j (fun _ => w0) (NW w0).
Proof.
have hs : ho_size_bound hC K t delta (fun _ => w0) (NW w0).
  exists (NW w0), 0; do !split=> //.
  - exact: inner_norm_nonnegative.
  - by move=> x y _ _; rewrite inner_metric_distanceE subrr inner_norm0 mul0r.
  - by rewrite mulr0 addr0.
case: j=> [|j]; first by split=> //; exact: norm_class_constant.
split=> //; split; first exact: norm_class_constant.
move=> i.
have hz : ho_order_bound hC U K t delta j (Dp U (fun _ => w0) [:: i]) 0.
  have h0 := @ho_order_bound_zero R m W C hC U K t delta j ht hKU hU.
  apply: (ho_order_bound_agree hKU _ h0).
  by move=> x hx; rewrite ho_partial_constant.
apply: ho_order_bound_le ht hz _.
by rewrite divr_ge0 ?inner_norm_nonnegative // ltW.
Qed.

(** Source for [ho_order_bound_of_partials]: MK2 lem:ho:tower, proof,
    l. 2700, with Federer 3.1.11, p. 223: if u is of class j on U and
    D_s u has the size bound B / t^(size s) for size s <= j, then u
    has the order-j bound B. *)
Lemma ho_order_bound_of_partials j (u : X -> W) (B : R) :
  norm_class GX GW U u j ->
  (forall s : seq 'I_m, (size s <= j)%N ->
    ho_size_bound hC K t delta (Dp U u s) (B / t ^+ size s)) ->
  ho_order_bound hC U K t delta j u B.
Proof.
have hnil (v : X -> W) x : U x -> Dp U v [::] x = v x.
  move=> hx; apply: (@regularity_partial_value R m W C hC U v [::] x (v x)).
  by split.
elim: j u B=> [|j ih] u B hu hs.
  split; last exact: hu.
  have := hs [::] (leqnn 0); rewrite expr0 divr1.
  by apply: ho_size_bound_agree=> x hx; rewrite hnil //; exact: hKU.
have hs0 : ho_size_bound hC K t delta u B.
  have := hs [::] (leq0n _); rewrite expr0 divr1.
  by apply: ho_size_bound_agree=> x hx; rewrite hnil //; exact: hKU.
split=> //; split; first exact: norm_class_lower hu.
move=> i; apply: ih.
  exact: (@regularity_partial_seq_class R m W C hC U u [:: i] j hu).
move=> s hsj.
have hcl : norm_class GX GW U u (size s).+1.
  by apply: norm_class_lower hu; rewrite ltnS.
have := hs (rcons s i); rewrite size_rcons ltnS=> /(_ hsj).
have -> : B / t ^+ (size s).+1 = B / t / t ^+ size s.
  by rewrite exprSr invfM mulrA mulrAC.
apply: ho_size_bound_agree=> x hx.
by rewrite (regularity_partial_rcons i hcl (hKU hx)).
Qed.
End HoOrderGeneric.

Section HoOrderLift.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation DY := (regularity_partial hY).
Local Notation DP := (regularity_partial hP).
Local Notation hS := (scalar_inner_productP R).
Local Notation T := (inner_metric_space hX).
Local Notation TP := (inner_metric_space hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ZG :=
  (fun j => @ContinuousMultilinear.space R j P R^o NP NS GP GS).
Local Notation evG :=
  (fun j => @ContinuousMultilinear.evaluation R j P R^o NP NS GP GS).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation hZG :=
  (fun j => @ContinuousMultilinear.laws R j P R^o NP NS GP GS).
Local Notation J V G j := (@PartialFunctionExtension.value P (ZG j)
  (@norm_higher_differential R P R^o NP NS GP GS ZG evG ZNG hZG V G j) 0).
Local Notation IP := ((('I_m + 'I_k) + ('I_m * 'I_k))%type).
Local Notation NI := #|{: IP}|.

(** Source for [ho_lift_coordinate]: Federer 1.7.9, p. 35, and
    1.7.11, p. 36: the orthonormal coordinate family of
    R^m x R^(n-m) x Hom(R^m, R^(n-m)), indexed by 'I_N, N = m + k + m k. *)
Definition ho_lift_coordinate (l : 'I_NI) : P :=
  regularity_coordinate_family R (enum_val l).

(** Source for [ho_lift_functional]: Federer 1.7.1, p. 28: the
    coordinate functionals z |-> z . b_l. *)
Definition ho_lift_functional (l : 'I_NI) : Hom P R^o :=
  regularity_inner_functional hP (ho_lift_coordinate l).

(** Source for [ho_lift_coordinate_span]: Federer 1.7.9, p. 35, and
    1.7.11, p. 36: z = sum_l (z . b_l) b_l. *)
Lemma ho_lift_coordinate_span (z : P) :
  z = \sum_(l < NI) ho_lift_functional l z *: ho_lift_coordinate l.
Proof.
rewrite [LHS]regularity_coordinate_family_span.
exact: (big_enum_val (fun b : IP =>
  regularity_inner_functional hP (regularity_coordinate_family R b) z *:
    regularity_coordinate_family R b)).
Qed.

(** Source for [ho_lift_coordinate_norm]: Federer 1.7.9, p. 35, and
    1.7.11, p. 36: |b_l| <= 1. *)
Lemma ho_lift_coordinate_norm (l : 'I_NI) : NP (ho_lift_coordinate l) <= 1.
Proof.
suff hs : NP (ho_lift_coordinate l) ^+ 2 = 1.
  by have := inner_norm_nonnegative hP (ho_lift_coordinate l); nra.
rewrite regularity_product_norm_sqr /ho_lift_coordinate.
case: (enum_val l)=> [[a|r]|q] /=; rewrite ?rank_one_norm ?inner_norm0;
  rewrite ?coordinate_basis_inner_norm !expr2 ?mul0r ?mulr1 ?add0r ?addr0 //.
Qed.

(** Source for [ho_lift_functional_norm]: Federer 1.7.1, p. 28, the
    Cauchy inequality |z . b_l| <= |z| |b_l| <= |z|. *)
Lemma ho_lift_functional_norm (l : 'I_NI) (z : P) :
  inner_norm hS (ho_lift_functional l z) <= NP z.
Proof.
rewrite scalar_inner_normE.
apply: le_trans (inner_cauchy hP z (ho_lift_coordinate l)) _.
by rewrite ler_piMr ?inner_norm_nonnegative ?ho_lift_coordinate_norm.
Qed.

(** Source for [ho_lift_index_card]: N = m + k + m k. *)
Lemma ho_lift_index_card : NI = (m + k + m * k)%N.
Proof. by rewrite !card_sum card_prod !card_ord. Qed.

Variables (U K : set X) (t delta : R).
Hypothesis ht : 0 < t.
Hypothesis hKU : K `<=` U.
Hypothesis hU : forall y, U y -> norm_domain_interior NX U y.

(** Source for [ho_order_bound_differential]: Federer 5.2.11, p. 547,
    Dg(x) = sum_l X_l D_l g(x), with 1.7.9, p. 35, |X_l y| = |y|: if
    every partial D_l g has the order-j bound B, then Dg has the
    order-j bound m B. *)
Lemma ho_order_bound_differential (g : X -> Y) j (B : R) :
  norm_class GX GY U g 1 ->
  (forall l : 'I_m, ho_order_bound hY U K t delta j (DY U g [:: l]) B) ->
  ho_order_bound hH U K t delta j (D U g) (m%:R * B).
Proof.
move=> hg hB.
have hl (l : 'I_m) : ho_order_bound hH U K t delta j
    (fun x => @rank_one_left R m k (e l) (DY U g [:: l] x))
    (1 * B).
  have := @ho_order_bound_hom R m U K t delta _ _ _ _ hY hH
    (@rank_one_left R m k (e l)) 1 j _ B ht hKU ler01.
  apply; last exact: hB.
  move=> y; rewrite rank_one_leftE rank_one_norm.
  by rewrite coordinate_basis_inner_norm.
have hs := ho_order_bound_sum (index_enum 'I_m) ht hKU hU hl.
have -> : m%:R * B = \sum_(l < m) 1 * B.
  by rewrite sumr_const card_ord mul1r mulr_natl.
apply: (ho_order_bound_agree hKU _ hs)=> x hx.
rewrite [RHS]hom_rank_one_sum; apply: eq_bigr=> l _.
by rewrite rank_one_leftE
  (regularity_partial_first_euclidean l (leqnn 1) hg hx).
Qed.

Variables (f : X -> Y) (J0 : nat) (Bf : R).
Local Notation psi := (regularity_lift U f).
Local Notation Ds := (DY U f).
Hypothesis hf : norm_class GX GY U f J0.+2.
Hypothesis hfB : forall s : seq 'I_m, (1 <= size s <= J0.+2)%N ->
  ho_size_bound hY K t delta (Ds s) (Bf / t ^+ (size s).-1).

(** Source for [ho_lift_partial_value]: Federer 3.1.11, pp. 220–223:
    D_i psi(x) = [e_i, D_i f(x), D D_i f(x)] for x in U. *)
Lemma ho_lift_partial_value (i : 'I_m) x :
  U x -> DP U psi [:: i] x = ((e i, Ds [:: i] x), D U (Ds [:: i]) x).
Proof.
move=> hx.
have hf2 : norm_class GX GY U f 2.
  by apply: norm_class_lower hf; rewrite !ltnS.
have [L [hL hLe]] := @regularity_lift_differential R m k U f hU x hf2 hx.
by rewrite (regularity_partial_first i hL) hLe.
Qed.

(** Source for [ho_lift_partial_component]: MK2 thm:ho, proof,
    l. 3000, with Federer 3.1.11, p. 223: D_i f has the order-(J+1)
    bound B_f. *)
Lemma ho_lift_partial_component (i : 'I_m) :
  ho_order_bound hY U K t delta J0.+1 (Ds [:: i]) Bf.
Proof.
apply: ho_order_bound_of_partials=> //.
  exact: (@regularity_partial_seq_class R m Y _ hY U f [:: i] J0.+1 hf).
move=> s hs.
have hcl : norm_class GX GY U f (size s).+1.
  by apply: norm_class_lower hf; rewrite ltnS.
have := @hfB (rcons s i); rewrite size_rcons /= ltnS hs=> /(_ isT).
apply: ho_size_bound_agree=> x hx.
by rewrite (regularity_partial_rcons i hcl (hKU hx)).
Qed.

(** Source for [ho_lift_partial_order_bound]: MK2 thm:ho, proof,
    eq:ho:psi-bound, with Federer 3.1.11, p. 223, and 5.2.11,
    p. 547: D_i psi has the order-J bound 1 + B_f + m B_f / t. *)
Lemma ho_lift_partial_order_bound (i : 'I_m) :
  ho_order_bound hP U K t delta J0 (DP U psi [:: i])
    (1 + Bf + m%:R * (Bf / t)).
Proof.
have hg := ho_lift_partial_component i.
have hn : NP ((e i, 0), 0) = 1.
  have h := product_first_injection_norm hXY hH
    (@product_first_injection_hom R X Y (e i)).
  by rewrite (product_first_injection_norm hX hY)
    coordinate_basis_inner_norm in h.
have h1 := @ho_order_bound_constant R m P _ hP U K t delta ht hKU hU J0
  ((e i, 0), 0).
rewrite hn in h1.
have h2 : ho_order_bound hP U K t delta J0
    (fun x => @product_first_injection_hom R (X * Y)%type H
      (@product_second_injection_hom R X Y (Ds [:: i] x))) (1 * (1 * Bf)).
  have := @ho_order_bound_hom R m U K t delta _ _ _ _ hXY hP
    (@product_first_injection_hom R (X * Y)%type H) 1 J0 _ (1 * Bf)
    ht hKU ler01.
  apply=> [w|]; first by rewrite product_first_injection_norm mul1r.
  have := @ho_order_bound_hom R m U K t delta _ _ _ _ hY hXY
    (@product_second_injection_hom R X Y) 1 J0 _ Bf ht hKU ler01.
  apply=> [w|]; first by rewrite product_second_injection_norm mul1r.
  exact: ho_order_bound_lower hg.
have h3 : ho_order_bound hP U K t delta J0
    (fun x => @product_second_injection_hom R (X * Y)%type H
      (D U (Ds [:: i]) x)) (1 * (m%:R * (Bf / t))).
  have := @ho_order_bound_hom R m U K t delta _ _ _ _ hH hP
    (@product_second_injection_hom R (X * Y)%type H) 1 J0 _
    (m%:R * (Bf / t)) ht hKU ler01.
  apply=> [w|]; first by rewrite product_second_injection_norm mul1r.
  apply: ho_order_bound_differential.
    exact: (@regularity_partial_seq_class R m Y _ hY U f [:: i] 1
      (norm_class_lower (isT : (2 <= J0.+2)%N) hf)).
  by move=> l; exact: ho_order_bound_partial hg.
have h := ho_order_bound_add ht hKU hU (ho_order_bound_add ht hKU hU h1 h2) h3.
rewrite !mul1r in h; apply: (ho_order_bound_agree hKU _ h)=> x hx.
rewrite ho_lift_partial_value //=.
by congr ((_, _), _); rewrite /= ?addr0 ?add0r.
Qed.

Variables (V : set P) (G : P -> R^o) (n : nat).
Hypothesis hG : norm_class GP GS V G n.
Hypothesis hUV : forall x, U x -> V (psi x).
Variables (Z : set P) (Hpsi : R) (alpha : nat -> R).
Hypothesis hZV : Z `<=` V.
Hypothesis hZ : is_inner_convex Z.
Hypothesis hKZ : forall x, K x -> Z (psi x).
Hypothesis halpha0 : forall p, 0 <= alpha p.
Hypothesis halpha : forall p z, (p <= n)%N -> Z z ->
  ZNG p (J V G p z) <= alpha p.
Hypothesis hHpsi : is_holder_bound (K : set T) (psi : T -> TP) delta Hpsi.
Hypothesis hBf0 : 0 <= Bf.

(** Source for [ho_lift_jet_order_bound]: MK2 thm:ho, proof,
    ll. 2995–3020 (eq:ho:psi-bound, eq:ho:AO), with Federer 3.1.11,
    pp. 219–223: x |-> <b_w, D^p G(psi x)> has the order-j bound
    S_max (1 + N 2^j (t + t B_f + m B_f))^j, N = m + k + m k. *)
Theorem ho_lift_jet_order_bound (Smax : R) (j p : nat) (w : seq 'I_NI) :
  (forall p', (p' < n)%N ->
    alpha p' + real_power t delta * (alpha p'.+1 * Hpsi) <= Smax) ->
  (j <= J0.+1)%N -> (j + p < n)%N ->
  ho_order_bound hS U K t delta j
    (ho_jet_family hP ho_lift_coordinate V G psi p w)
    (Smax * (1 + (m + k + m * k)%:R * 2 ^+ j * (t + t * Bf + m%:R * Bf))
      ^+ j).
Proof.
move=> hSm hjJ hjp.
have hf2 : norm_class GX GY U f 2.
  by apply: norm_class_lower hf; rewrite !ltnS.
have hpsi : norm_class GX GP U psi 1 := regularity_lift_class hU hf2.
have hB0 : 0 <= t + t * Bf + m%:R * Bf.
  apply: addr_ge0; last exact: mulr_ge0 (ler0n _ _) hBf0.
  by apply: addr_ge0; [exact: ltW | exact: mulr_ge0 (ltW ht) hBf0].
have hDpsi (i : 'I_m) : ho_order_bound hP U K t delta J0 (DP U psi [:: i])
    ((t + t * Bf + m%:R * Bf) / t).
  have -> : (t + t * Bf + m%:R * Bf) / t = 1 + Bf + m%:R * (Bf / t).
    by field; rewrite gt_eqF.
  exact: ho_lift_partial_order_bound.
rewrite -ho_lift_index_card.
exact: (ho_jet_family_order_bound ho_lift_coordinate_span
  ho_lift_coordinate_norm hG hpsi hUV hZV hZ hKZ halpha0 halpha hHpsi
  ho_lift_functional_norm ht hKU hU hB0 hDpsi w hSm hjJ hjp).
Qed.
End HoOrderLift.
