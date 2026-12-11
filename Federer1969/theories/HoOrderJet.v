(** MK2.tex, thm:ho, proof, ll. 2995–3020 (eq:ho:psi-bound, eq:ho:AO),
    with Federer (1969), 3.1.11, pp. 219–223 (chain rule and the
    recursion D^(p+1) G = D (D^p G)), and 5.2.15, p. 556 (the
    Lipschitz bounds alpha_(p+1) of D^p G on a convex set): order
    bounds of the maps x |-> <b_(w_1) ... b_(w_p), D^p G(psi(x))>.

    The inner product space P carries a finite family of vectors b_l
    of length at most 1 and linear functionals c_l with
    z = sum_l c_l(z) b_l.

    - [ho_jet_arguments]: the argument family of D^p G built from the
      last p entries of a word w (padded by 0);
    - [ho_jet_family]: F p w x = D^p G(psi x)(b_w);
    - [ho_jet_family_partial]: the chain rule
      D_i (F p w) = sum_l c_l (D_i psi) F (p + 1) (w, l);
    - [ho_jet_family_size]: the size bound
      alpha_p + t^delta alpha_(p+1) H_psi on K;
    - [ho_order_bound_chain_partials], [ho_chain_bound_closed_partials]:
      the chain estimate of HoOrderChain.v with bounds of the partials
      D_i psi only (the size of psi itself does not enter);
    - [ho_jet_family_order_bound]: the order-j bound
      C_max (1 + N 2^j B)^j of F p w, with
      C_max = max_(p' <= P0) (alpha_p' + t^delta alpha_(p'+1) H_psi). *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric InnerConvex HilbertFormCompactness ScalarInnerProduct
  RealNormUP NormDifferentialUP NormDifferentialFiniteCalculus
  NormClassOneUP NormClassHigherUP NormClassHigherFields
  NormClassHigherDerivative NormHigherDifferentialUP NormHigherDifferential
  NormHigherDifferentialFields NormRegularity NormRegularityOperations
  NormRegularityLinearMaps ProductInnerDifferential ContinuousMultilinearUP
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ContinuousMultilinearSealed ConcatenatedFamilies MultilinearArguments
  MultilinearSuccessorArguments
  PartialFunctionUP PartialFunctionExtensionSealed RealPower HolderConstant
  RegularityStatement RegularityJetPartials RegularityJetBounds
  RegularityLinearCalculus HoOrderBound HoOrderChain.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoJetArguments.
Variables (R : realType) (P : lmodType R) (N : nat) (b : 'I_N -> P).

(** Source for [ho_jet_arguments]: Federer 3.1.11, p. 219: the
    argument family (b_(w_1), ..., b_(w_p)) of D^p G, read from the
    last p entries of the word w and padded by 0 in front. *)
Definition ho_jet_arguments (p : nat) (w : seq 'I_N) : {ffun 'I_p -> P} :=
  [ffun l : 'I_p => nth 0 (rev (map b w)) (p.-1 - l)].

(** Source for [ho_jet_arguments_rcons]: Federer 3.1.11, p. 219: the
    arguments of the word (w, l) at order p + 1 are those of w at
    order p followed by b_l. *)
Lemma ho_jet_arguments_rcons (p : nat) (w : seq 'I_N) (l : 'I_N) :
  ho_jet_arguments p.+1 (rcons w l) =
    multilinear_successor_arguments (ho_jet_arguments p w) (b l).
Proof.
apply/ffunP=> i.
rewrite /multilinear_successor_arguments /multilinear_arguments_cast ffunE
  /multilinear_arguments_join ffunE /concatenate_family.
rewrite ffunE map_rcons rev_rcons /=.
case: splitP=> j /= hj; rewrite ?ffunE.
- have hjp : (j < p)%N := ltn_ord j.
  have hp0 : (0 < p)%N := leq_ltn_trans (leq0n _) hjp.
  have e : (p - j = (p.-1 - j).+1)%N.
    by rewrite -subSn ?prednK // -ltnS prednK.
  by rewrite hj /= e.
- have hj0 : j = ord0 by apply: val_inj; case: j {hj}=> [[]].
  by rewrite hj hj0 /= addn0 subnn.
Qed.
End HoJetArguments.

(** Source for [ho_chain_bound_nonneg]: the recursive bound of
    HoOrderChain.v is nonnegative for nonnegative data. *)
Lemma ho_chain_bound_nonneg (R : realType) (S : nat -> R) (N : nat)
    (Bpsi : R) (P0 j p : nat) :
  (forall p', (p' <= P0)%N -> 0 <= S p') -> 0 <= Bpsi ->
  (j + p <= P0)%N -> 0 <= ho_chain_bound S N Bpsi j p.
Proof.
move=> hS0 hB0; elim: j p=> [|j ih] p hjp /=; first exact: hS0.
have hp : (p <= P0)%N by apply: leq_trans hjp; rewrite leq_addl.
have hjp' : (j + p.+1 <= P0)%N by rewrite addnS -addSn.
by rewrite addr_ge0 ?hS0 // !mulr_ge0 ?exprn_ge0 // ih.
Qed.

(** Source for [ho_chain_bound_closed_le]: MK2 thm:ho, proof, l. 3020:
    if 0 <= S p <= Smax for p <= P0 and 0 <= B, then
    Comp j p <= Smax (1 + N 2^j B)^j. *)
Lemma ho_chain_bound_closed_le (R : realType) (S : nat -> R) (N : nat)
    (Bpsi Smax : R) (P0 j p : nat) :
  (forall p', (p' <= P0)%N -> 0 <= S p' <= Smax) -> 0 <= Bpsi ->
  (j + p <= P0)%N ->
  ho_chain_bound S N Bpsi j p <= Smax * (1 + N%:R * 2 ^+ j * Bpsi) ^+ j.
Proof.
move=> hSm hB0; elim: j p=> [|j ih] p hjp.
  by rewrite expr0 mulr1; case/andP: (hSm p hjp).
rewrite ho_chain_boundS.
have hp : (p <= P0)%N by apply: leq_trans hjp; rewrite leq_addl.
have hjp' : (j + p.+1 <= P0)%N by rewrite addnS -addSn.
have h1 := ih _ hjp'.
have /andP [hSp0 hSpm] := hSm p hp.
have hSm0 : 0 <= Smax := le_trans hSp0 hSpm.
have -> : N%:R * 2 ^+ j.+1 * Bpsi = 2 * (N%:R * 2 ^+ j * Bpsi).
  by rewrite exprS; ring.
set a := N%:R * 2 ^+ j * Bpsi.
have ha0 : 0 <= a by rewrite !mulr_ge0 // exprn_ge0.
set Y := (1 + 2 * a) ^+ j.
have hY1 : 1 <= Y by rewrite exprn_ege1 // lerDl mulr_ge0.
have hXY : (1 + a) ^+ j <= Y.
  rewrite lerXn2r ?nnegrE ?addr_ge0 ?mulr_ge0 // lerD2l.
  by rewrite -[X in X <= _]mul1r ler_wpM2r // ler1n.
apply: (@le_trans _ _ (Smax + a * (Smax * Y))).
  apply: lerD=> //.
  by apply: ler_wpM2l=> //; apply: le_trans h1 _; exact: ler_wpM2l.
rewrite exprS -/Y.
have e : Smax * ((1 + 2 * a) * Y) = Smax * Y + 2 * a * (Smax * Y) by ring.
rewrite e; apply: lerD; first by rewrite ler_peMr.
by apply: ler_wpM2r; [rewrite mulr_ge0 // (le_trans ler01 hY1)|
  rewrite ler_peMl // ler1n].
Qed.

Section HoOrderJet.
Variables (R : realType) (m : nat) (P : lmodType R) (CP : P -> P -> R).
Hypothesis hP : is_inner_product CP.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation hS := (scalar_inner_productP R).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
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
Local Notation Ds := (regularity_partial hS).
Local Notation Dpsi := (regularity_partial hP).

Variables (N : nat) (c : 'I_N -> Hom P R^o) (b : 'I_N -> P).
Hypothesis hspan : forall z, z = \sum_(l < N) c l z *: b l.
Hypothesis hb : forall l, NP (b l) <= 1.
Local Notation args := (ho_jet_arguments b).

(** Source for [ho_jet_arguments_norm]: each argument has length at
    most 1. *)
Lemma ho_jet_arguments_norm (p : nat) (w : seq 'I_N) (l : 'I_p) :
  NP (args p w l) <= 1.
Proof.
rewrite ffunE; set s := rev (map b w); set i := (p.-1 - l)%N.
case: (ltnP i (size s))=> hi; last by rewrite nth_default // inner_norm0.
have : nth 0 s i \in map b (rev w) by rewrite map_rev mem_nth.
by move=> /mapP [l' _ ->]; exact: hb.
Qed.

(** Source for [ho_jet_arguments_prod]: the product of the lengths of
    the arguments is at most 1. *)
Lemma ho_jet_arguments_prod (p : nat) (w : seq 'I_N) :
  \prod_(l < p) NP (args p w l) <= 1.
Proof.
apply: prodr_ile1=> l _.
by rewrite inner_norm_nonnegative ho_jet_arguments_norm.
Qed.

(** Source for [ho_jet_family]: MK2 thm:ho, proof, l. 3010, with
    Federer 3.1.11, p. 219: F p w x = <b_w, D^p G(psi x)>. *)
Definition ho_jet_family (V : set P) (G : P -> R^o) (psi : X -> P)
    (p : nat) (w : seq 'I_N) (x : X) : R^o :=
  evG p (args p w) (J V G p (psi x)).

Variables (V : set P) (G : P -> R^o) (n : nat).
Hypothesis hG : norm_class GP GS V G n.

(** Source for [ho_jet_evaluation_differential]: Federer 3.1.11,
    pp. 218–219: for p < n the map y |-> <a, D^p G(y)> has at z in V
    the differential v |-> <(a, v), D^(p+1) G(z)>. *)
Lemma ho_jet_evaluation_differential (p : nat) (a : {ffun 'I_p -> P})
    (z : P) :
  (p < n)%N -> V z ->
  exists L : Hom P R^o,
    has_norm_differential NP NS V (fun y => evG p a (J V G p y)) z L /\
    forall v, L v = evG p.+1 (multilinear_successor_arguments a v)
      (J V G p.+1 z).
Proof.
move=> hp hz.
have [hF _] := @regularity_jet_bound_fields R P R^o NP NS GP GS V G n hG.
have [L [hL he]] := @norm_higher_differential_field_step_elim R P R^o NP GP
  ZG evG ZNG V G p (J V G p) z (J V G p.+1 z) (hF p (ltnW hp))
  (hF p.+1 hp z hz).
have hb' := continuous_multilinear_evaluation_bounded GP (hZG p) a.
exists (hom_comp (evG p a) L); split.
  exact: (norm_differential_postcompose GP hL hb').
by move=> v; rewrite hom_compE he.
Qed.

(** Source for [ho_jet_evaluation_class]: Federer 3.1.11, p. 221: for
    p <= n the map y |-> <a, D^p G(y)> is of class n - p on V. *)
Lemma ho_jet_evaluation_class (p : nat) (a : {ffun 'I_p -> P}) :
  (p <= n)%N ->
  norm_class GP GS V (fun y => evG p a (J V G p y)) (n - p).
Proof.
move=> hp.
have [hF _] := @regularity_jet_bound_fields R P R^o NP NS GP GS V G n hG.
pose hNp := continuous_multilinear_norm_is_norm GS (hZG p).
have hG' : norm_class GP GS V G (p + (n - p)) by rewrite subnKC.
have hcl : norm_class GP hNp V (J V G p) (n - p).
  exact: (@norm_class_higher_derivative_field R p (n - p) P R^o NP NS GP GS
    ZG evG ZNG hZG
    (fun j => @ContinuousMultilinear.space R j P (ZG p) NP (ZNG p) GP hNp)
    (fun j => @ContinuousMultilinear.evaluation R j P (ZG p) NP (ZNG p) GP
      hNp)
    (fun j => @ContinuousMultilinear.norm R j P (ZG p) NP (ZNG p) GP hNp)
    (fun j => @ContinuousMultilinear.laws R j P (ZG p) NP (ZNG p) GP hNp)
    V G (J V G p) hG' (hF p hp)).
exact: (@norm_class_postcompose_linear R P (ZG p) R^o NP (ZNG p) NS GP
  hNp GS V _ (evG p a) (n - p)
  (continuous_multilinear_evaluation_bounded GP (hZG p) a) hcl).
Qed.

Variables (U : set X) (psi : X -> P).
Hypothesis hpsi : norm_class GX GP U psi 1.
Hypothesis hUV : forall x, U x -> V (psi x).

(** Source for [ho_jet_family_class]: Federer 3.1.11, p. 221, and
    3.1.1, p. 210: F p w is of class 0 on U for p <= n, and of class
    1 for p < n. *)
Lemma ho_jet_family_class (p : nat) (w : seq 'I_N) (j : nat) :
  (j <= 1)%N -> (p + j <= n)%N ->
  norm_class GX GSi U (ho_jet_family V G psi p w) j.
Proof.
move=> hj hpj.
have hp : (p <= n)%N by apply: leq_trans hpj; rewrite leq_addr.
have hcl := ho_jet_evaluation_class (args p w) hp.
have hjn : (j <= n - p)%N by rewrite leq_subRL.
apply/(regularity_scalar_class GX).
exact: (norm_class_compose_on hUV (norm_class_lower hj hpsi)
  (norm_class_lower hjn hcl)).
Qed.

(** Source for [ho_jet_family_partial]: MK2 thm:ho, proof, l. 3010,
    with Federer 3.1.1, p. 210, and 3.1.11, pp. 219–223: the chain
    rule D_i (F p w) = sum_l c_l (D_i psi) F (p + 1) (w, l) on U. *)
Lemma ho_jet_family_partial (p : nat) (w : seq 'I_N) (i : 'I_m) (x : X) :
  (p < n)%N -> U x ->
  Ds U (ho_jet_family V G psi p w) [:: i] x =
    \sum_(l < N) c l (Dpsi U psi [:: i] x) *:
      ho_jet_family V G psi p.+1 (rcons w l) x.
Proof.
move=> hp hx.
have [Lu [hLu hLue]] := regularity_partial_first_class (leqnn 1) hpsi hx.
have [LF [hLF hLFe]] :=
  ho_jet_evaluation_differential (args p w) hp (hUV hx).
have hc := norm_differential_compose_on GX GP GS hUV hLu hLF.
have hc' := (@regularity_scalar_differential R X NX U
  (fun x => evG p (args p w) (J V G p (psi x))) x (hom_comp LF Lu)).2 hc.
rewrite /ho_jet_family (regularity_partial_first i hc') hom_compE -hLue.
rewrite [in LF _](hspan (Dpsi U psi [:: i] x)).
rewrite -hom_as_linearE linear_sum; apply: eq_bigr=> l _.
rewrite linearZ /= -[hom_as_linear LF _]/(LF _) hLFe.
by rewrite ho_jet_arguments_rcons.
Qed.

Variables (K : set X) (Z : set P) (t delta Hpsi : R) (alpha : nat -> R).
Hypothesis hZV : Z `<=` V.
Hypothesis hZ : is_inner_convex Z.
Hypothesis hKZ : forall x, K x -> Z (psi x).
Hypothesis halpha0 : forall p, 0 <= alpha p.
Hypothesis halpha : forall p z, (p <= n)%N -> Z z ->
  ZNG p (J V G p z) <= alpha p.
Hypothesis hHpsi : is_holder_bound (K : set T) (psi : T -> TP) delta Hpsi.

(** Source for [ho_jet_family_size]: MK2 thm:ho, proof, l. 3005, with
    Federer 3.1.11, p. 219, and 5.2.15, p. 556: on K the map F p w is
    bounded by alpha_p and has the Hölder bound alpha_(p+1) H_psi. *)
Lemma ho_jet_family_size (p : nat) (w : seq 'I_N) :
  (p < n)%N ->
  ho_size_bound hS K t delta (ho_jet_family V G psi p w)
    (alpha p + real_power t delta * (alpha p.+1 * Hpsi)).
Proof.
move=> hp.
have hH0 : 0 <= Hpsi := hHpsi.1.
have hbound (u : ZG p) :
    `|evG p (args p w) u| <= ZNG p u.
  have hB := multilinear_operator_bound
    (continuous_multilinear_norm_laws (hZG p) u) (args p w).
  apply: le_trans hB _; rewrite -[X in _ <= X]mulr1.
  apply: ler_wpM2l; last exact: ho_jet_arguments_prod.
  exact: (real_seminorm_nonnegative
    (continuous_multilinear_norm_is_norm GS (hZG p)).1 u).
exists (alpha p), (alpha p.+1 * Hpsi); split=> //; split; last split=> //.
  move=> x hx; rewrite scalar_inner_normE /ho_jet_family.
  apply: le_trans (hbound _) _.
  exact: halpha (ltnW hp) (hKZ hx).
split; first by rewrite mulr_ge0.
move=> x y hx hy; rewrite !inner_metric_distanceE scalar_inner_normE.
rewrite /ho_jet_family.
have -> : evG p (args p w) (J V G p (psi x)) -
    evG p (args p w) (J V G p (psi y)) =
  evG p (args p w) (J V G p (psi x) - J V G p (psi y)).
  by rewrite -[RHS]hom_as_linearE linearB.
apply: le_trans (hbound _) _.
have hL := @regularity_jet_lipschitz R P R^o NP NS GP GS V G Z n p
  (alpha p.+1) hG hp hZV hZ (halpha0 _) (fun z hz => halpha hp hz)
  (psi x) (psi y) (hKZ hx) (hKZ hy).
apply: le_trans hL _; rewrite -mulrA; apply: ler_wpM2l=> //.
have := hHpsi.2 x y hx hy; rewrite inner_metric_distanceE.
by [].
Qed.

Hypothesis hc : forall l z, inner_norm hS (c l z) <= NP z.
Hypothesis ht : 0 < t.
Hypothesis hKU : K `<=` U.
Hypothesis hU : forall y, U y -> norm_domain_interior NX U y.
Variables (J0 : nat) (Bpsi : R).
Hypothesis hB0 : 0 <= Bpsi.
Hypothesis hDpsi : forall i : 'I_m,
  ho_order_bound hP U K t delta J0 (Dpsi U psi [:: i]) (Bpsi / t).

Local Notation S :=
  (fun p => alpha p + real_power t delta * (alpha p.+1 * Hpsi)).

(** Source for [ho_order_bound_chain_partials]: MK2 thm:ho, proof,
    ll. 2995–3020, with Federer 3.1.11, pp. 219–223: the chain estimate
    of [ho_order_bound_chain] for F p w, with order bounds of the
    partials D_i psi in place of an order bound of psi. *)
Theorem ho_order_bound_chain_partials (j p : nat) (w : seq 'I_N) :
  (j <= J0.+1)%N -> (j + p < n)%N ->
  ho_order_bound hS U K t delta j (ho_jet_family V G psi p w)
    (ho_chain_bound S N Bpsi j p).
Proof.
have hS0 p' : (p' <= n.-1)%N -> 0 <= S p'.
  move=> _; apply: addr_ge0=> //; apply: mulr_ge0.
    exact: real_power_nonnegative.
  by apply: mulr_ge0=> //; exact: hHpsi.1.
elim: j p w=> [|j ih] p w hjJ hjp.
  split; first exact: ho_jet_family_size.
  by apply: ho_jet_family_class; rewrite ?addn0 // ltnW.
rewrite ho_chain_boundS.
have hp : (p < n)%N by apply: leq_ltn_trans hjp; rewrite leq_addl.
have hjp' : (j + p.+1 < n)%N by rewrite addnS -addSn.
have hC0 : 0 <= ho_chain_bound S N Bpsi j p.+1.
  apply: (@ho_chain_bound_nonneg _ _ _ _ n.-1)=> //.
  by rewrite -ltnS prednK // (leq_ltn_trans (leq0n _) hjp').
split.
  apply: ho_size_bound_le (ho_jet_family_size w hp) _.
  by rewrite lerDl !mulr_ge0 // exprn_ge0.
split; first by apply: ho_jet_family_class; rewrite ?addn1.
move=> i.
have hjJ' : (j <= J0)%N by rewrite -ltnS.
have hDij := ho_order_bound_lower_le hjJ' (hDpsi i).
have hcD l : ho_order_bound hS U K t delta j
    (fun x => c l (Dpsi U psi [:: i] x)) (1 * (Bpsi / t)).
  apply: ho_order_bound_hom ht hKU ler01 _ hDij=> z.
  by rewrite mul1r; exact: hc.
have hterm l : ho_order_bound hS U K t delta j
    (fun x => c l (Dpsi U psi [:: i] x) *:
      ho_jet_family V G psi p.+1 (rcons w l) x)
    (2 ^+ j * (1 * (Bpsi / t)) * ho_chain_bound S N Bpsi j p.+1).
  exact: ho_order_bound_product ht hKU hU (hcD l)
    (ih _ _ (ltnW hjJ) hjp').
have hsum := ho_order_bound_sum (index_enum 'I_N) ht hKU hU hterm.
apply: ho_order_bound_agree hKU _ (ho_order_bound_le ht hsum _).
  by move=> x hx; rewrite ho_jet_family_partial.
rewrite big_const_ord iter_addr_0.
rewrite -[_ *+ N]mulr_natl.
have -> : N%:R * (2 ^+ j * (1 * (Bpsi / t)) *
    ho_chain_bound S N Bpsi j p.+1) =
  N%:R * 2 ^+ j * Bpsi * ho_chain_bound S N Bpsi j p.+1 / t.
  by field; rewrite gt_eqF.
apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
by rewrite lerDr hS0 // -ltnS prednK // (leq_ltn_trans (leq0n _) hp).
Qed.

(** Source for [ho_jet_family_order_bound]: MK2 thm:ho, proof,
    eq:ho:AO, l. 3020: F p w has the order-j bound
    Smax (1 + N 2^j B)^j, where Smax bounds
    alpha_p' + t^delta alpha_(p'+1) H_psi for p' < n. *)
Theorem ho_jet_family_order_bound (Smax : R) (j p : nat) (w : seq 'I_N) :
  (forall p', (p' < n)%N -> S p' <= Smax) ->
  (j <= J0.+1)%N -> (j + p < n)%N ->
  ho_order_bound hS U K t delta j (ho_jet_family V G psi p w)
    (Smax * (1 + N%:R * 2 ^+ j * Bpsi) ^+ j).
Proof.
move=> hSm hjJ hjp.
have hn : (0 < n)%N := leq_ltn_trans (leq0n _) hjp.
apply: ho_order_bound_le ht (ho_order_bound_chain_partials w hjJ hjp) _.
apply: (@ho_chain_bound_closed_le _ _ _ _ _ n.-1)=> //; last first.
  by rewrite -ltnS prednK.
move=> p' hp'; have hp'n : (p' < n)%N by rewrite -(prednK hn) ltnS.
rewrite hSm // andbT; apply: addr_ge0=> //; apply: mulr_ge0.
  exact: real_power_nonnegative.
by apply: mulr_ge0=> //; exact: hHpsi.1.
Qed.
End HoOrderJet.
