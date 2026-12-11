(** MK2.tex, thm:ho, proof, ll. 2995–3020 (eq:ho:psi-bound, eq:ho:AO),
    with Federer (1969), 3.1.11, pp. 219–223 (chain rule): order
    bounds of compositions with a map psi into an inner product space
    P, in an abstract form.

    A family F p w of real maps (level p, word w of indices of a
    finite family of coordinate functionals c_l of P) is given, with
    base size bounds S p and the chain rule
    D_i (F p w) = sum_l c_l (D_i psi) F (p + 1) (w, l) on U.
    In the application F p w is x |-> D^p G(psi x)(b_w) for a basis
    (b_l) of P with coordinates c_l.

    - [ho_chain_bound]: the recursive bound
      Comp 0 p = S p, Comp (j + 1) p = S p + N 2^j B_psi Comp j (p + 1);
    - [ho_order_bound_chain]: F p w has the order-j bound Comp j p for
      j <= J (the order of the bound B_psi of psi) and j + p <= P0;
    - [ho_chain_bound_closed]: Comp j p <= S_max (1 + N 2^j B_psi)^j. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric HilbertFormCompactness ScalarInnerProduct RealNormUP
  NormDifferentialUP NormRegularity RealPower HolderConstant
  RegularityStatement HoOrderBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [ho_chain_bound]: MK2 thm:ho, proof, l. 3010: the
    recursive bound of the order-j norms of F p w. *)
Fixpoint ho_chain_bound (R : realType) (S : nat -> R) (N : nat) (Bpsi : R)
    (j p : nat) {struct j} : R :=
  match j with
  | 0 => S p
  | j'.+1 => S p + N%:R * 2 ^+ j' * Bpsi * ho_chain_bound S N Bpsi j' p.+1
  end.

(** Source for [ho_chain_boundS]: the recursion of [ho_chain_bound]. *)
Lemma ho_chain_boundS (R : realType) (S : nat -> R) (N : nat) (Bpsi : R)
    (j p : nat) :
  ho_chain_bound S N Bpsi j.+1 p =
    S p + N%:R * 2 ^+ j * Bpsi * ho_chain_bound S N Bpsi j p.+1.
Proof. by []. Qed.

Section HoOrderChain.
Variables (R : realType) (m : nat) (P : lmodType R) (CP : P -> P -> R).
Hypothesis hP : is_inner_product CP.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation hS := (scalar_inner_productP R).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation NP := (inner_norm hP).
Local Notation Ds := (regularity_partial hS).
Local Notation Dpsi := (regularity_partial hP).
Variables (U K : set X) (t delta : R).
Hypothesis ht : 0 < t.
Hypothesis hKU : K `<=` U.
Hypothesis hU : forall y, U y -> norm_domain_interior NX U y.
Variables (N : nat) (c : 'I_N -> Hom P R^o).
Hypothesis hc : forall l z, inner_norm hS (c l z) <= NP z.
Variables (psi : X -> P) (J : nat) (Bpsi : R).
Hypothesis hpsi : ho_order_bound hP U K t delta J psi Bpsi.
Variables (F : nat -> seq 'I_N -> X -> R^o) (S : nat -> R) (P0 : nat).
Hypothesis hF0 : forall p w, (p <= P0)%N -> norm_class (inner_norm_real_norm
  hX) GSi U (F p w) 0.
Hypothesis hF1 : forall p w, (p < P0)%N -> norm_class (inner_norm_real_norm
  hX) GSi U (F p w) 1.
Hypothesis hFS : forall p w, (p <= P0)%N ->
  ho_size_bound hS K t delta (F p w) (S p).
Hypothesis hFD : forall p w (i : 'I_m) x, (p < P0)%N -> U x ->
  Ds U (F p w) [:: i] x =
    \sum_(l < N) c l (Dpsi U psi [:: i] x) *: F p.+1 (rcons w l) x.

Let hS0 p : (p <= P0)%N -> 0 <= S p.
Proof. by move=> hp; exact: ho_size_bound_ge0 (hFS [::] hp). Qed.

Let hB0 : 0 <= Bpsi.
Proof. exact: ho_order_bound_ge0 hpsi. Qed.

(** Source for [ho_chain_bound_ge0]: the recursive bound is
    nonnegative. *)
Lemma ho_chain_bound_ge0 j p :
  (j + p <= P0)%N -> 0 <= ho_chain_bound S N Bpsi j p.
Proof.
elim: j p=> [|j ih] p hjp /=; first exact: hS0.
have hp : (p <= P0)%N by apply: leq_trans hjp; rewrite leq_addl.
have hjp' : (j + p.+1 <= P0)%N by rewrite addnS -addSn.
by rewrite addr_ge0 ?hS0 // !mulr_ge0 ?exprn_ge0 // ih.
Qed.

(** Source for [ho_order_bound_chain]: MK2 thm:ho, proof, ll. 2995–3020,
    with Federer 3.1.11, pp. 219–223: F p w has the order-j bound
    Comp j p whenever j <= J and j + p <= P0. *)
Theorem ho_order_bound_chain j p w :
  (j <= J)%N -> (j + p <= P0)%N ->
  ho_order_bound hS U K t delta j (F p w) (ho_chain_bound S N Bpsi j p).
Proof.
elim: j p w=> [|j ih] p w hjJ hjp.
  by split; [exact: hFS|exact: hF0].
rewrite ho_chain_boundS.
have hp : (p < P0)%N by apply: leq_trans hjp; rewrite addSn ltnS leq_addl.
have hjp' : (j + p.+1 <= P0)%N by rewrite addnS -addSn.
have hC0 := ho_chain_bound_ge0 hjp'.
split.
  apply: ho_size_bound_le (hFS w (ltnW hp)) _.
  by rewrite lerDl !mulr_ge0 // exprn_ge0.
split; first exact: hF1.
move=> i.
have hpsi1 : ho_order_bound hP U K t delta j.+1 psi Bpsi.
  exact: ho_order_bound_lower_le hjJ hpsi.
have hDpsi := ho_order_bound_partial i hpsi1.
have hcD l : ho_order_bound hS U K t delta j
    (fun x => c l (Dpsi U psi [:: i] x)) (1 * (Bpsi / t)).
  apply: ho_order_bound_hom ht hKU ler01 _ hDpsi=> z.
  by rewrite mul1r; exact: hc.
have hterm l : ho_order_bound hS U K t delta j
    (fun x => c l (Dpsi U psi [:: i] x) *: F p.+1 (rcons w l) x)
    (2 ^+ j * (1 * (Bpsi / t)) * ho_chain_bound S N Bpsi j p.+1).
  exact: ho_order_bound_product ht hKU hU (hcD l) (ih _ _ (ltnW hjJ) hjp').
have hsum := ho_order_bound_sum (index_enum 'I_N) ht hKU hU hterm.
apply: ho_order_bound_agree hKU _ (ho_order_bound_le ht hsum _).
  by move=> x hx; rewrite hFD.
rewrite big_const_ord iter_addr_0.
rewrite -[_ *+ N]mulr_natl.
have -> : N%:R * (2 ^+ j * (1 * (Bpsi / t)) *
    ho_chain_bound S N Bpsi j p.+1) =
  N%:R * 2 ^+ j * Bpsi * ho_chain_bound S N Bpsi j p.+1 / t.
  by field; rewrite gt_eqF.
apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
by rewrite lerDr hS0 // ltnW.
Qed.

(** Source for [ho_chain_bound_closed]: MK2 thm:ho, proof, l. 3020:
    if S p <= Smax for p <= P0, then
    Comp j p <= Smax (1 + N 2^j B_psi)^j. *)
Lemma ho_chain_bound_closed (Smax : R) j p :
  (forall p', (p' <= P0)%N -> S p' <= Smax) -> (j + p <= P0)%N ->
  ho_chain_bound S N Bpsi j p <= Smax * (1 + N%:R * 2 ^+ j * Bpsi) ^+ j.
Proof.
move=> hSm; elim: j p=> [|j ih] p hjp.
  by rewrite expr0 mulr1; exact: hSm.
rewrite ho_chain_boundS.
have hp : (p <= P0)%N by apply: leq_trans hjp; rewrite leq_addl.
have hjp' : (j + p.+1 <= P0)%N by rewrite addnS -addSn.
have hSm0 : 0 <= Smax := le_trans (hS0 hp) (hSm p hp).
have h1 := ih _ hjp'.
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
  apply: lerD; first exact: hSm.
  by apply: ler_wpM2l=> //; apply: le_trans h1 _; exact: ler_wpM2l.
rewrite exprS -/Y.
have e : Smax * ((1 + 2 * a) * Y) = Smax * Y + 2 * a * (Smax * Y) by ring.
rewrite e; apply: lerD; first by rewrite ler_peMr.
by apply: ler_wpM2r; [rewrite mulr_ge0 // (le_trans ler01 hY1)|
  rewrite ler_peMl // ler1n].
Qed.
End HoOrderChain.
