(** MK2.tex, thm:ho (est), ll. 2836–2845 and 3040–3050: the
    arithmetic of the constants of the quantitative theorem.

    - [ho_gamma_ge0], [ho_gamma_le]: Gamma_p of [ho_gamma] is
      nonnegative and increasing in Delta, Lambda and E.
    - [ho_gamma_step]: Gamma_p = Delta (Lambda (1 + Gamma_(p-1)))^((p+1)^2)
      for p >= 2.
    - [ho_gamma_absorb]: F + C (Lambda (1 + F))^((p+1)^2) is at most
      Gamma_p with Delta >= 1 + C, F <= Gamma_(p-1) and Lambda >= 1.
    - [ho_lambda_ge_one], [ho_lambda_le]: Lambda >= 1, and Lambda
      increases with q; [ho_lambda_zero_ge1], [ho_lambda_zero_le].
    - [ho_radius_gt0], [ho_radius_half], [ho_radius_le], [ho_radius_lt]:
      rho/2 < rho_p <= rho and rho_(p+1) < rho_p. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import HoStatement HoQ2Setup.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HoTheoremArith.
Variable R : realType.
Local Notation gamma := (@ho_gamma R).

(** Source for [ho_gamma_step]: MK2 thm:ho (est), l. 2838: the
    recursion of Gamma_p for p >= 2. *)
Lemma ho_gamma_step (Delta Lambda E : R) (p : nat) :
  gamma Delta Lambda E p.+2 =
    Delta * (Lambda * (1 + gamma Delta Lambda E p.+1)) ^+ (p.+3 ^ 2).
Proof. by []. Qed.

(** Source for [ho_gamma_ge0]: MK2 thm:ho (est), l. 2836: Gamma_p >= 0
    for nonnegative Delta, Lambda and E. *)
Lemma ho_gamma_ge0 (Delta Lambda E : R) (p : nat) :
  0 <= Delta -> 0 <= Lambda -> 0 <= E -> 0 <= gamma Delta Lambda E p.
Proof.
move=> hD hL hE; elim: p=> [|[|p] ih] //=.
by rewrite mulr_ge0 // exprn_ge0 // mulr_ge0 // addr_ge0.
Qed.

(** Source for [ho_gamma_le]: MK2 thm:ho (est), l. 2836: Gamma_p
    increases with Delta, Lambda and E. *)
Lemma ho_gamma_le (D1 D2 L1 L2 E1 E2 : R) (p : nat) :
  0 <= D1 -> D1 <= D2 -> 0 <= L1 -> L1 <= L2 -> 0 <= E1 -> E1 <= E2 ->
  gamma D1 L1 E1 p <= gamma D2 L2 E2 p.
Proof.
move=> hD1 hD hL1 hL hE1 hE.
elim: p=> [|[|p] ih] //=.
have hg1 := ho_gamma_ge0 p.+1 hD1 hL1 hE1.
have hL2 : 0 <= L2 by exact: le_trans hL.
have hg2 : 0 <= gamma D2 L2 E2 p.+1 by exact: le_trans ih.
have hx : 0 <= L1 * (1 + gamma D1 L1 E1 p.+1).
  by apply: mulr_ge0=> //; apply: addr_ge0.
have hy : 0 <= L2 * (1 + gamma D2 L2 E2 p.+1).
  by apply: mulr_ge0=> //; apply: addr_ge0.
apply: ler_pM=> //; first exact: exprn_ge0.
apply: lerXn2r; rewrite ?nnegrE //.
by apply: ler_pM=> //; [apply: addr_ge0|rewrite lerD2l].
Qed.

(** Source for [ho_gamma_absorb]: MK2 thm:ho proof, ll. 3040–3050: with
    Pi = Lambda (1 + Gamma_(p-1)) >= 1, a bound F + C Pi'^((p+1)^2) with
    F <= Gamma_(p-1) and Pi' = Lambda (1 + F) is at most Gamma_p as soon
    as Delta >= 1 + C. *)
Lemma ho_gamma_absorb (Delta Lambda E F C : R) (p : nat) :
  1 <= Lambda -> 0 <= E -> 0 <= F -> 0 <= C -> 1 + C <= Delta ->
  F <= gamma Delta Lambda E p.+1 ->
  F + C * (Lambda * (1 + F)) ^+ (p.+3 ^ 2) <=
    gamma Delta Lambda E p.+2.
Proof.
move=> hL hE hF hC hD hFG.
have hD0 : 0 <= Delta by apply: le_trans hD; rewrite addr_ge0.
have hL0 : 0 <= Lambda by apply: le_trans hL.
set G := gamma Delta Lambda E p.+1.
have hG : 0 <= G by exact: ho_gamma_ge0.
set Pi := Lambda * (1 + G).
have hPi1 : 1 <= Pi.
  apply: (le_trans hL); rewrite /Pi -{1}[Lambda]mulr1.
  by apply: ler_wpM2l=> //; rewrite lerDl.
have hPi0 : 0 <= Pi by apply: le_trans hPi1.
have hPF : Lambda * (1 + F) <= Pi.
  by apply: ler_wpM2l=> //; rewrite lerD2l.
have hFPi : F <= Pi ^+ (p.+3 ^ 2).
  apply: le_trans hFG _; apply: le_trans (_ : G <= Pi) _.
    rewrite /Pi -[X in X <= _]mul1r; apply: ler_pM=> //.
    by rewrite lerDr.
  rewrite -[X in X <= _]expr1; apply: (ler_weXn2l hPi1).
  by rewrite expn_gt0.
rewrite ho_gamma_step -/G -/Pi.
apply: le_trans (_ : Pi ^+ (p.+3 ^ 2) + C * Pi ^+ (p.+3 ^ 2) <= _).
  apply: lerD=> //; apply: ler_wpM2l=> //.
  apply: lerXn2r; rewrite ?nnegrE //.
  by apply: mulr_ge0=> //; rewrite addr_ge0.
rewrite -[X in X + _]mul1r -mulrDl.
by apply: ler_wpM2r=> //; rewrite exprn_ge0.
Qed.

(** Source for [ho_bigmax_le_bound]: a bound c >= 1 of F j, j < n, bounds
    max{1, F 0, ..., F (n-1)}. *)
Lemma ho_bigmax_le_bound (F : nat -> R) (n : nat) (c : R) :
  1 <= c -> (forall j, (j < n)%N -> F j <= c) ->
  \big[Num.max/1]_(j < n) F j <= c.
Proof.
elim: n F=> [|n ih] F h1 hF; first by rewrite big_ord0.
rewrite big_ord_recl ge_max hF //=.
have -> : \big[Num.max/1]_(i < n) F (lift ord0 i) =
    \big[Num.max/1]_(i < n) F i.+1.
  by apply: eq_bigr=> i _; rewrite lift0.
by apply: (ih (fun j => F j.+1))=> // j hj; apply: hF.
Qed.

(** Source for [ho_big_max_le]: the maximum over 'I_q.+2 is at most the
    maximum over 'I_q'.+2 for q <= q'. *)
Lemma ho_big_max_le (alpha : nat -> R) (q q' : nat) :
  (q <= q')%N ->
  \big[Num.max/1]_(p < q.+2) alpha p <= \big[Num.max/1]_(p < q'.+2) alpha p.
Proof.
move=> hq; apply: (@ho_bigmax_le_bound alpha q.+2); first exact: ho_bigmax_ge1.
by move=> j hj; apply: ho_bigmax_ge; apply: leq_trans hj _.
Qed.

(** Source for [ho_lambda_le]: MK2 thm:ho, l. 2807: Lambda increases
    with q. *)
Lemma ho_lambda_le (rho : R) (alpha : nat -> R) (q q' : nat) :
  (q <= q')%N -> ho_lambda rho alpha q <= ho_lambda rho alpha q'.
Proof.
move=> hq; rewrite /ho_lambda; apply: ler_wpM2l.
  by apply: le_trans (_ : 1 <= _); rewrite ?le_max ?lexx.
exact: ho_big_max_le.
Qed.

(** Source for [ho_lambda_zero_shift]: MK2 thm:ho (homog), l. 2849:
    Lambda_0 as a maximum over 'I_q. *)
Lemma ho_lambda_zero_shift (alpha : nat -> R) (q : nat) :
  ho_lambda_zero alpha q = \big[Num.max/1]_(j < q) alpha j.+2.
Proof.
rewrite /ho_lambda_zero -{1}[2%N]add0n big_addn subnS subn1 /=.
by rewrite big_mkord; apply: eq_bigr=> j _; rewrite addn2.
Qed.

(** Source for [ho_lambda_zero_ge1]: MK2 thm:ho (homog), l. 2849:
    Lambda_0 >= 1. *)
Lemma ho_lambda_zero_ge1 (alpha : nat -> R) (q : nat) :
  1 <= ho_lambda_zero alpha q.
Proof.
by rewrite ho_lambda_zero_shift; exact: (ho_bigmax_ge1 (fun j => alpha j.+2)).
Qed.

(** Source for [ho_lambda_zero_le]: MK2 thm:ho (homog), l. 2849:
    Lambda_0 increases with q. *)
Lemma ho_lambda_zero_le (alpha : nat -> R) (q q' : nat) :
  (q <= q')%N -> ho_lambda_zero alpha q <= ho_lambda_zero alpha q'.
Proof.
move=> hq; rewrite !ho_lambda_zero_shift.
apply: (@ho_bigmax_le_bound (fun j => alpha j.+2) q).
  exact: (ho_bigmax_ge1 (fun j => alpha j.+2)).
move=> j hj; apply: (ho_bigmax_ge (fun i => alpha i.+2)).
exact: leq_trans hj hq.
Qed.

(** Source for [ho_lambda_zero_alpha]: MK2 thm:ho (homog), l. 2849:
    alpha_p <= Lambda_0 for 2 <= p <= q + 1. *)
Lemma ho_lambda_zero_alpha (alpha : nat -> R) (q p : nat) :
  (2 <= p <= q.+1)%N -> alpha p <= ho_lambda_zero alpha q.
Proof.
case: p=> [|[|p]] //= hp; rewrite ho_lambda_zero_shift.
exact: (ho_bigmax_ge (fun i => alpha i.+2)).
Qed.

(** Source for [ho_radius_gt0]: MK2 thm:ho, l. 2809: rho_p > 0. *)
Lemma ho_radius_gt0 (rho : R) (p : nat) : 0 < rho -> 0 < ho_radius rho p.
Proof.
by move=> hr; rewrite /ho_radius mulr_gt0 // addr_gt0 // invr_gt0
  ?exprn_gt0.
Qed.

(** Source for [ho_radius_half]: MK2 thm:ho (est), l. 2842:
    rho/2 < rho_p. *)
Lemma ho_radius_half (rho : R) (p : nat) : 0 < rho -> rho / 2 < ho_radius rho p.
Proof.
by move=> hr; rewrite /ho_radius mulrDr ltrDl mulr_gt0 // ?invr_gt0
  ?exprn_gt0.
Qed.

(** Source for [ho_radius_lt]: MK2 thm:ho, l. 2809: rho_(p+1) < rho_p. *)
Lemma ho_radius_lt (rho : R) (p : nat) :
  0 < rho -> ho_radius rho p.+1 < ho_radius rho p.
Proof.
move=> hr; rewrite /ho_radius ltr_pM2l // ltrD2l exprS invfM.
have h2 : (0 : R) < 2 ^+ p by rewrite exprn_gt0.
rewrite -[X in _ < X]mul1r ltr_pM2r ?invr_gt0 //.
by rewrite invf_lt1 // ltr1n.
Qed.

(** Source for [ho_radius_le]: MK2 thm:ho, l. 2809: rho_p <= rho for
    p >= 1. *)
Lemma ho_radius_le (rho : R) (p : nat) :
  0 < rho -> (1 <= p)%N -> ho_radius rho p <= rho.
Proof.
move=> hr; case: p=> // p _; rewrite /ho_radius.
rewrite -[X in _ <= X]mulr1 ler_pM2l //.
have h : ((2 : R) ^+ p.+1)^-1 <= 2^-1.
  rewrite exprS invfM -[X in _ <= X]mulr1 ler_pM2l ?invr_gt0 //.
  rewrite invf_le1 ?exprn_gt0 //; apply: exprn_ege1.
  by rewrite ler1n.
move: h; set y := ((2 : R) ^+ p.+1)^-1; move=> h; lra.
Qed.
End HoTheoremArith.
