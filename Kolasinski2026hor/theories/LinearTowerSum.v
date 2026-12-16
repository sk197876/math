(** MK2, Lemma 6.27(g), p. 26. The sum of the weighted estimates. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import FactorialExponentialBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section LinearTowerSum.
Variable R : realType.
Variables n o : nat -> R.
Variables (q : nat) (Gamma a : R).
Local Notation C := (Gamma * (1 + 2 ^+ q * a)).
Local Notation S p := (\sum_(i < p) n i.+1).
Local Notation B p := (n 1%N + \sum_(i < p) o i).

(** Source for [mk2_6_27_tower_sum]: Lemma 6.27(g), p. 26,
    equation (5). Induct on the partial sum of the weighted bounds,
    using the recurrence displayed immediately before that equation. *)
Lemma mk2_6_27_tower_sum :
  0 <= Gamma -> 0 <= a -> 0 <= n 1%N ->
  (forall i, (i < q)%N -> 0 <= o i) ->
  (forall p, (0 < p < q)%N -> n p.+1 <= C * (S p + o p)) ->
  S q <= (1 + C) ^+ q * B q.
Proof.
move=> hGamma ha hN hO hRec.
have hTwo : 0 <= (2 : R) by rewrite ler0n.
have hC : 0 <= C.
  exact: (mulr_ge0 hGamma (addr_ge0 ler01 (mulr_ge0 (exprn_ge0 _ hTwo) ha))).
have hOne : 1 <= 1 + C by rewrite lerDl.
have hPow p : C <= (1 + C) ^+ p.+1.
  apply: le_trans (_ : 1 + C <= _); first by rewrite lerDr.
  elim: p=> [|p ih]; first by rewrite expr1.
  rewrite exprS; apply: le_trans ih _.
  by rewrite -[leLHS]mul1r ler_wpM2r ?exprn_ge0 ?(le_trans ler01 hOne).
have hSum p : (p <= q)%N -> S p <= (1 + C) ^+ p * B p.
  elim: p=> [|p ih] hp.
    by rewrite !big_ord0 expr0 mul1r addr0.
  case: p ih hp=> [|p] ih hp.
    rewrite !big_ord1 expr1.
    have hO0 := hO 0%N hp.
    apply: le_trans (_ : n 1%N + o 0%N <= _).
      have h := lerD (lexx (n 1%N)) hO0.
      by rewrite addr0 in h.
    by rewrite -[leLHS]mul1r ler_wpM2r ?addr_ge0.
  have hpq : (p.+1 <= q)%N := leq_trans (leqnSn _) hp.
  have hOp : 0 <= o p.+1 := hO p.+1 hp.
  have hNext := hRec p.+1 (introT andP (conj (ltn0Sn p) hp)).
  have hSP : S p.+2 = S p.+1 + n p.+2 by rewrite big_ord_recr.
  have hBP : B p.+2 = B p.+1 + o p.+1 by rewrite big_ord_recr addrA.
  rewrite hSP hBP.
  have hStep : S p.+1 + n p.+2 <= (1 + C) * S p.+1 + C * o p.+1.
    have h := lerD (lexx (S p.+1)) hNext.
    rewrite mulrDl mul1r.
    by rewrite mulrDr addrA in h.
  apply: le_trans hStep _.
  have hFirst := ler_wpM2l (le_trans ler01 hOne) (ih hpq).
  have hSecond := ler_wpM2r hOp (hPow p.+1).
  have h := lerD hFirst hSecond.
  rewrite mulrA -exprS -mulrDr in h.
  exact: h.
exact: hSum (leqnn q).
Qed.
End LinearTowerSum.

Section LinearTowerStep.
Variable R : realType.
Variables N A O : nat -> R.
Variables (q : nat) (t Gamma a : R).
Local Notation n p := (t ^+ p.-1 * N p).
Local Notation o p := (t ^+ p * O p).
Local Notation a_ p := (t ^+ p * A p).
Local Notation S p := (\sum_(j < p) n (val j).+1).
Local Notation B p := (N 1%N + \sum_(j < p) o (val j)).

(** Rescale by the common gap of successive radii. The input estimate
    is the interior step with the binomial bound for its flux. *)
Theorem mk2_6_27_tower_weighted_bound :
  0 < t -> 0 <= Gamma -> 0 <= a ->
  (forall p, 0 <= N p) -> (forall p, 0 <= A p) -> (forall p, 0 <= O p) ->
  (forall i, (0 < i < q)%N -> a_ i <= a) ->
  (forall p, (0 < p < q)%N ->
    N p.+1 <= Gamma * (t^-1 * N p + O p +
      \sum_(j < p) ('C(p,j))%:R * (N (val j).+1 * A (p-j)%N))) ->
  S q <= (1 + Gamma * (1 + 2 ^+ q * a)) ^+ q * B q.
Proof.
move=> ht hGamma ha hN hA hO hCoeff hStep.
have hn p : 0 <= n p by exact: mulr_ge0 (exprn_ge0 _ (ltW ht)) (hN p).
have hN1 : n 1%N = N 1%N by rewrite /= expr0 mul1r.
rewrite -hN1.
apply: (@mk2_6_27_tower_sum R (fun p => n p) (fun p => o p) q Gamma a hGamma ha (hn _)).
  move=> i _; exact: mulr_ge0 (exprn_ge0 _ (ltW ht)) (hO i).
move=> p hp.
have /andP [hp0 hpq] := hp.
have hPower : t ^+ p * t^-1 = t ^+ p.-1.
  have e : t ^+ p = t ^+ p.-1 * t by rewrite -exprSr prednK.
  by rewrite e -mulrA mulfV ?mulr1 // gt_eqF.
have hScaled := ler_wpM2l (exprn_ge0 p (ltW ht)) (hStep p hp).

have hProducts (j : 'I_p) :
    t ^+ p * (('C(p,j))%:R * (N (val j).+1 * A (p-j)%N)) =
    ('C(p,j))%:R * (n (val j).+1 * a_ (p-j)%N).
  have e : t ^+ p = t ^+ (val j) * t ^+ (p-j)%N.
    by rewrite -exprD addnC (subnK (ltnW (ltn_ord j))).
  by rewrite e /=; ring.
have hScale :
    t ^+ p * (t^-1 * N p + O p +
      \sum_(j < p) ('C(p,j))%:R * (N (val j).+1 * A (p-j)%N)) =
    n p + o p + \sum_(j < p) ('C(p,j))%:R * (n (val j).+1 * a_ (p-j)%N).
  by rewrite !mulrDr mulrA hPower mulr_sumr (eq_bigr _ (fun j _ => hProducts j)).
rewrite mulrCA hScale in hScaled.
have hPart :
    (\sum_(j < p) ('C(p,j))%:R * (n (val j).+1 * a_ (p-j)%N)) <= (2 ^+ q * a) * S p.
  rewrite mulr_sumr; apply: ler_sum=> j _.
  have hi : (0 < p-j < q)%N.
    rewrite subn_gt0 ltn_ord /=.
    exact: leq_ltn_trans (leq_subr _ _) hpq.
  have hBin : ('C(p,j))%:R <= (2 : R) ^+ q.
    rewrite -natrX ler_nat; apply: leq_trans (binomial_power_two_bound p j) _.
    by rewrite leq_exp2l //; exact: ltnW hpq.
  have hA0 : 0 <= a_ (p-j)%N by exact: mulr_ge0 (exprn_ge0 _ (ltW ht)) (hA _).
  rewrite -[leRHS]mulrA [a * n (val j).+1]mulrC.
  apply: ler_pM; [exact: ler0n | exact: mulr_ge0 (hn _) hA0 | exact: hBin |].
  exact (@ler_wpM2l R (n (val j).+1) (hn _) _ _ (hCoeff (p-j)%N hi)).
have hLast j : n j.+1 <= S j.+1.
  rewrite big_ord_recr lerDr; apply: sumr_ge0=> i _; exact: hn.
have hPrev := hLast p.-1.
rewrite (prednK hp0) in hPrev.
have hSP : 0 <= S p by apply: sumr_ge0=> j _; exact: hn.
have ho : 0 <= o p by exact: mulr_ge0 (exprn_ge0 _ (ltW ht)) (hO _).
have hK : 0 <= 2 ^+ q * a by exact: mulr_ge0 (exprn_ge0 _ (ler0n R 2)) ha.
have hInside : n p + o p +
    \sum_(j < p) ('C(p,j))%:R * (n (val j).+1 * a_ (p-j)%N) <=
    (1 + 2 ^+ q * a) * (S p + o p).
  apply: le_trans (lerD (lerD hPrev (lexx (o p))) hPart) _.
  have e : (1 + 2 ^+ q * a) * (S p + o p) =
      (S p + o p) + (2 ^+ q * a) * S p + (2 ^+ q * a) * o p by ring.
  by rewrite e lerDl mulr_ge0.
have hFinal := @ler_wpM2l R Gamma hGamma _ _ hInside.
rewrite mulrA in hFinal.
exact: le_trans hScaled hFinal.
Qed.
End LinearTowerStep.
