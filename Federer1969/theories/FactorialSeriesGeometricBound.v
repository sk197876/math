(** Federer (1969), 5.4.11, p. 633. A geometric majorant for the
    factorial series on each bounded ball. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [factorial_series_geometric_bound]:
    5.4.11, p. 633. The opening factorial series for exp. This supporting
    bound majorises the scalar terms on each bounded ball by a geometric
    sequence. *)
Lemma factorial_series_geometric_bound (R : realType) (s : R) :
  0 <= s -> exists C : R, 0 <= C /\ forall n,
    s^+n / (n`!)%:R <= (1/2)^+n * C.
Proof.
move=> hs.
pose t := 2*s.
have ht : 0 <= t by rewrite /t mulr_ge0 ?ler0n.
pose J := Num.Def.archi_bound t.
have htJ : t < J%:R := archi_boundP ht.
pose a n := t^+n / (n`!)%:R.
have ha n : 0 <= a n by rewrite /a divr_ge0 ?exprn_ge0 ?ler0n.
have hstep n : (J <= n)%N -> a n.+1 <= a n.
  move=> hn.
  have he : a n.+1 = (t / n.+1%:R) * a n.
    rewrite /a exprS factS natrM invfM.
    by ring.
  have hRatio : t / n.+1%:R <= 1.
    rewrite ler_pdivrMr ?ltr0n // mul1r.
    apply: le_trans (ltW htJ) _.
    by rewrite ler_nat; exact: leq_trans hn (leqnSn n).
  rewrite he.
  by move: (ler_wpM2r (ha n) hRatio); rewrite mul1r.
pose C := \sum_(i < J.+1) a i.
have hC : 0 <= C by rewrite /C sumr_ge0 //.
have hbelow n : (n <= J)%N -> a n <= C.
  move=> h.
  pose i : 'I_J.+1 := Ordinal (leq_ltn_trans h (ltnSn J)).
  change (a i <= C).
  rewrite /C (bigD1 i) //= lerDl.
  by rewrite sumr_ge0 //.
have hbound n : a n <= C.
  elim: n=> [|n ih]; first exact: hbelow.
  case: (leqP n.+1 J)=> hn; first exact (hbelow _ hn).
  exact (le_trans (hstep n hn) ih).
exists C; split; first exact hC.
move=> n.
have hHalf : (1/2:R)^+n * 2^+n = 1.
  rewrite -exprMn.
  have -> : 1/2 * (2:R) = 1 by rewrite div1r (mulVf (lt0r_neq0 (ltr0n R 2))).
  exact: expr1n.
have hCancel : (1/2:R)^+n * a n = s^+n / (n`!)%:R.
  have hProd : (2 * s)^+n = 2^+n * s^+n by rewrite exprMn.
  by rewrite /a /t hProd !mulrA hHalf mul1r.
rewrite -hCancel.
exact (ler_wpM2l (exprn_ge0 n (divr_ge0 ler01 (ler0n R 2))) (hbound n)).
Qed.
