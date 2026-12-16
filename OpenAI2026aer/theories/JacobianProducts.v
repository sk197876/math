(** OpenAI (2026), Lemma 2.3(1)–(2), blueprint lt:new-shape and
    lt:jacobian. The products include all the horizontal eigenvalues. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section JacobianProducts.
Variable R : realType.

(** Source for [aer_shape_product]: blueprint lt:new-shape,
    eq:lt:sh:det. Adjoining one eigenvalue adds the product of
    that eigenvalue and the preceding first order error to the
    remainder, up to sign. *)
Lemma aer_shape_product (m : nat) (a : 'I_m -> R) (t : R) :
  0 <= t -> 2*t <= 1 -> (forall i, `|a i| <= t) ->
  [ /\ (2^+m)^-1 <= \prod_i (1-a i) <= 2^+m,
    `|(\prod_i (1-a i)) - 1| <= 2^+m * t &
    `|(\prod_i (1-a i)) - 1 + \sum_i a i| <= 2^+m * t^+2 ].
Proof.
move=> t0 small; elim: m a=> [|m ih] a ha.
  rewrite !big_ord0 expr0 invr1 !mul1r subrr addr0 normr0 lexx.
  by split=> //; exact: sqr_ge0.
rewrite !big_ord_recr /= exprS invfM.
pose p := \prod_(i < m) (1-a (widen_ord (leqnSn m) i)).
pose q := \sum_(i < m) a (widen_ord (leqnSn m) i).
pose x := a ord_max.
have [/andP [pl ph] first second] := ih (fun i => a (widen_ord (leqnSn m) i))
  (fun i => ha (widen_ord (leqnSn m) i)).
have pow0 : (0:R) <= (2^+m)^-1 by rewrite invr_ge0 exprn_ge0 // ler0n.
have half0 : (0:R) <= 2^-1 by rewrite invr_ge0 ler0n.
have p0 : 0 <= p := le_trans pow0 pl.
have hx : `|x| <= t := ha ord_max.
have /andP [xl xh] : - t <= x <= t by rewrite -ler_norml.
have low : (2:R)^-1 <= 1-x by lra.
have high : 1-x <= 2 by lra.
have h1 : `|p * (1-x) - 1| <= 2 * 2^+m * t.
  rewrite (_ : p * (1-x) - 1 = p - 1 - p*x); last by ring.
  apply: (le_trans (ler_normD _ _)).
  rewrite normrN normrM (ger0_norm p0) -mulrA [2 * _]mulrC mulr_natr mulr2n.
  exact: lerD first (ler_pM p0 (normr_ge0 x) ph hx).
split=> //.
- apply/andP; split.
  + rewrite mulrC; exact: ler_pM pow0 half0 pl low.
  have x0 : 0 <= 1-x by lra.
  rewrite [2 * _]mulrC; exact: ler_pM p0 x0 ph high.
change (`|p * (1-x) - 1 + (q + x)| <= 2 * 2^+m * t^+2).
rewrite (_ : p * (1-x) - 1 + (q+x) = p-1+q-(p-1)*x); last by ring.
apply: (le_trans (ler_normD _ _)).
rewrite normrN normrM -mulrA [2 * _]mulrC mulr_natr mulr2n.
apply: lerD second _.
by rewrite expr2 mulrA; exact: ler_pM (normr_ge0 _) (normr_ge0 _) first hx.
Qed.
(** Source for [aer_tilt_root]: blueprint lt:jacobian,
    item:lt:jac:signed. The sign of the remainder holds on the
    closed interval, including the value one. *)
Lemma aer_tilt_root (b : R) :
  0 <= b <= 1 ->
  0 <= Num.sqrt (1-b) <= 1 /\
  2*(1-Num.sqrt (1-b)) - b <= b^+2.
Proof.
move=> /andP [b0 b1].
pose s := Num.sqrt (1-b).
have s0 : 0 <= s := sqrtr_ge0 _.
have ss : s^+2 = 1-b by rewrite /s sqr_sqrtr // subr_ge0.
have s1 : s <= 1 by rewrite -(ler_sqr s0 ler01) ss expr1n; lra.
split; first by apply/andP; split.
have hb : b = 1-s^+2 by rewrite ss subKr.
change (2*(1-s)-b <= b^+2).
rewrite hb -subr_ge0.
rewrite (_ : (1-s^+2)^+2 - (2*(1-s)-(1-s^+2)) =
  s * (1-s)^+2 * (s+2)); last by ring.
exact: mulr_ge0 (mulr_ge0 s0 (sqr_ge0 _)) (addr_ge0 s0 (ler0n _ _)).
Qed.

(** Source for [aer_tilt_product]: blueprint lt:jacobian,
    eq:lt:jac:product and item:lt:jac:signed. Multiply the
    square roots and add their deficits from one. *)
Theorem aer_tilt_product (m : nat) (b : 'I_m -> R) :
  (forall i, 0 <= b i <= 1) ->
  [ /\ 0 <= \prod_i (1-b i) <= 1,
    1-Num.sqrt (\prod_i (1-b i)) <= 1-(\prod_i (1-b i)),
    1-(\prod_i (1-b i)) <= \sum_i b i &
    2*(1-Num.sqrt (\prod_i (1-b i))) - \sum_i b i <= \sum_i (b i)^+2 ].
Proof.
elim: m b=> [|m ih] b hb.
  by rewrite !big_ord0 sqrtr1; split; try apply/andP; try split; lra.
rewrite !big_ord_recr /=.
pose p := \prod_(i < m) (1-b (widen_ord (leqnSn m) i)).
pose q := \sum_(i < m) b (widen_ord (leqnSn m) i).
pose x := b ord_max.
have [/andP [p0 p1] root first second] :=
  ih (fun i => b (widen_ord (leqnSn m) i)) (fun i => hb _).
have hx : 0 <= x <= 1 := hb ord_max.
have [/andP [s0 s1] bound] := aer_tilt_root hx.
have /andP [x0 x1] := hx.
have tp0 : 0 <= Num.sqrt p := sqrtr_ge0 _.
have tp1 : Num.sqrt p <= 1 by rewrite -[1]sqrtr1 ler_wsqrtr.
have lower : 0 <= p * (1-x) by rewrite mulr_ge0 // subr_ge0.
have upper : p * (1-x) <= 1.
  apply: le_trans p1; by rewrite -[X in _ <= X]mulr1 ler_wpM2l // lerBlDr lerDl.
rewrite -/p -/x -/q in p0 p1 first second root *.
rewrite (@sqrtrM R _ _ p0).
split; first by apply/andP; split.
- have lx : 1-x <= Num.sqrt (1-x).
    have sq : Num.sqrt (1-x)^+2 = 1-x by rewrite sqr_sqrtr // subr_ge0.
    by nra.
  rewrite lerD2l lerN2; apply: ler_pM p0 _ _ lx; first by rewrite subr_ge0.
  by move: root; rewrite lerD2l lerN2.
- by nra.
have d1 : 0 <= 1-Num.sqrt p by rewrite subr_ge0.
have d2 : 0 <= 1-Num.sqrt (1-x) by rewrite subr_ge0.
have error := mulr_ge0 d1 d2.
by nra.
Qed.
End JacobianProducts.
