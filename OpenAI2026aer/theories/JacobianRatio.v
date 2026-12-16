(** OpenAI (2026), Lemma 2.3(1)–(2), blueprint lt:jacobian.
    Estimates for the quotient of the two determinants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section JacobianRatio.
Variable R : realType.

(** Source for [aer_jacobian_ratio]: blueprint lt:jacobian,
    item:lt:jac:formula and item:lt:jac:signed. In the signed
    estimate only the error in the denominator carries the
    factor K. *)
Theorem aer_jacobian_ratio (K d s e f E : R) :
  0 < K -> K^-1 <= d -> 0 <= s <= 1 ->
  1-s <= e -> 2*(1-s) - e <= f -> `|d-1| <= E ->
  [ /\ 0 <= s/d <= K,
    `|s/d-1| <= K * (e+E) &
    2*(1-s/d)-e <= f + 2*K*E ].
Proof.
move=> K0 lower /andP [s0 s1] tilt signed error.
have d0 : 0 < d by apply: lt_le_trans lower; rewrite invr_gt0.
have reciprocal : d^-1 <= K by rewrite -div1r ler_pdivrMr // mulrC -ler_pdivrMr // div1r.
have inv0 : 0 <= d^-1 by rewrite invr_ge0 ltW.
have high : s/d <= K.
  rewrite -[K in X in _ <= X]mul1r; exact: ler_pM s0 inv0 s1 reciprocal.
have low : 0 <= s/d := mulr_ge0 s0 inv0.
have difference : s/d - s = s/d * -(d-1).
  by rewrite mulrN mulrBr divfK ?(lt0r_neq0 d0) // mulr1 opprB.
have near : `|s/d - s| <= K * E.
  rewrite difference normrM normrN (ger0_norm low).
  exact: ler_pM low (normr_ge0 _) high error.
split; first by apply/andP; split.
- have de : `|s-d| <= e+E.
    rewrite (_ : s-d = -(1-s) + -(d-1)); last by ring.
    apply: (le_trans (ler_normD _ _)).
    have l : 0 <= 1-s by rewrite subr_ge0.
    by rewrite !normrN (ger0_norm l); exact: lerD tilt error.
  have eqn : s/d - 1 = d^-1 * (s-d).
    by rewrite [in RHS]mulrC mulrBl divff ?(lt0r_neq0 d0).
  rewrite eqn normrM (ger0_norm inv0).
  exact: ler_pM inv0 (normr_ge0 _) reciprocal de.
move: near; rewrite ler_norml=> /andP [l _]; by lra.
Qed.
(** Source for [aer_jacobian_uniform_errors]: blueprint lt:jacobian,
    item:lt:jac:formula and item:lt:jac:signed. In the flat case
    h, X and the weight l all vanish. In the curved case the weight
    bounds both twice h z and the square of z. *)
Lemma aer_jacobian_uniform_errors (K e f h z X k l : R) :
  0 <= K -> 0 <= e -> f <= e^+2 ->
  0 <= X <= k -> 0 <= l -> 2*h*z <= l -> X^+2*z^+2 <= k^+2 * l ->
  K*(e+(h*z+K*(X^+2*z^+2))) <= K*(1+K*k^+2)*(e+l) /\
  f+2*K*(h*z+K*(X^+2*z^+2)) <= e^+2 + (K+2*K^+2*k^+2)*(z^+2+h^+2).
Proof.
move=> K0 e0 sq /andP [X0 Xk] l0 hz Xz.
split.
- rewrite -(mulrA K (1+K*k^+2)) ler_wpM2l //.
  have extra := mulr_ge0 (mulr_ge0 K0 (sqr_ge0 k)) e0.
  have x := ler_wpM2l K0 Xz.
  by lra.
have young := sqr_ge0 (h-z).
have cmp : X^+2*z^+2 <= k^+2*(z^+2+h^+2).
  apply: ler_pM (sqr_ge0 X) (sqr_ge0 z) _ _.
  - by rewrite (ler_sqr X0 (le_trans X0 Xk)).
  by rewrite lerDl sqr_ge0.
have split1 : 2*K*(h*z) <= K*(z^+2+h^+2).
  rewrite -mulrA mulrCA ler_wpM2l //; by lra.
have split2 := ler_wpM2l (mulr_ge0 (ler0n R 2) (sqr_ge0 K)) cmp.
by lra.
Qed.
End JacobianRatio.
