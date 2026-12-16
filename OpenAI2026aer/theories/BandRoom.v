(** OpenAI (2026), Lemma 5.5. Room between two prescribed bands
    in the parameter of the iterated exponential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower RealPowerNaturalHausdorff.
From OpenAI2026aer Require Import SignedExcessRates RateComparison SeparationScale SeparationGrowth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section BandRoom.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).
Local Notation b := (@aer_separation_scale R).

(** Source for [aer_band_square]: blueprint ex:new-band-spacing.
    Multiplication of the last logarithm by eight leaves room for
    the square of the lower endpoint and for the power of order forty. *)
Lemma aer_band_square j (z w : R) :
  402 <= z -> 8*z <= w ->
  [ /\ 4*(X j.+2 z)^+2 < X j.+2 w, (X j.+2 z)^+2 <= X j.+2 (2*z) &
    2*(X j.+2 z)^+3 <= real_power (X j.+2 w) (1/10) ].
Proof.
move=> high zw.
pose x := X j.+2 z.
have large : 402 <= x := le_trans high (aer_iterated_exp_lower j.+2 z).
have xp : 0 <= x by lra.
have upper : X j.+2 (2*z) <= X j.+2 w by rewrite aer_iterated_exp_order; lra.
have sq := @aer_iterated_exp_power R j 2 z (ltac:(by lra)).
have fourth := @aer_iterated_exp_power R j 4 z (ltac:(by lra)).
have forty := @aer_iterated_exp_power R j 40 z (ltac:(by lra)).
split=> //.
- apply: (lt_le_trans _ (le_trans fourth upper)).
  have h : 4 < x^+2 by nra.
  change (is_true (4*x^+2 < x^+(2+2))).
  by rewrite exprD (ltr_pM2r (exprn_gt0 2 (ltac:(by lra) : 0 < x))).
have yp : 0 <= X j.+2 w := le_trans (sqr_ge0 x) (le_trans sq upper).
have low : 2*x^+3 <= x^+4.
  rewrite (exprS x 3).
  exact (ler_wpM2r (exprn_ge0 _ xp) (ltac:(by lra) : 2 <= x)).
apply: (le_trans low).
rewrite div1r -(@real_power_le_root R _ _ 10 (exprn_ge0 4 xp) yp (ltac:(by lra)))
  (real_power_natural_exponent 10 (exprn_ge0 4 xp)) -exprM.
exact (le_trans forty upper).
Qed.

(** Source for [aer_band_gap]: blueprint ex:new-band-spacing.
    The gap also absorbs the fixed coefficient of the logarithm
    of the separation factor. *)
Lemma aer_band_gap (z w : R) :
  402 <= z -> 8*z <= w -> z <= E w - 7*(E (2*z))^+2.
Proof.
move=> hi wide.
have headroom : 8 * E (4*z) <= E w.
  apply: (@aer_iterated_exp_amplify R 0 8 (4*z) w); first by lra.
  - by lra.
  have := real_exponential_tangent laws (w-4*z); lra.
have gt := real_exponential_tangent laws (4*z).
rewrite expr2 -(real_exponential_add laws).
have -> : 2*z+2*z = 4*z by ring.
by lra.
Qed.

(** Source for [aer_band_factor]: blueprint eq:ex:iterated-spacing.
    The input of b lies between a level and its square. This
    includes both a doubled lower endpoint and the initial a_0. *)
Lemma aer_band_factor Q (z w c eps y : R) :
  (0 < Q)%N -> 402 <= z -> 8*z <= w ->
  0 <= c -> c <= z -> 0 < eps -> eps^-1 <= z ->
  X (Q * 2).+2 z <= y -> y <= (X (Q * 2).+2 z)^+2 ->
  E (c*b Q y) <= real_power (X (Q * 2).+2 w) eps.
Proof.
case: Q=> [|Q]; first by [].
move=> qp hi wide cp cz ep ez lo upper.
pose j := (Q * 2)%N.
have depth : (Q.+1 * 2)%N = j.+2 by rewrite mulSn add2n.
rewrite depth in lo upper *.
pose u := E z.
have zu : z <= u := aer_iterated_exp_lower 1 z.
have comm (k : nat) (a : R) : X k (E a) = X k.+1 a.
  by elim: k=> [|k ih] //; change (E (X k (E a)) = E (X k.+1 a)); rewrite ih.
have y0 : X j.+3 u <= y by rewrite /u comm.
have y1 : y <= X j.+3 (E (2*z)).
  rewrite comm; exact (le_trans upper (@aer_iterated_exp_power R j.+2 2 z (ltac:(by lra)))).
have u0 := le_trans hi zu.
have y2 : X j.+3 u <= 2 * X j.+3 u.
  have := aer_iterated_exp_lower j.+3 u; lra.
have [lg low _ _] := @aer_separation_powers R j u (X j.+3 u) u0 (lexx _) y2.
have tp := real_exponential_positive laws (X j.+2 u).
have yp := lt_le_trans tp y0.
have logs : L (X j.+3 u) <= L y.
  by rewrite -real_exponential_order !(real_exponential_logarithm laws).
have le1 : 1 <= L y := le_trans lg logs.
have low' := le_trans low (lerXn2r 3 (le_trans ler01 lg) (le_trans ler01 le1) logs).
pose v := E (2*z).
have zv : z <= v by have := real_exponential_tangent laws (2*z); rewrite /v; lra.
have y3 : y <= X j.+3 v := y1.
have upperp := lt_le_trans yp y3.
have logs' : L y <= L (X j.+3 v).
  by rewrite -real_exponential_order !(real_exponential_logarithm laws).
have lv := le_trans ler01 le1.
have p3 := lerXn2r 3 lv (le_trans lv logs') logs'.
have p201 := lerXn2r 201 lv (le_trans lv logs') logs'.
have low'' : X (Q.+1 * 2)%N 0 <= (L y)^+3 by rewrite depth.
have monotone : b Q.+1 y <= b Q.+1 (X j.+3 v).
  rewrite /aer_separation_scale.
  apply: lerD; first exact (lerD (lexx _) p201).
  exact (ler_wpM2l (ltac:(by lra) : (0:R) <= 4)
    (@aer_rate_preimage_order R Q.+1 _ _ low'' p3)).
have hstep : E (c*b Q.+1 y) <= E (c*b Q.+1 (X j.+3 v)).
  by rewrite real_exponential_order; exact (ler_wpM2l cp monotone).
apply: (le_trans hstep).
have k := @aer_separation_factor R Q.+1 v c (X j.+3 v) qp
  (le_trans hi zv) cp (le_trans cz zv) (ltac:(by rewrite depth))
  (ltac:(rewrite depth; have := aer_iterated_exp_lower j.+3 v; lra)).
rewrite depth in k; apply: (le_trans k).
have gap : z <= E w - 7*v^+2 := aer_band_gap hi wide.
have bound := @aer_iterated_exp_amplify R j.+1 eps^-1 (7*v^+2) (E w)
  (ltac:(by nra)) (ltac:(by lra))
  (ltac:(have := real_exponential_tangent laws (E w-7*v^+2); by lra)).
rewrite comm mulrC ler_pdivrMr // [leRHS]mulrC in bound.
change (is_true (E (X j.+2 (7*v^+2)) <= real_power (E (X j.+3 w)) eps)).
by rewrite (real_power_positive_base _ (real_exponential_positive laws _))
  (real_logarithm_exponential laws) real_exponential_order.
Qed.
End BandRoom.
