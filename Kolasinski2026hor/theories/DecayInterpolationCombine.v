(** Kolasiński, Lemma 9.22, eq:ks-poincare. Add the two Menne
    interpolation estimates and the bounds on the comparison
    gradients, retaining the printed coefficient 4Q Delta_5. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecayInterpolationCombine.
Variables (R : realType) (Q Delta first lower : R).
Variables (height extension difference gradient_height gradient_difference : R).
Variables (holes tilt gradient error_s error_twos : R).
Local Notation root := (Num.sqrt Q).

Local Lemma sqrt_at_most (q : R) : 1 <= q -> Num.sqrt q <= q.
Proof.
move=> q1; have q0 := le_trans ler01 q1.
rewrite -(@ler_pXn2r R 2%N isT _ _ (sqrtr_ge0 q) q0) (sqr_sqrtr q0) expr2.
by have h := ler_wpM2l q0 q1; rewrite mulr1 in h.
Qed.

Theorem mk2_9_22_combine_interpolation_bounds :
  1 <= Q -> 0 <= Delta -> 0 <= first -> 0 <= lower ->
  0 <= holes -> 0 <= tilt -> 0 <= gradient -> 0 <= error_s -> 0 <= error_twos ->
  height <= extension + root*difference ->
  extension <= Delta*(first*gradient_height + lower*root*error_twos) ->
  difference <= Delta*(first*gradient_difference + lower*(error_s+error_twos)) ->
  gradient_height <= Num.sqrt (2*Q)*tilt+2*holes ->
  gradient_difference <= 4*gradient ->
  height <= 4*Q*Delta*(first*(holes+tilt+gradient)+lower*(error_s+error_twos)).
Proof.
move=> Q1 Delta0 first0 lower0 holes0 tilt0 grad0 Es0 E2s0 matching interp_K interp_v bound_K bound_v.
have Q0 := le_trans ler01 Q1.
have root0 := sqrtr_ge0 Q.
have root_bound := sqrt_at_most Q1.
have two_Q1 : 1 <= 2*Q.
  have t := ler_wpM2r Q0 (ltac:(by rewrite ler1n) : (1:R) <= 2).
  by rewrite mul1r in t; exact: le_trans Q1 t.
have two_Q : (2:R) <= 2*Q by have t := ler_wpM2l (@ler0n R 2) Q1; rewrite mulr1 in t.
have K_cap : gradient_height <= (2*Q)*(holes+tilt).
  apply: le_trans bound_K _.
  rewrite mulrDr [(2*Q)*holes+(2*Q)*tilt]addrC.
  exact: lerD (ler_wpM2r tilt0 (sqrt_at_most two_Q1)) (ler_wpM2r holes0 two_Q).
have v_cap : root*gradient_difference <= (4*Q)*gradient.
  have t := ler_wpM2l root0 bound_v.
  rewrite mulrA (mulrC root 4) in t.
  exact: le_trans t (ler_wpM2r grad0 (ler_wpM2l (@ler0n R 4) root_bound)).
have expanded := le_trans matching (lerD interp_K (ler_wpM2l root0 interp_v)).
have regroup : Delta*(first*gradient_height+lower*root*error_twos) +
      root*(Delta*(first*gradient_difference+lower*(error_s+error_twos))) =
    Delta*(first*(gradient_height+root*gradient_difference)+lower*(root*(error_twos+(error_s+error_twos)))) by ring.
rewrite regroup in expanded.
have two_four : (2:R) <= 4 by rewrite ler_nat.
have four_Q := @ler_wpM2r R Q Q0 _ _ two_four.
have grad_cap : gradient_height+root*gradient_difference <= 4*Q*(holes+tilt+gradient).
  rewrite mulrDr.
  exact: lerD (le_trans K_cap (ler_wpM2r (addr_ge0 holes0 tilt0) four_Q)) v_cap.
have lower_cap : root*(error_twos+(error_s+error_twos)) <= 4*Q*(error_s+error_twos).
  have twice : error_twos+(error_s+error_twos) <= 2*(error_s+error_twos).
    rewrite mulr_natl mulr2n.
    have first_le := lerD Es0 (lexx error_twos).
    rewrite add0r in first_le.
    exact: lerD first_le (lexx _).
  have compare := ler_wpM2l root0 twice.
  rewrite mulrA (mulrC root 2) in compare.
  have factor : 2*root <= 4*Q := le_trans (ler_wpM2l (@ler0n R 2) root_bound) four_Q.
  exact: le_trans compare (ler_wpM2r (addr_ge0 Es0 E2s0) factor).
apply: le_trans expanded _.
have combined := ler_wpM2l Delta0 (lerD (ler_wpM2l first0 grad_cap) (ler_wpM2l lower0 lower_cap)).
have final : Delta*(first*((4*Q)*(holes+tilt+gradient))+lower*((4*Q)*(error_s+error_twos))) =
    4*Q*Delta*(first*(holes+tilt+gradient)+lower*(error_s+error_twos)) by ring.
by rewrite final in combined.
Qed.

End DecayInterpolationCombine.
