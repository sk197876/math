(** OpenAI (2026), Section 8, blueprint in:new-variables.
    A common exponentially decreasing error. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import InwardBootstrap HeightScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ScaleError.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_small_height_power]: blueprint in:new-variables,
    before eq:in:exponentialerror. *)
Lemma aer_small_height_power (d alpha : R) :
  0 <= d <= 1 -> alpha <= 1 -> d <= real_power d alpha.
Proof.
move=> /andP[d0 d1] a1.
case: (eqVneq d 0)=> [->|ne]; first exact: real_power_nonnegative.
have dp : 0 < d by rewrite lt_neqAle eq_sym ne d0.
have low : L d <= 0 by rewrite -real_logarithm_one real_logarithm_order // ltr01.
rewrite (real_power_positive_base _ dp).
rewrite -[leLHS](real_exponential_logarithm laws dp) real_exponential_order.
have nl : 0 <= - L d by rewrite oppr_ge0.
have := ler_wpM2r nl a1.
by rewrite !mulrN mul1r lerN2.
Qed.

(** Source for [aer_scale_error]: blueprint in:new-variables,
    eq:in:exponentialerror. Here e and t are the two errors
    of Lemma 8.1 and F is the coefficient of the remaining
    geometric error in Lemma 8.2. *)
Theorem aer_scale_error (H : R -> R) (s d J alpha A B F e t C : R) :
  0 < H s -> 0 <= d <= 1 -> 0 < J -> 0 < alpha <= 1 ->
  0 <= A -> 0 <= B -> 0 <= F ->
  real_power d J <= B*(H s/(E (-s))^+2) ->
  e+t <= A*real_power d alpha ->
  (A+F)*real_power B (alpha/J) <= C ->
  e+t+F*d <= C*E (-(alpha/J*aer_inward_log H s)).
Proof.
move=> h0 dd j0 /andP[a0 a1] k0 b0 f0 low bound high.
have step := ler_wpM2l f0 (aer_small_height_power dd a1).
have power := aer_height_scale_power h0 (andP dd).1 j0 a0 b0 low.
apply: (le_trans (lerD bound step)).
rewrite -mulrDl.
apply: (le_trans (ler_wpM2l (addr_ge0 k0 f0) power)).
rewrite mulrA.
exact: (ler_wpM2r (ltW (real_exponential_positive laws _)) high).
Qed.
End ScaleError.
