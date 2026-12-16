(** O'Neil (1963), proof of Theorem 2.6, p. 138.
    Identify the two power weights after the reciprocal substitution
    in the order-one estimate with output principal exponent two. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerContinuity RealPowerSuccessor
  RealPowerPositiveBaseIterate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section OrderOneReciprocalWeights.
Variables (R : realType) (p t : R).

Lemma oneil_positive_reciprocal_squared_weight (k : R) :
  0 < t -> real_power t^-1 k * (t^-1)^+2 = real_power t (-k-2).
Proof.
move=> t0.
have inverse_square : (t^-1)^+2 = real_power t (-2).
  have inv0 : 0 < t^-1 by rewrite invr_gt0.
  have sum : (2:R) = 1+1 by ring.
  have square : (t^-1)^+2 = real_power t^-1 2.
    by rewrite sum real_power_add_exponents_positive // real_power_one_exponent ?ltW // expr2.
  by rewrite square real_power_inverse_base // real_power_negative_exponent.
by rewrite inverse_square real_power_inverse_base // -real_power_negative_exponent //
  -real_power_add_exponents_positive.
Qed.

Lemma oneil_2_6_fractional_output_reciprocal_weight (v : R) :
  0 < t ->
  real_power t^-1 (p/2-1) * real_power v p * (t^-1)^+2 =
    real_power t (-p/2-1) * real_power v p.
Proof.
move=> t0.
rewrite mulrAC oneil_positive_reciprocal_squared_weight //.
congr (real_power t _ * _); lra.
Qed.

Lemma oneil_2_6_fractional_input_reciprocal_weight (v : R) :
  0 < t -> 0 <= v ->
  real_power t^-1 (p/2-1) * real_power (((t^-1)^-1)^+2 * v) p * (t^-1)^+2 =
    real_power t (3 * p/2-1) * real_power v p.
Proof.
move=> t0 v0.
rewrite invrK mulrAC oneil_positive_reciprocal_squared_weight //.
have t_square : t^+2 = real_power t 2.
  have sum : (2:R) = 1+1 by ring.
  by rewrite sum real_power_add_exponents_positive // real_power_one_exponent ?ltW // expr2.
rewrite real_power_product ?sqr_ge0 // t_square real_power_positive_base_iterate // mulrA.
rewrite -real_power_add_exponents_positive //.
congr (real_power t _ * _); lra.
Qed.

Lemma oneil_2_6_fractional_tail_profile_bound (alpha F G C K : R) :
  p^-1 = 1/2+alpha -> 0 < t -> 0 <= F -> 0 <= G ->
  F <= C * real_power t (-p^-1) -> G <= K * real_power t (alpha-1) ->
  F * G <= (C*K) * real_power t (-3/2).
Proof.
move=> exponents t0 F0 G0 F_le G_le.
apply: le_trans (ler_pM F0 G0 F_le G_le) _.
have regroup : (C * real_power t (-p^-1)) * (K * real_power t (alpha-1)) =
    (C*K) * (real_power t (-p^-1) * real_power t (alpha-1)) by ring.
rewrite regroup -real_power_add_exponents_positive //.
have sum : -p^-1+(alpha-1) = -3/2 by rewrite exponents; lra.
by rewrite sum.
Qed.

End OrderOneReciprocalWeights.
