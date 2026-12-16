(** OpenAI (2026), Lemma 5.5. Separation scales below the
    first band used in the proof of the outward envelope. *)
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


Section BandFloor.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).
Local Notation b := (@aer_separation_scale R).


(** Source for [aer_separation_monotone]: blueprint ex:new-band-spacing.
    Restrict the comparison to the interval on which the inverse
    rate in the definition of b is increasing. *)
Lemma aer_separation_monotone Q (x y : R) :
  0 < x -> 1 <= L x -> X (Q * 2)%N 0 <= (L x)^+3 -> x <= y ->
  b Q x <= b Q y.
Proof.
move=> xp x1 x0 xy.
have yp := lt_le_trans xp xy.
have le : L x <= L y.
  by rewrite -real_exponential_order !(real_exponential_logarithm laws).
have lx := le_trans ler01 x1.
have ly := le_trans lx le.
rewrite /aer_separation_scale.
apply: lerD; first exact (lerD (lexx _) (lerXn2r 201 lx ly le)).
exact (ler_wpM2l (ltac:(by lra) : (0:R) <= 4)
  (@aer_rate_preimage_order R Q _ _ x0 (lerXn2r 3 lx ly le))).
Qed.

(** Source for [aer_band_floor_upper]: blueprint ex:new-band-spacing,
    comparison at the upper endpoint before the first traversal.
    The parameter z is the square root of the last logarithm of T. *)
Lemma aer_band_floor_upper Q (z : R) :
  (0 < Q)%N -> 402 <= z ->
  b Q (X (Q * 2).+2 (z^+2)) <= X (Q * 2).+2 z.
Proof.
move=> qp hi.
pose j := (Q * 2)%N.
pose u := E (z^+2).
have hi' : 402 <= u.
  rewrite /u; have := real_exponential_tangent laws (z^+2); nra.
have comm k a : X k (E a) = X k.+1 a.
  by elim: k=> [|k ih] //; change (E (X k (E a)) = E (X k.+1 a)); rewrite ih.
have pos := aer_iterated_exp_lower j.+1 u.
have bound := @aer_separation_upper R Q u (X j.+1 u) qp hi' (lexx _)
  (ltac:(by change (is_true (X j.+1 u <= 2 * X j.+1 u)); lra)).
rewrite -/j -[X j.+2 (z^+2)]comm.
apply: (le_trans bound).
rewrite -aer_iterated_exp_pair aer_iterated_exp_order /u expr2
  -(real_exponential_add laws).
have gap := @aer_separation_gap R z hi.
apply: (@aer_iterated_exp_amplify R 0 5 (z^+2+z^+2) (E z)); first by nra.
- by nra.
have := real_exponential_tangent laws (E z-(z^+2+z^+2)); nra.
Qed.

(** Source for [aer_band_floor]: blueprint ex:new-band-spacing,
    bound for the two separation scales which occur initially. *)
Theorem aer_band_floor Q (z : R) :
  (0 < Q)%N -> 402 <= z ->
  let x := X (Q * 2).+2 z in
  let T := X (Q * 2).+2 (z^+2) in
  b Q T + b Q (x^+2) <= 2*x.
Proof.
case: Q=> [|Q]; first by [].
move=> qp hi.
pose x := X (Q.+1 * 2).+2 z.
pose T := X (Q.+1 * 2).+2 (z^+2).
change (is_true (b Q.+1 T + b Q.+1 (x^+2) <= 2*x)).
have hiT : b Q.+1 T <= x := @aer_band_floor_upper Q.+1 z qp hi.
pose j := (Q * 2)%N.
have depth : (Q.+1 * 2)%N = j.+2 by rewrite mulSn add2n.
have xp : 402 <= x := le_trans hi (aer_iterated_exp_lower _ z).
have x0 : 0 < x by lra.
have xx : x <= x^+2 by nra.
have xt : x^+2 <= T.
  apply: (le_trans (@aer_iterated_exp_power R (Q.+1 * 2)%N 2 z (ltac:(by lra)))).
  by rewrite /T aer_iterated_exp_order; nra.
have p : 402 <= E z := le_trans hi (aer_iterated_exp_lower 1 z).
have comm k : X k (E z) = X k.+1 z.
  by elim: k=> [|k ih] //; change (E (X k (E z)) = E (X k.+1 z)); rewrite ih.
have eqn : X j.+3 (E z) = x by rewrite /x depth comm.
have [lg low _ _] := @aer_separation_powers R j (E z) x p
  (ltac:(by rewrite eqn)) (ltac:(by rewrite eqn; lra)).
have sqp := lt_le_trans x0 xx.
have logs : L x <= L (x^+2).
  by rewrite -real_exponential_order !(real_exponential_logarithm laws).
have lg' := le_trans lg logs.
have low' : X (Q.+1 * 2)%N 0 <= (L (x^+2))^+3.
  rewrite depth.
  exact (le_trans low (lerXn2r 3 (le_trans ler01 lg) (le_trans ler01 lg') logs)).
have := @aer_separation_monotone Q.+1 _ _ sqp lg' low' xt.
by lra.
Qed.
End BandFloor.
