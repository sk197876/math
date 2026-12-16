(** O'Neil (1963), Theorem 2.6 and the fractional integration application,
    pp. 138–139. The change of variable x = 1/u in the order-one
    estimate into L(2,p) gives the Hardy weight and preserves the
    unweighted L^p integral of the input average after the kernel bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring lra.
From Federer Require Import RealPower RealPowerSuccessor RealPowerPositiveBaseIterate RealPowerContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section OrderOneLorentzWeights.
Variables (R : realType) (p alpha : R).

Lemma oneil_2_6_fractional_hardy_weight :
  0 < p -> p/2-1 < p-1 /\ p/(p-1-(p/2-1)) = 2 /\ (p/2-1)-p= -p/2-1.
Proof.
move=> p0; split; first by lra.
split; last by lra.
have half : p-1-(p/2-1)=p/2 by lra.
rewrite half; field; by rewrite (gt_eqF p0) ?pnatr_eq0.
Qed.

Theorem oneil_2_6_fractional_weighted_kernel_bound (t F G K : R) :
  0 < p -> p^-1 = 1/2+alpha -> 0 < t -> 0 <= F -> 0 <= G -> 0 <= K ->
  G <= K * real_power t (alpha - 1) ->
  real_power t (3 * p / 2 - 1) * real_power (F * G) p <= real_power K p * real_power F p.
Proof.
move=> p0 exponent t0 F0 G0 K0 bound.
have scale := @ler_wpM2l R F F0 _ _ bound.
have power := @real_power_monotone R (F*G) (F*(K*real_power t (alpha-1))) p
  (mulr_ge0 F0 G0) scale p0.
apply: le_trans (@ler_wpM2l R _ (real_power_nonnegative t (3 * p / 2 - 1)) _ _ power) _.
rewrite (@real_power_product R F _ p F0 (mulr_ge0 K0 (real_power_nonnegative _ _))).
rewrite (@real_power_product R K _ p K0 (real_power_nonnegative _ _)).
rewrite (@real_power_positive_base_iterate R t (alpha-1) p t0).
have regroup : real_power t (3 * p / 2 - 1) * (real_power F p * (real_power K p * real_power t ((alpha - 1) * p))) =
    (real_power t (3 * p / 2 - 1) * real_power t ((alpha - 1) * p)) * (real_power K p * real_power F p) by ring.
rewrite regroup -real_power_add_exponents_positive //.
have balance : (3 * p / 2 - 1)+(alpha - 1) * p = 0.
  have h := congr1 (fun u : R => u * p) exponent.
  rewrite mulVf ?gt_eqF // mulrDl in h.
  by rewrite mulrC in h; lra.
by rewrite balance real_power_zero_exponent mul1r.
Qed.

End OrderOneLorentzWeights.
