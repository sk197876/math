(** OpenAI (2026), Lemma 2.7. Normalise the moment by
    the volume scale and take its pth root. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
From OpenAI2026aer Require Import DescentScale DescentExponent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentRoot.
Variables (R : realType) (m : nat).
Local Notation pow := (@real_power R).

(** Source for [aer_moment_factor]: blueprint eq:lt:config-moment.
    The mass of the first ball and the sum over the remaining
    height levels. *)
Definition aer_moment_factor (M b A : R) :=
  M + A * (M*b^+m) / (1-A/2).

(** Source for [aer_descent_root]: blueprint eq:lt:config-moment.
    The constant in front of s times the square root of the
    energy is independent of the ball. *)
Lemma aer_descent_root (M b s d H A p w : R) :
  0 <= M -> 0 <= b -> 0 < s -> 0 <= H -> 0 <= A -> A < 2 ->
  0 < p -> 0 <= w ->
  w <= pow (H*(s*Num.sqrt d)) p * (M*s^+m) +
    pow (H*(s*Num.sqrt d)) p * A * (M*b^+m*s^+m) / (1-A/2) ->
  pow ((s^+m)^-1*w) p^-1 <= pow (aer_moment_factor M b A) p^-1 * H*s*Num.sqrt d.
Proof.
move=> mn bn sp hn an ah pp wn hi.
have rp := exprn_gt0 m sp.
have ip : 0 < (s^+m)^-1 by rewrite invr_gt0.
have hp : 0 < 1-A/2 by rewrite subr_gt0 ltr_pdivrMr ?ltr0n // mul1r.
have fn := addr_ge0 mn (divr_ge0 (mulr_ge0 an (mulr_ge0 mn (exprn_ge0 m bn))) (ltW hp)).
have zz := mulr_ge0 hn (mulr_ge0 (ltW sp) (sqrtr_ge0 d)).
have bound : (s^+m)^-1*w <= aer_moment_factor M b A * pow (H*(s*Num.sqrt d)) p.
  rewrite mulrC ler_pdivrMr //; apply: (le_trans hi).
  rewrite /aer_moment_factor le_eqVlt; apply/orP; left; apply/eqP; ring.
have ep : 0 < p^-1 by rewrite invr_gt0.
have upper := real_power_monotone (mulr_ge0 (ltW ip) wn) bound ep.
rewrite (real_power_product _ fn (real_power_nonnegative _ _))
  (real_power_root_cancel zz pp) in upper.
rewrite -!mulrA; exact upper.
Qed.
End DescentRoot.
