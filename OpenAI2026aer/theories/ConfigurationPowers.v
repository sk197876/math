(** OpenAI (2026), Lemma 2.7. Constants for the moment
    and the bound on the support. See blueprint eq:lt:p-range,
    eq:lt:config-moment and eq:lt:config-sup. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
From OpenAI2026aer Require Import DescentScale DescentExponent DescentRoot DescentBranch.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationPowers.
Variables (R : realType) (m : nat).
Local Notation pow := (@real_power R).

(** Source for [aer_configuration_exponent]: blueprint eq:lt:p-range.
    Fix an exponent once for each admissible pair of parameters. *)
Definition aer_configuration_exponent (p : R) :=
  xget 0 [set beta : R | [ /\ 0 < beta, beta < 1/2, m%:R*beta < 1 & (1/2-beta) * p < 1 ]].

(** Source for [aer_configuration_exponent_range]: blueprint
    eq:lt:p-range. This choice does not depend on the ball,
    the energy or the exceptional proportion. *)
Lemma aer_configuration_exponent_range (p : R) :
  (0 < m)%N -> 2 < p -> m%:R*(1/2-1/p) < 1 ->
  let e := aer_configuration_exponent p in
  [ /\ 0 < e, e < 1/2, m%:R*e < 1 & (1/2-e) * p < 1 ].
Proof.
move=> mp p2 limit.
exact (@xgetPex _ 0 [set beta : R |
  [ /\ 0 < beta, beta < 1/2, m%:R*beta < 1 & (1/2-beta) * p < 1 ]]
  (aer_moment_exponent mp p2 limit)).
Qed.

Variables (b t K C0 M : R).
Local Notation H beta :=
  (aer_branch_constant (aer_scale_ratio m b beta) K (C0*b/Num.sqrt t)).

(** Source for [aer_configuration_sup_constant]: blueprint
    eq:lt:config-sup. The first radius is twice the radius
    in the conclusion. *)
Definition aer_configuration_sup_constant (beta : R) :=
  H beta * pow t (1/2-beta) * 2.

(** Source for [aer_configuration_moment_constant]: blueprint
    eq:lt:config-moment. Account also for the normalisation
    of the mass on the smaller ball. *)
Definition aer_configuration_moment_constant (p : R) :=
  let e := aer_configuration_exponent p in
  pow (2^+m) p^-1 * pow (aer_moment_factor m M b (aer_layer_ratio p e)) p^-1 * H e * 2.

(** Source for [aer_configuration_normalisation]: blueprint
    eq:lt:config-moment. Change the normalising radius after
    integrating over the smaller ball. *)
Lemma aer_configuration_normalisation (s d p w : R) :
  0 < s -> 0 <= w ->
  let e := aer_configuration_exponent p in
  pow ((s^+m)^-1*w) p^-1 <=
    pow (aer_moment_factor m M b (aer_layer_ratio p e)) p^-1 * H e * s * Num.sqrt d ->
  pow (((s/2)^+m)^-1*w) p^-1 <= aer_configuration_moment_constant p * (s/2) * Num.sqrt d.
Proof.
move=> sp wn e estimate.
have sn := exprn_ge0 m (ltW sp).
have nn := exprn_ge0 m (ler0n R 2).
have pos := mulr_ge0 (ltac:(by rewrite invr_ge0) : 0 <= (s^+m)^-1) wn.
have eq : ((s/2)^+m)^-1*w = 2^+m*((s^+m)^-1*w).
  by rewrite exprMn exprVn invfM invrK mulrA [(s^+m)^-1*_]mulrC.
rewrite eq (real_power_product _ nn pos).
apply: (le_trans (ler_wpM2l (real_power_nonnegative _ _) estimate)).
rewrite /aer_configuration_moment_constant /e !mulrA.
by rewrite -[_ * 2 * s]mulrA [2*s]mulrC !mulrA mulfK.
Qed.
End ConfigurationPowers.
