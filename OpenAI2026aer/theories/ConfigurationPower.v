(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    The two terms in the higher moment estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity MeasureUP MeasureBasic MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  RealTotalCharacteristicBounds CardinalProductCounterexample.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationPower.
Variable R : realType.
Local Notation pow := (@real_power R).

(** Source for [aer_configuration_power]: blueprint in:finish,
    eq:in:highermoment. Below twice the bound for the entries
    use the second moment. Above this level the distance to the
    configuration controls the height. *)
Lemma aer_configuration_power (p K H z d : R) :
  2 < p -> 0 <= K -> 0 < H -> 0 <= z -> 0 <= d ->
  z <= K*Num.sqrt H+d ->
  pow z p <= pow (2*K*Num.sqrt H) (p-2)*z^+2+pow 2 p*pow d p.
Proof.
move=> p2 k0 hp z0 d0 bound.
have p0 : 0 < p by apply: lt_trans _ p2; rewrite ltr0n.
have e0 : 0 < p-2 by rewrite subr_gt0.
have first := mulr_ge0 (real_power_nonnegative (2*K*Num.sqrt H) (p-2)) (sqr_ge0 z).
have second := mulr_ge0 (real_power_nonnegative 2 p) (real_power_nonnegative d p).
case: (leP z (2*K*Num.sqrt H))=> test.
- apply: (le_trans _ (ler_wpDr second (lexx _))).
  have identity : pow z p = pow z (p-2)*z^+2.
    case: (eqVneq z 0)=> [->|nz].
    - by rewrite real_power_zero_base ?gt_eqF // expr0n mulr0.
    have pos : 0 < z by rewrite lt_neqAle eq_sym nz.
    by rewrite -(real_power_two z0) -real_power_add_exponents_positive // subrK.
  rewrite identity; exact (ler_wpM2r (sqr_ge0 z) (real_power_monotone z0 test e0)).
apply: (le_trans _ (ler_wpDl first (lexx _))).
have high : z <= 2*d by rewrite -mulrA in test; lra.
rewrite -real_power_product ?ler0n //.
exact (real_power_monotone z0 high p0).
Qed.

(** Source for [aer_configuration_power_scale]: blueprint in:finish,
    eq:in:highermoment. Multiplication by the height restores the
    exponent p/2. *)
Lemma aer_configuration_power_scale (p K H : R) :
  2 < p -> 0 <= K -> 0 < H ->
  pow (2*K*Num.sqrt H) (p-2)*H = pow (2*K) (p-2)*pow H (p/2).
Proof.
move=> p2 k0 hp.
have e0 : 0 < p-2 by rewrite subr_gt0.
have kp : 0 <= 2*K by rewrite mulr_ge0 ?ler0n.
have sq := real_power_square_half (sqrtr_ge0 H) e0.
rewrite sqr_sqrtr ?ltW // in sq.
have ep : 0 < (p-2)/2 by rewrite divr_gt0.
have eqn : (p-2)/2+1 = p/2 by lra.
by rewrite (real_power_product _ kp (sqrtr_ge0 H)) -mulrA -sq
  -(real_power_positive_successor (ltW hp) ep) eqn.
Qed.

End ConfigurationPower.
