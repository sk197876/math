(** OpenAI (2026), Lemma 5.2. The envelope up to the first terminal level. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessFuture ExcessControl ExcessLevels
  ExcessSpeed ExcessRootScale ExcessGrowthRate ExcessGrowthPay ExcessRun
  ExcessBank ExcessRunSupply.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessEnvelopeSupply.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables K C P : R.
Local Notation cap m T N := (fun t => E (2*t-T-m%:R*t+N)).
Local Notation path := (fun a b t => a <= t <= b).
Local Notation factor := (fun t u => E (K*(u-t))).

(** Source for [aer_excess_envelope_supply]: blueprint ex:new-path and
    ex:envelope. The contact integral starts no later
    than the charge hit, where the envelope starts. *)
Theorem aer_excess_envelope_supply :
    2 <= K -> 0 <= C -> 0 < P ->
    exists L0 : R, 1 <= L0 /\
    forall (m : nat) (a b u T a0 N Q r : R) (A W : line -> line)
      (Z dA f g D Y H J : R -> R),
    u <= a -> a <= b -> 0 < T -> N <= T/8 -> b <= 0 -> 2 <= r ->
    (m%:R+1)*(r-b) <= T/8 -> a0+L L0 < T/2 ->
    W a = E (2*a-a0) ->
    (forall t, path a b t -> {for t, continuous W}) ->
    (forall t, path a b t -> A t <= W t) ->
    (forall t, path a b t -> W t <= E (2*t-a0)) ->
    (forall t, path a b t -> W t <= cap m T N t) ->
    @aer_excess_balance R u b Q A Z dA f D Y H J ->
    @aer_excess_rate_law R a b T C W f g ->
    (forall t, path a b t -> t+r < b -> E (2*t-T/2) <= W t ->
      W t <= P*(D t+Y t)) ->
    exists e I, @aer_excess_run R a b T a0 K r L0 A W e I.
Proof.
move=> k2 cn pp.
have [L0 [l1 run]] := @aer_excess_run_supply R K C P k2 cn pp.
exists L0; split=> // m a b u T a0 N Q r A W Z dA f g D Y H J ua ab tp nb
  bn r2 room start hit cw aw upper full bank rate cost.
have it0 t (it : path a b t) : path u b t :=
  introT andP (conj (le_trans ua (andP it).1) (andP it).2).
have ca t (it : path a b t) : {for t, continuous A} :=
  real_derivative_continuous_at (aer_excess_balance_first bank (it0 _ it)).
apply: (run m a b T a0 N Q r A W Z f g D Y ab tp nb bn r2 room start hit
  ca cw aw upper full (aer_excess_balance_cost bank) rate
  (fun t it => aer_excess_balance_second bank (it0 _ it))
  (fun t it => aer_excess_balance_order bank (it0 _ it))); last exact cost.
- move=> t it; have iu := it0 _ it.
  have [_ _ _ _ jn] := aer_excess_balance_terms bank iu.
  by rewrite (aer_excess_balance_source bank iu) lerBlDr lerDl.
by move=> t it; have [_ _ yn _ _] := aer_excess_balance_terms bank (it0 _ it).
Qed.
End ExcessEnvelopeSupply.
