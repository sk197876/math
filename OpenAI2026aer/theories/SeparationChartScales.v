(** OpenAI (2026), Proposition 4.3. The physical
    smallness conditions for the two radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationChartScales.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variables (curved : bool) (k kappa p h l t A : R).
Local Notation gamma := (if curved then p+h else 0).
Local Notation d := (A*(k*(4* p))).
Local Notation B := (A*(k*4)).

(** Source for [aer_separation_chart_scales]: blueprint
    eq:st:gamma, eq:st:chart-bound and eq:ct:b-choice.
    The two uses of smallness are the nearest-point
    estimate and the error in the Gaussian identity. *)
Lemma aer_separation_chart_scales :
  0 <= k -> (curved = false -> k = 0) ->
  0 < l -> l <= p -> 0 <= h ->
  16*k*E (-(kappa*t)) <= 1 ->
  ((curved = false /\ k = 0) \/ p+h <= E (-(kappa*t))) ->
  [ /\ 0 <= gamma, gamma <= E (-(kappa*t)), k* l <= 1, k*h <= 1/16 &
    [ /\ d <= B * p, gamma = p+h \/ [ /\ curved = false, d = 0 & gamma = 0 ] &
      k = 0 \/ p+h <= E (-(kappa*t)) ] ].
Proof.
move=> kn flat lp pl hn cap small.
have value : d = B * p by rewrite !mulrA.
have price : k = 0 \/ p+h <= E (-(kappa*t)).
  by case: small=> [[_ eqn]|le]; [left | right].
have [base height] : k* l <= 1 /\ k*h <= 1/16.
  case: price=> [eqn|le]; first by rewrite eqn !mul0r; split; lra.
  have lo : l <= E (-(kappa*t)) by lra.
  have hi : h <= E (-(kappa*t)) by lra.
  have a := ler_wpM2l kn lo; have b := ler_wpM2l kn hi.
  rewrite -mulrA in cap; by split; lra.
have ep := real_exponential_positive laws (-(kappa*t)).
have dn : d <= B * p by rewrite value.
case: curved flat small=> [|] flat small.
- have le : p+h <= E (-(kappa*t)) by case: small=> [[// _]|//].
  have pos : 0 <= p+h by lra.
  by split=> //; split=> //; left.
have eqn := flat erefl.
have zero : d = 0 by rewrite eqn mul0r mulr0.
have nn := ltW ep.
by split=> //; split=> //; right; split.
Qed.
End SeparationChartScales.
