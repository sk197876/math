(** OpenAI (2026), Section 5. The initial coefficient on the first band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower RealPowerNaturalHausdorff.
From OpenAI2026aer Require Import SignedExcessRates RateComparison SeparationScale SeparationGrowth BandRoom BandFloor BandSpacing BandChoice
  ExcessBarrier ExcessMerger ExcessMergeRate GridLevels ExcessBandCap ExcessInitialComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessInitialCoefficient.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).
Local Notation b := (@aer_separation_scale R).





Variables (Q : nat) (T : R).
Local Notation x := (F Q.+1 T).
Local Notation a0 := (x^+2).

(** Source for [aer_excess_initial_base]: blueprint ex:initialization
    and eq:ex:band-spacing. Only the single multiplicity
    uses the polynomial price. *)
Definition aer_excess_initial_base :=
  if (0 < Q)%N then E (b Q a0) else x.
Local Notation B0 := aer_excess_initial_base.

(** Source for [aer_excess_initial_base_lower]: blueprint
    ex:new-band-spacing. The base absorbs a fixed constant
    and the square root of the threshold level. *)
Lemma aer_excess_initial_base_lower :
    1 <= x -> 1 <= L a0 -> X (Q * 2)%N 0 <= (L a0)^+3 ->
    x <= B0.
Proof.
move=> x1 ln high; rewrite /aer_excess_initial_base.
case: ifP=> // _.
have pp := lt_le_trans ltr01 x1.
have sub : x <= a0 by rewrite expr2; exact (ler_peMr (ltW pp) x1).
have [lo _ _] := @aer_separation_lower R Q a0 ln high.
have le : L a0 <= b Q a0.
  apply: (le_trans _ lo); rewrite -[leLHS]expr1.
  exact (ler_weXn2l ln (isT : (1 <= 201)%N)).
apply: (le_trans sub).
by rewrite -[leLHS](real_exponential_logarithm laws (exprn_gt0 2 pp)) real_exponential_order.
Qed.

Variables (k : nat) (C L0 A : R) (B : nat -> R).
Local Notation N := (k+k).+1.
Local Notation M := (B0^+k).
Local Notation p := (@aer_excess_band_cap R Q T N%:R N B 0).
Local Notation D := (8*L0*8*(8*C)^+2).

(** Source for [aer_excess_initial_coefficient]: blueprint
    ex:initialization. Squaring the moment price pays
    for the inverse of the radial gap. The next power
    absorbs the fixed constants. *)
Theorem aer_excess_initial_coefficient :
    5 <= B0 -> A <= B0 -> 1+D <= B0 ->
    [ /\ 1 <= M, A <= p, 1+2*(M+1) <= p, M <= p &
      1+@aer_excess_initial_allowance R C M L0 <= p ].
Proof.
move=> large low big.
have one : 1 <= B0 by lra.
have mn := exprn_ege1 k one.
have sq := ler_peMr (le_trans ler01 mn) mn.
rewrite -expr2 in sq.
have hi := le_trans mn sq.
have nn := le_trans ler01 hi.
have eqn : p = B0*M^+2.
  rewrite [M^+2]expr2 -exprD -exprS /aer_excess_band_cap
    /aer_excess_initial_base expr0 mul1r.
  by case: ifP=> // _; rewrite real_exponential_natural_multiple.
have size := ler_peMr (le_trans ler01 one) hi.
have room := ler_wpM2r nn large.
rewrite eqn; split=> //.
- exact (le_trans low size).
- by lra.
- exact (le_trans sq (ler_peMl nn one)).
rewrite /aer_excess_initial_allowance.
have same : 8*L0*(8*M)*(8*C)^+2*M = D*M^+2 by ring.
have cap := ler_wpM2r nn big.
by rewrite mulrDl mul1r in cap; rewrite same; lra.
Qed.
End ExcessInitialCoefficient.
