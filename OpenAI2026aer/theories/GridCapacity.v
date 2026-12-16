(** OpenAI (2026), Section 6. A uniform lower bound on the levels. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow FluxWindowRange.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridCapacity.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

Variables (C0 C A H eps : R).
Local Notation M B := (@aer_flux_window R (pow B eps)).

(** Source for [aer_grid_capacity]: blueprint eq:pk:cube-range,
    eq:pk:flux-lower and eq:pk:all-contact-bound.
    Choose the lower threshold before the contact and
    before the choice of band. *)
Lemma aer_grid_capacity :
    0 < eps <= 1 ->
    exists b, 1 < b /\ forall B, b <= B ->
    [ /\ 1 <= M B, 30* C0 <= pow B eps, 3 <= pow B (eps/2),
      C* H <= pow B (1/3) & C* A <= B/2 ].
Proof.
move=> ep.
have half : 0 < eps/2 <= 1 by move: ep=> /andP[lo hi]; apply/andP; split; lra.
have third : 0 < (1:R)/3 <= 1 by apply/andP; split; lra.
have [r [r1 pr]] := @aer_flux_window_range R 1 (30* C0) eps 1 1 ltr01 ep isT.
have [s [s1 ps]] := @aer_flux_window_range R 1 3 (eps/2) 1 1 ltr01 half isT.
have [t [t1 pt]] := @aer_flux_window_range R 1 (C* H) (1/3) 1 1 ltr01 third isT.
exists (Num.max (Num.max r s) (Num.max t (2*(C* A)))); split.
- by rewrite !lt_max r1.
move=> B; rewrite !ge_max=> /andP[/andP[br bs] /andP[bt ba]].
have [_ big wide _ _] := pr B br.
have [_ enough _ _ _] := ps B bs.
have [_ room _ _ _] := pt B bt.
by split=> //; lra.
Qed.
End GridCapacity.
