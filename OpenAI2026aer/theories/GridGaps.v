(** OpenAI (2026), Lemma 6.3. Allocation of the level gap. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy GridLength.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridGaps.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation pow := (@real_power R).

(** Source for [aer_grid_jump_factor]: blueprint
    eq:pk:packed-witnesses. Reserve half the level gap
    for the increase in density along a chain. *)
Lemma aer_grid_jump_factor (w W L : R) :
    64 <= w -> w^+2 <= W -> L^+10 <= w ->
    E (W/2)* L^+10 <= E W.
Proof.
move=> size gap cost.
have wide := le_trans (aer_grid_square_large size) gap.
have ep := ltW (real_exponential_positive laws (W/2)).
have cmp : L^+10 <= E (W/2) by have := real_exponential_tangent laws (W/2); lra.
by apply: le_trans (ler_wpM2l ep cmp) _;
  rewrite -(real_exponential_add laws) real_exponential_order; lra.
Qed.

(** Source for [aer_grid_gap_factor]: blueprint
    eq:pk:abstract-packing. A fixed power of L and
    the factor allowed for a decrease fit inside
    the reserved increase in density. *)
Lemma aer_grid_gap_factor (w W L : R) (k : nat) :
    64 <= w -> w^+2 <= W -> 1 < L -> L^+10 <= w ->
    4* k%:R <= w -> L^+k* E (W/4) <= E (W/2).
Proof.
move=> size gap big cost bound.
have lp := lt_trans ltr01 big.
have wn := le_trans (ler0n R 64) size.
have le : L <= w.
  have cmp := ler_weXn2l (ltW big) (isT : (1 <= 10)%N).
  by rewrite expr1 in cmp; exact (le_trans cmp cost).
have upper : L <= E w by have := real_exponential_tangent laws w; lra.
have ep := ltW (real_exponential_positive laws (W/4)).
have step := lerXn2r k (ltW lp) (le_trans (ltW lp) upper) upper.
apply: le_trans (ler_wpM2r ep step) _.
have width := ler_wpM2r wn bound.
rewrite -real_exponential_natural_multiple -(real_exponential_add laws) real_exponential_order.
rewrite -mulrA in width; rewrite expr2 in gap.
by lra.
Qed.
End GridGaps.
