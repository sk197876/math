(** OpenAI (2026), Lemma 6.3. Length and price of the selected chains. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy WitnessSize.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridLength.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation pow := (@real_power R).

(** Source for [aer_grid_square_large]: blueprint eq:pk:packed-witnesses.
    Record the factor needed to absorb the logarithm and
    the linear terms in the estimate of the decreasing
    branches. *)
Lemma aer_grid_square_large (w : R) :
    64 <= w -> 64* w <= w^+2.
Proof.
move=> size; have wn := le_trans (ler0n R 64) size.
by rewrite expr2; exact (ler_wpM2r wn size).
Qed.

(** Source for [aer_grid_length]: blueprint pk:completion.
    Take a common number of steps for all the centres
    of a band. The number of shifts is d. *)
Theorem aer_grid_length (w : R) (d : nat) :
    64 <= w -> 2* d%:R <= w ->
    exists n : nat, 2* w^+2 <= n%:R /\ ((d* n)%:R:R) < w^+4/8.
Proof.
move=> size grids.
have sq := aer_grid_square_large size.
have start : 1 <= 2* w^+2 by lra.
have [n /andP[lo hi]] := aer_witness_number start.
exists n; split=> //.
have wp := lt_le_trans (ltr0n R 64) size.
have sp := exprn_gt0 2 wp.
rewrite natrM.
apply: le_lt_trans (ler_wpM2l (ler0n R d) hi) _.
have le : 32* d%:R < w^+2 by have := ler0n R d; lra.
rewrite ltr_pdivlMr ?ltr0n //.
rewrite (_ : d%:R*(2*(2* w^+2))*8 = (32* d%:R)* w^+2); last by ring.
rewrite (_ : w^+4 = w^+2* w^+2); last by ring.
by rewrite ltr_pM2r.
Qed.

(** Source for [aer_grid_loss]: blueprint eq:pk:abstract-packing.
    Compare the product of the surviving fractions with
    the exponential. *)
Lemma aer_grid_loss (L w : R) (n : nat) :
    1 < L -> 0 <= w -> L^+10 <= w -> 2* w^+2 <= n%:R ->
    (1-(L^+10)^-1)^+n <= E (-(2* w)).
Proof.
move=> big wn price large.
have lp := lt_trans ltr01 big.
have vp := exprn_gt0 10 lp.
have v1 := ler_weXn2l (ltW big) (leq0n 10).
rewrite expr0 in v1.
have nn : 0 <= 1-(L^+10)^-1.
  by rewrite subr_ge0 -[X in X <= _]mul1r ler_pdivrMr // mul1r.
have tangent := real_exponential_tangent laws (-((L^+10)^-1)).
apply: le_trans (lerXn2r n nn (ltW (real_exponential_positive laws _)) tangent) _.
rewrite -real_exponential_natural_multiple real_exponential_order mulrN lerN2.
rewrite ler_pdivlMr //.
apply: le_trans _ large.
by rewrite expr2 mulrA; exact (ler_wpM2l (mulr_ge0 (ler0n R 2) wn) price).
Qed.
End GridLength.
