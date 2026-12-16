(** OpenAI (2026), Lemma 6.3. The number of density intervals and their price. *)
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

Section GridBins.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation pow := (@real_power R).

(** Source for [aer_grid_bins]: blueprint eq:pk:cube-range
    and eq:pk:packed-witnesses. The density range is
    covered by N intervals of ratio exp(1). *)
Lemma aer_grid_bins (L w B : R) (N : nat) :
    0 < L -> L^+10 <= w -> w <= B -> 2* B <= N%:R ->
    L^+2* E (-B) < E (-(2* B))/L^+8*(E 1)^+N.
Proof.
move=> lp cost le high.
have cmp : L^+10 < E B.
  by have t := real_exponential_tangent laws B; lra.
rewrite [E _/L^+8*_]mulrAC ltr_pdivlMr ?exprn_gt0 // mulrAC.
rewrite -exprD -real_exponential_natural_multiple.
have start : L^+10* E (-B) < E B* E (-B).
  by rewrite ltr_pM2r //; exact (real_exponential_positive laws _).
apply: lt_le_trans start _.
by rewrite -!(real_exponential_add laws) real_exponential_order; lra.
Qed.

(** Source for [aer_grid_retrace_price]: blueprint
    eq:pk:packed-witnesses. The denominator for the
    branches with a decrease is exp(W/4). *)
Lemma aer_grid_retrace_price (w W B : R) (N : nat) :
    0 < B -> 64 <= w -> log0 B <= 8* w -> w^+2 <= W ->
    N%:R <= 2*(2* B) ->
    N%:R*(E 1/E (W/4)) <= E (-(2* w)).
Proof.
move=> bp size logb gap limit.
have wide := le_trans (aer_grid_square_large size) gap.
have ep := real_exponential_positive laws 1.
have fp := real_exponential_positive laws (W/4).
have four : (4:R) <= E 4 by have := real_exponential_tangent laws (4:R); lra.
have step : N%:R <= E (4+log0 B).
  rewrite (real_exponential_add laws) (real_exponential_logarithm laws bp).
  apply: le_trans limit _; rewrite (_ : 2*(2* B) = 4* B); last by ring.
  exact (ler_wpM2r (ltW bp) four).
apply: le_trans (ler_wpM2r (ltW (divr_gt0 ep fp)) step) _.
by rewrite mulrA ler_pdivrMr // -!(real_exponential_add laws)
  real_exponential_order; lra.
Qed.

(** Source for [aer_grid_packing_price]: blueprint
    eq:pk:packed-witnesses. The number d of grids does
    not depend on B. *)
Lemma aer_grid_packing_price (x y w : R) (d : nat) :
    x <= E (-(2* w)) -> y <= E (-(2* w)) -> 2* d%:R <= w ->
    d%:R*(x+y) <= E (-w).
Proof.
move=> a b size.
apply: le_trans (ler_wpM2l (ler0n R d) (lerD a b)) _.
rewrite (_ : d%:R*(E (-(2* w))+E (-(2* w))) = 2* d%:R* E (-(2* w))); last by ring.
have cap : 2* d%:R <= E w by have := real_exponential_tangent laws w; lra.
by apply: le_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) cap) _;
  rewrite -(real_exponential_add laws) real_exponential_order; lra.
Qed.
End GridBins.
