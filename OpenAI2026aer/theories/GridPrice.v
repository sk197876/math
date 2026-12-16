(** OpenAI (2026), Lemma 6.3. Comparison with the mass of the contacts. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridPrice.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

(** Source for [aer_grid_price]: blueprint eq:pk:all-contact-bound.
    The factor qC is fixed before F is chosen. It can
    therefore be bounded by F in this inequality. *)
Lemma aer_grid_price (q : nat) (C F w d : R) :
    0 < d -> 2 <= F -> C* q%:R <= F -> 2* F^+3 <= w ->
    C*(q%:R* E (-w)* d) < E (-(2* F))* d.
Proof.
move=> dp f2 small large.
rewrite !mulrA (ltr_pM2r dp).
have f1 : 1 <= F by lra.
have fp : 0 < F by lra.
have sq : 2* F <= F^+2 by rewrite expr2 ler_pM2r.
have cb : F^+2 <= F^+3 by rewrite exprS; apply: ler_peMl=> //; exact: sqr_ge0.
have ex : C* q%:R <= E F by have := real_exponential_tangent laws F; lra.
apply: le_lt_trans (ler_wpM2r (ltW (real_exponential_positive laws (-w))) ex) _.
by rewrite -(real_exponential_add laws) (real_exponential_strict_order laws); lra.
Qed.

(** Source for [aer_grid_first_level]: blueprint ex:new-band-spacing.
    Replace the tenth root in the choice of bands by
    the eighth root used to count cubes. *)
Lemma aer_grid_first_level (b B : R) :
    1 < b -> b <= B -> pow b (1/10) <= pow B (1/8).
Proof.
move=> b1 up.
have bp := lt_trans ltr01 b1.
have bp' := lt_le_trans bp up.
have ln := (real_logarithm_order bp bp').
have pos : 0 < RealExponential.logarithm b.
  by rewrite -(real_exponential_strict_order laws)
    (real_exponential_zero laws) (real_exponential_logarithm laws bp).
by rewrite (real_power_positive_base _ bp) (real_power_positive_base _ bp')
  real_exponential_order; rewrite -ln in up; lra.
Qed.
End GridPrice.
