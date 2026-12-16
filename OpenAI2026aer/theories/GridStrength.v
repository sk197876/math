(** OpenAI (2026), Section 6. Strength of a witness. *)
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

Section GridStrength.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

Variables (C0 B eps : R).
Local Notation theta := ((100* C0)^-1).
Local Notation L := (pow B eps).

(** Source for [aer_grid_half_price]: blueprint eq:pk:flux-lower.
    A witness for one well uses half of the exponent
    available for estimating the mixed term. *)
Lemma aer_grid_half_price :
    0 < B -> 3 <= pow B (eps/2) ->
    3/L <= pow B (-(eps/2)).
Proof.
move=> bp size.
set u := pow B (eps/2).
have pos : 0 < u := lt_le_trans (ltr0n R 3) size.
have sq : L = u^+2.
  rewrite /u expr2 !(real_power_positive_base _ bp) -(real_exponential_add laws).
  by congr E; field.
have neg : pow B (-(eps/2)) = u^-1.
  by rewrite /u !(real_power_positive_base _ bp) mulNr real_exponential_negative_inverse.
have eqn : u^-1*u^+2 = u by field; rewrite (gt_eqF pos).
rewrite sq neg ler_pdivrMr ?exprn_gt0 // eqn.
exact size.
Qed.

(** Source for [aer_grid_strength]: blueprint eq:pk:flux-lower
    and eq:pk:multi-witness, eq:pk:single-witness. *)
Theorem aer_grid_strength (multi : bool) (I D H : R) :
    1 <= C0 -> 0 < B -> 30* C0 <= L -> 3 <= pow B (eps/2) ->
    0 <= I ->
    (if multi then (10* C0)^-1 else pow B (-(eps/2)))* I <= D ->
    (multi -> H <= theta* I) -> (multi = false -> H = 0) ->
    3*(I/L) <= D /\ 10* H <= D.
Proof.
move=> one bp big size inn low good single.
have cp := lt_le_trans ltr01 one.
have lp := lt_le_trans (mulr_gt0 (ltr0n R 30) cp) big.
have frac : 3/L <= (10* C0)^-1.
  rewrite ler_pdivrMr // mulrC ler_pdivlMr ?mulr_gt0 //.
  by rewrite [leLHS]mulrA -natrM.
have eqn : 3*(I/L) = 3/L* I by ring.
rewrite eqn.
case: multi low good single=> /= low good single.
- split; first exact (le_trans (ler_wpM2r inn frac) low).
  have edge : 10* theta = (10* C0)^-1 by field; rewrite (gt_eqF cp).
  have hi := ler_wpM2l (ler0n R 10) (good isT).
  by rewrite mulrA edge in hi; exact (le_trans hi low).
have hi := le_trans (ler_wpM2r inn (aer_grid_half_price bp size)) low.
split=> //; rewrite (single erefl) mulr0.
exact (le_trans (mulr_ge0 (divr_ge0 (ler0n R 3) (ltW lp)) inn) hi).
Qed.
End GridStrength.
