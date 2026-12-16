(** OpenAI (2026), Lemma 6.2. Two estimates at the height threshold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff RealPowerDivision.
From OpenAI2026aer Require Import IntegralCauchy FluxExponent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxCutMass.
Variable R : realType.

Local Notation pow := (@real_power R).

(** Source for [aer_flux_cut_mass]: blueprint eq:pk:bad-mass
    and eq:pk:bad-flux. For heights below the threshold,
    cancel the square of its scale against the bound for
    the measure of the excluded set. *)
Lemma aer_flux_cut_mass (L z m : R) (j : nat) :
    0 < L -> m <= (L^+(j+j+10))^-1 ->
    (L^+j* z)^+2* m <= z^+2/L^+10.
Proof.
move=> lp small.
apply: (le_trans (ler_wpM2l (sqr_ge0 (L^+j* z)) small)).
rewrite exprMn [(L^+j)^+2]expr2 -exprD [L^+(j+j+10)]exprD invfM.
by rewrite [L^+(j+j)*_]mulrC -!mulrA [L^+(j+j)*_]mulrA
    mulfV ?gt_eqF ?exprn_gt0 // mul1r.
Qed.

(** Source for [aer_flux_cut_tail]: blueprint eq:pk:bad-flux.
    For larger heights, use the extra power in the local
    moment estimate. *)
Lemma aer_flux_cut_tail (L z p u : R) (j k : nat) :
    1 <= L -> 0 < z -> (k+10)%:R <= (p-2)* j%:R ->
    u <= L^+k* pow z p ->
    (pow (L^+j* z) (p-2))^-1* u <= z^+2/L^+10.
Proof.
move=> l1 zp rate bound.
have lp := lt_le_trans ltr01 l1.
have jp := exprn_gt0 j lp.
have cap := aer_flux_threshold_power l1 rate.
have pos := real_power_strictly_positive (p-2) (mulr_gt0 jp zp).
rewrite mulrC ler_pdivrMr //.
apply: le_trans bound _.
rewrite (real_power_product _ (ltW jp) (ltW zp)).
have cmp := ler_wpM2r (real_power_nonnegative z (p-2)) cap.
apply: le_trans _ (ler_wpM2l (divr_ge0 (sqr_ge0 z) (exprn_ge0 10 (ltW lp))) cmp).
rewrite (aer_flux_moment_factor p zp) exprD.
have eqn : z^+2/L^+10*(L^+k* L^+10* pow z (p-2)) = L^+k*(z^+2* pow z (p-2)).
  field; exact (lt0r_neq0 lp).
by rewrite eqn.
Qed.
End FluxCutMass.
