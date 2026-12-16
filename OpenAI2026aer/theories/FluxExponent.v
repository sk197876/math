(** OpenAI (2026), Lemma 6.2. Choosing the height threshold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff RealPowerDivision.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxExponent.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_flux_exponent]: blueprint eq:pk:bad-flux.
    The integer j gives the height threshold in units of
    the square root of the density. Choose j before the
    exponent in the definition of the excluded set. *)
Lemma aer_flux_exponent (p : R) (k : nat) :
    2 < p -> exists j : nat, (k+10)%:R <= (p-2)* j%:R.
Proof.
move=> p2.
have gap : 0 < p-2 by rewrite subr_gt0.
pose a := (k+10)%:R/(p-2).
have pos : 0 <= a by rewrite divr_ge0 ?ler0n ?ltW.
exists (Num.Def.archi_bound a).
have bound := ltW (archi_boundP pos).
by rewrite /a ler_pdivrMr // mulrC in bound.
Qed.

(** Source for [aer_flux_threshold_power]: blueprint eq:pk:bad-flux.
    The positive power p minus two offsets the loss in
    the higher moment. *)
Lemma aer_flux_threshold_power (p L : R) (j k : nat) :
    1 <= L -> (k+10)%:R <= (p-2)* j%:R ->
    L^+(k+10) <= pow (L^+j) (p-2).
Proof.
move=> l1 rate.
have lp := lt_le_trans ltr01 l1.
have ln : 0 <= Lg L by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
rewrite (real_power_positive_base _ (exprn_gt0 j lp)).
have eqn n : L^+n = E (n%:R* Lg L)
  by rewrite real_exponential_natural_multiple (real_exponential_logarithm laws lp).
by rewrite !eqn (real_logarithm_exponential laws) real_exponential_order
  mulrA; exact (ler_wpM2r ln rate).
Qed.

(** Source for [aer_flux_moment_factor]: blueprint eq:pk:bad-flux.
    The powers of the density cancel without a lower bound
    on the radius. *)
Lemma aer_flux_moment_factor (p z : R) :
    0 < z -> pow z p = z^+2* pow z (p-2).
Proof.
move=> zp.
by rewrite -(real_power_two (ltW zp)) -real_power_add_exponents_positive // addrC subrK.
Qed.
End FluxExponent.
