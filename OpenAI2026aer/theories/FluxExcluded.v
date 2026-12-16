(** OpenAI (2026), Lemma 6.2. Estimate on the high density descendants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff RealPowerDivision.
From OpenAI2026aer Require Import IntegralCauchy FluxTruncation FluxExponent FluxCutMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxExcluded.
Variable R : realType.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere mu).

Local Notation pow := (@real_power R).

(** Source for [aer_flux_cut_add]: blueprint eq:pk:bad-flux.
    Leave two powers of L for adding the two bounds. *)
Lemma aer_flux_cut_add (L d : R) :
    2 <= L -> 0 <= d -> d/L^+10+d/L^+10 <= d/L^+8.
Proof.
move=> size dn.
have lp := lt_le_trans (ltr0n R 2) size.
have le : 2 <= L^+2.
  have l1 := le_trans (ler1n R 2) size.
  have step := ler_weXn2l l1 (leqnSn 1).
  by rewrite expr1 in step; exact (le_trans size step).
rewrite -mulrDl (_ : d+d = 2* d); last by ring.
rewrite ler_pdivrMr ?exprn_gt0 //.
rewrite (_ : L^+10 = L^+8* L^+2); last by rewrite -exprD.
rewrite [d/_*(_*_)]mulrA divfK ?gt_eqF ?exprn_gt0 // [d*_]mulrC.
exact (ler_wpM2r dn le).
Qed.

(** Source for [aer_flux_excluded]: blueprint eq:pk:bad-flux.
    The set of high density descendants may have many
    components. Only its mass and the higher moment
    of the multiplier enter this estimate. *)
Theorem aer_flux_excluded (p L z : R) (j k : nat)
    (G V q f F : X -> R) (m u v : R) :
    2 < p -> 2 <= L -> 0 < z -> (k+10)%:R <= (p-2)* j%:R ->
    m <= (L^+(j+j+10))^-1 -> u <= L^+k* pow z p ->
    int q m -> int f u -> int F v ->
    ae [set x | [ /\ 0 <= G x, 0 <= V x, G x <= q x,
      G x* pow (V x) p <= f x & F x <= G x*(V x)^+2 ]] ->
    v <= z^+2/L^+8.
Proof.
move=> p2 size zp rate small moment iq iu iv cap.
have lp := lt_le_trans (ltr0n R 2) size.
have hpos := mulr_gt0 (exprn_gt0 j lp) zp.
have pre := aer_flux_excluded_moment mm p2 hpos iq iu iv cap.
have lo := aer_flux_cut_mass z lp small.
have hi := aer_flux_cut_tail (le_trans (ler1n R 2) size) zp rate moment.
exact (le_trans (le_trans pre (lerD lo hi)) (aer_flux_cut_add size (sqr_ge0 z))).
Qed.
End FluxExcluded.
