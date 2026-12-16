(** OpenAI (2026), Lemma 6.2. The multiplier and the distance from a list. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  RealPowerSumBound GrassmannAbbreviations EuclideanInnerProduct InnerNorm.
From OpenAI2026aer Require Import IntegralCauchy NormalList.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxMultiplier.
Variable R : realType.

Variables (j q : nat) (qp : (0 < q)%N).
Local Notation Z := (R_n R j).
Local Notation N := (inner_norm (@euclidean_inner_productP R j)).
Local Notation dist := (@aer_list_distance R j q qp).
Local Notation pow := (@real_power R).

(** Source for [aer_flux_multiplier]: blueprint eq:pk:moment-dilation.
    Apply the Lipschitz bound at a nearest entry of the list. *)
Lemma aer_flux_multiplier (u : 'I_q -> Z) (M : Z -> R) (D b : R) :
    (forall x y, M x <= M y+D* N (x-y)) ->
    (forall i, M (u i) <= b) ->
    forall x, M x <= b+D* dist u x.
Proof.
move=> lip bound x.
have [i [eqn _]] := aer_list_nearest qp u x.
by rewrite eqn; exact (le_trans (lip _ (u i)) (lerD (bound i) (lexx _))).
Qed.

(** Source for [aer_flux_multiplier_power]: blueprint
    eq:pk:moment-dilation. The coefficient G may be zero
    anywhere outside the excluded part of the cube. *)
Lemma aer_flux_multiplier_power (p D b G c : R) (u : 'I_q -> Z) (M : Z -> R) x :
    0 < p -> 0 <= D -> 0 <= b -> 0 <= G <= c ->
    0 <= M x -> (forall y z, M y <= M z+D* N (y-z)) ->
    (forall i, M (u i) <= b) ->
    G* pow (M x) p <=
      c* pow 2 p*(pow b p+pow D p* pow (dist u x) p).
Proof.
move=> pp dn bn /andP[gn gc] mn lip entries.
have nn : 0 <= dist u x.
  have [i [eqn _]] := aer_list_nearest qp u x.
  by rewrite eqn; exact: inner_norm_nonnegative.
have cap := aer_flux_multiplier lip entries x.
have cmp := real_power_monotone mn cap pp.
have step := le_trans cmp (real_power_sum_bound pp bn (mulr_ge0 dn nn)).
rewrite (real_power_product _ dn nn) in step.
rewrite -mulrA.
exact (le_trans (ler_wpM2r (real_power_nonnegative _ _) gc)
  (ler_wpM2l (le_trans gn gc) step)).
Qed.
End FluxMultiplier.
