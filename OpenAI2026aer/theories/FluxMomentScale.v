(** OpenAI (2026), Lemma 6.2. Scaling the higher moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff RealPowerDivision
  RealPowerExponentOrder.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxMomentScale.
Variable R : realType.

Local Notation pow := (@real_power R).

(** Source for [aer_flux_moment_range]: blueprint eq:lt:p-range
    and eq:pk:moment-dilation. The choice of p depends only
    on the dimension. *)
Lemma aer_flux_moment_range (m : nat) :
    exists p : R, 2 < p <= 3 /\ m%:R*(1/2-1/p) < 1.
Proof.
pose p : R := 2+1/(m%:R+1).
have mp := ler0n R m.
have cp : (0:R) < m%:R+1 by lra.
have lo : 2 < p by rewrite /p ltrDl divr_gt0.
have hi : p <= 3.
  have le : 1/(m%:R+1) <= (1:R) by rewrite ler_pdivrMr //; lra.
  by rewrite /p; lra.
exists p; split; first by rewrite lo hi.
have pp := lt_trans (ltr0n R 2) lo.
have eqn : m%:R*(1/2-1/p) = (m%:R/(m%:R+1))/(2* p).
  rewrite /p; field.
  by rewrite ?gt_eqF // ?andbT.
have le : m%:R/(m%:R+1) <= (1:R) by rewrite ler_pdivrMr //; lra.
by rewrite eqn ltr_pdivrMr ?mulr_gt0 ?ltr0n //; lra.
Qed.

(** Source for [aer_flux_cubic_bound]: blueprint eq:pk:moment-dilation.
    The rescaled multiplier at a point of the list and the
    contribution from the distance obey the same bound. *)
Lemma aer_flux_cubic_bound (B p a z : R) :
    1 <= B -> 0 < p <= 3 -> 0 <= a -> 0 <= z -> a <= B* z ->
    pow a p <= B^+3* pow z p.
Proof.
move=> b1 /andP[pp high] an zn cap.
have bn := le_trans ler01 b1.
have pre := real_power_monotone an cap pp.
apply: le_trans pre _.
rewrite (real_power_product _ bn zn).
apply: (ler_wpM2r (real_power_nonnegative z p)).
by rewrite -(@real_power_natural_exponent R B 3 bn);
  exact (real_power_exponent_order_above_one b1 high).
Qed.

(** Source for [aer_flux_moment_distance]: blueprint eq:pk:moment-dilation.
    The power of the Lipschitz bound is combined with
    the length furnished by Lemma 2.7 before either
    factor is estimated. *)
Lemma aer_flux_moment_distance (B p z D r w X Y : R) :
    1 <= B -> 0 < p <= 3 -> 0 <= z -> 0 <= D -> 0 <= r ->
    D* r <= B* z -> w <= pow r p* Y -> 0 <= Y -> Y <= B* X ->
    pow D p* w <= B^+3* pow z p*(B* X).
Proof.
move=> b1 range zn dn rn cap moment yn vol.
apply: le_trans (ler_wpM2l (real_power_nonnegative D p) moment) _.
have cmp := aer_flux_cubic_bound b1 range (mulr_ge0 dn rn) zn cap.
rewrite (real_power_product p dn rn) in cmp.
rewrite [pow D p*_]mulrA.
have nn := le_trans (mulr_ge0 (real_power_nonnegative D p) (real_power_nonnegative r p)) cmp.
exact (le_trans (ler_wpM2r yn cmp) (ler_wpM2l nn vol)).
Qed.
End FluxMomentScale.
