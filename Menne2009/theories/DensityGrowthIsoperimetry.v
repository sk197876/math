(** Menne (2009), 2.5, p. 256. Apply the isoperimetric
    inequality of 2.2 to the open-ball restriction. Dividing by
    the positive nth root of the mass gives the differential
    inequality in the variant of Allard's proof of 8.3. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal lra ring.
From Federer Require Import RealPower RealPowerNaturalHausdorff RealCurveDerivativeUP
  MeasureAlmostUP MeasureAlmostBasic LebesgueScalarMeasure.
From Menne2009 Require Import DensityGrowthFromDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityGrowthIsoperimetry.
Variables (R : realType) (n : nat).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation nR := (n.+1%:R : R).
Local Notation root w := (real_power w nR^-1).

Lemma menne2009_2_5_isoperimetric_arithmetic (gamma epsilon w variation v : R) :
  0 < gamma -> 0 < w ->
  w <= gamma*root w*variation -> variation <= epsilon*(root w)^+n+v ->
  (gamma^-1-epsilon)*(root w)^+n <= v.
Proof.
move=> gamma0 w0 iso shell.
have n0 : 0 < nR by rewrite ltr0n.
have root0 : 0 < root w := real_power_strictly_positive _ w0.
have power : (root w)^+n.+1 = w.
  rewrite -(@real_power_natural_exponent R (root w) n.+1 (ltW root0)).
  have inv0 : 0 < nR^-1 by rewrite invr_gt0.
  rewrite (@real_power_positive_iterate R w nR^-1 nR (ltW w0) inv0 n0).
  by rewrite mulVf ?gt_eqF // (real_power_one_exponent (ltW w0)).
have quotient : (root w)^+n/gamma <= variation.
  rewrite ler_pdivrMr //.
  rewrite -(ler_pM2r root0) -exprSr power.
  have commute : variation*gamma*root w = gamma*root w*variation by ring.
  by rewrite commute.
have h := le_trans quotient shell.
rewrite mulrBl lerBlDr.
by move: h; rewrite [(root w)^+n*gamma^-1]mulrC [(epsilon*_)+v]addrC.
Qed.

Theorem menne2009_2_5_density_growth_from_restrictions
    (mass : R -> R) (r gamma epsilon : R) :
  0 < r -> 0 < gamma -> 0 < epsilon < gamma^-1 ->
  (forall t, 0 <= mass t) ->
  (forall s t, s <= t -> mass s <= mass t) ->
  (forall t, 0 < t < r -> 0 < mass t) ->
  measure_almost_everywhere_on L [set t | 0 < t < r] [set t |
    exists v variation, has_real_curve_derivative mass t v /\
      mass t <= gamma*root (mass t)*variation /\ variation <= epsilon*(root (mass t))^+n+v] ->
  (((gamma^-1-epsilon)/nR)*r)^+n.+1 <= mass r.
Proof.
move=> r0 g0 /andP [_ lt_gamma] mass0 mass_mono positive local.
have c0 : 0 < gamma^-1-epsilon by rewrite subr_gt0.
apply: (@menne2009_2_5_density_growth R n mass r (gamma^-1-epsilon)
  r0 c0 mass0 mass_mono positive).
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono (@lebesgue_scalar_is_measure R) _
  ((measure_almost_everywhere_on_implication _ _ _).1 local)).
move=> t at_t tr.
have [v [variation [diff [iso shell]]]] := at_t tr.
by exists v; split=> //; exact: (@menne2009_2_5_isoperimetric_arithmetic
  gamma epsilon (mass t) variation v g0 (@positive t tr) iso shell).
Qed.

End DensityGrowthIsoperimetry.
