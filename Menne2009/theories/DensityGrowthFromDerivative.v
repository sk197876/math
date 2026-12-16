(** Menne (2009), 2.5, p. 256. In the variant of Allard 8.3, the
    differential inequality for the mass of a ball gives a lower
    derivative bound for its positive nth root, which is monotone. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal lra.
From Federer Require Import RealPower RealPowerNaturalHausdorff
  RealCurveDerivativeUP RealCurveDerivativeLaws BoundaryRectifiabilityMonotone
  MeasureAlmostUP MeasureAlmostBasic LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityGrowth.
Variables (R : realType) (n : nat).
Variable mass : R -> R.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation nR := (n.+1%:R : R).
Local Notation root t := (real_power (mass t) nR^-1).

(** The calculus step of the lower mass estimate in 2.5. The
    derivative bound is stated in terms of the nth root to make the
    remaining factor an ordinary natural power, including dimension one. *)
Theorem menne2009_2_5_density_growth (r c : R) :
  0 < r -> 0 < c -> (forall t, 0 <= mass t) ->
  (forall s t, s <= t -> mass s <= mass t) ->
  (forall t, 0 < t < r -> 0 < mass t) ->
  measure_almost_everywhere_on L [set t | 0 < t < r] [set t |
    exists v, has_real_curve_derivative mass t v /\ c * root t ^+ n <= v] ->
  ((c/nR)*r)^+n.+1 <= mass r.
Proof.
move=> r0 c0 mass0 monotone_mass positive derivative.
have n0 : 0 < nR by rewrite ltr0n.
pose g t := root t.
have root0 t : 0 <= g t := real_power_nonnegative _ _.
have power t : g t ^+ n.+1 = mass t.
  rewrite /g -real_power_natural_exponent ?real_power_nonnegative //.
  rewrite (real_power_positive_iterate (mass0 t)) ?invr_gt0 //.
  by rewrite mulVf ?pnatr_eq0 // real_power_one_exponent.
have mono_g s t : s <= t -> g s <= g t.
  move=> st; have inv0 : 0 < nR^-1 by rewrite invr_gt0.
  exact (@real_power_monotone R (mass s) (mass t) nR^-1 (mass0 s) (@monotone_mass s t st) inv0).
have root_pos t : 0 < t < r -> 0 < g t.
  move=> t_range; case: (ltP 0 (g t))=> // nonpositive.
  have zero : g t = 0 by apply/eqP; rewrite eq_le nonpositive root0.
  by move: (positive t t_range); rewrite -power zero exprS mul0r ltxx.
have lower : (c/nR)*r <= g r.
  apply: contrapT=> /negP; rewrite -ltNge=> too_small.
  have too_low : g r-g 0 < c/nR*r.
    apply: le_lt_trans _ too_small; by rewrite lerBlDr lerDl root0.
  have [t [v [tr [at_t [diff smaller]]]]] := monotone_derivative_below_slope mono_g
    ((measure_almost_everywhere_on_implication _ _ _).1 derivative) r0 too_low.
  have [w [mass_diff lower_mass]] := at_t tr.
  have rel := real_curve_power_derivative n.+1 diff.
  have powerE : (fun t => g t ^+ n.+1) = mass by apply: funext=> x; exact: power.
  rewrite powerE in rel.
  have dw : w = v*(nR*g t ^+ n) := punctured_real_limit_unique mass_diff rel.
  have pos := exprn_gt0 n (root_pos t tr).
  have coeff : 0 < nR*g t^+n by rewrite mulr_gt0.
  have bound : v*(nR*g t^+n) < (c/nR)*(nR*g t^+n) by rewrite (ltr_pM2r coeff).
  have simplify : (c/nR)*(nR*g t^+n) = c*g t^+n.
    by rewrite mulrA divfK ?gt_eqF.
  by rewrite -dw simplify ltNge lower_mass in bound.
rewrite -power.
apply: lerXn2r; last exact: lower.
- by rewrite nnegrE mulr_ge0 ?divr_ge0 ?ltW.
- by rewrite nnegrE; exact: root0.
Qed.

End DensityGrowth.
