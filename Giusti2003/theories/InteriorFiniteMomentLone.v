(** Giusti (2003), section 10.2, decomposition before
    Proposition 10.2. The compact-domain quadratic Sobolev
    comparison has summable coordinates, as needed for its
    distributional representative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureIntegralUP
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  RealPower RealPowerNaturalHausdorff.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import StampacchiaFiniteMeasureInclusion BoundaryTangentialGradientMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem giusti_10_32_scalar_quadratic_to_integrable (R : realType) (E : choiceType)
    (mu : set E -> \bar R) (hm : is_measure mu) (m : R) (f : E -> R) :
  0 <= m -> mu setT=m%:E -> total_scalar_lp mu (2:R)%:E f ->
  total_scalar_lp mu 1%E f.
Proof.
move=> hm0 hmE hf.
have [hI _] := @giusti_10_3_scalar_lp_quadratic_moment R E mu hm f hf.
have e : (fun x => real_power (Num.norm (f x)) 2) = fun x => (f x)^+2.
  by apply: funext=> x; rewrite real_power_natural_exponent ?normr_ge0 // -normrX (ger0_norm (sqr_ge0 _)).
have [q [hq0 [hq _]]] := @giusti_2_14_lower_moment_bound R E mu hm
  (fun x => Num.norm (f x)) m 1 2 _ hm0 hmE ltr01 ltac:(by rewrite ltr1n)
  (fun x => normr_ge0 _) (eq_ind_r (fun v => is_measure_integral mu (real_total_integrand v) _) hI e).
have [h _] := @gt_scalar_lp_of_power R E mu hm 1 f q (lexx _) hq0 hf.2.1 hq.
exact h.
Qed.
