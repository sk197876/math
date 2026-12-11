(** Gilbarg and Trudinger (2001), (7.45), p. 164.
    Hölder's inequality controls subtraction of the mean during
    passage from the classical inequality to weak gradients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealNormUP NormMetric ConjugateExponents RealPower RealPowerSuccessor
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralAbsolute MeasureIntegralUniqueness MeasureIntegralComparison
  SummableRealFunctionUP SummableRealArithmetic MeasureNonnegativeIntegral
  PartialFunctionUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  TotalScalarPairing FiniteMeasureBoundedNorm MeasurableTotalBasic RealTotalCharacteristicBounds.
From GT2001 Require Import PotentialLpHolder SobolevLonePassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanCentering.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variables (mass p : R).
Hypotheses (hMass : 0 < mass) (hMassE : mu setT = mass%:E) (hp : 1 <= p).
Local Notation L f := (total_scalar_lp mu p%:E f).
Local Notation N f := (finite_total_scalar_lp_norm mu p%:E f).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ST := (real_norm_metric_space (scalar_absolute_value_norm R)).
Local Notation q := (finite_conjugate_exponent p).
Local Notation C c := (fun _ : X => (c:R)).

Local Lemma gt_7_45_constant_norm c :
  L (C c) /\ N (C c) = `|c|*real_power mass p^-1.
Proof.
have hMeas := @measurable_total_constant R X [the topologicalType of ST] mu hm c.
have hInt := @finite_measure_constant_integral R X mu hm mass (real_power `|c| p) hMassE.
have hConst : Int (C (real_power `|c| p)) (real_power `|c| p*mass).
  apply: (measure_integral_graph_equivalent _ hInt)=> x z.
  by rewrite real_total_integrand_graph.
have [hL hEq] := @gt_scalar_lp_of_power R X mu hm p (C c)
  (real_power `|c| p*mass) hp (mulr_ge0 (real_power_nonnegative _ _) (ltW hMass)) hMeas hConst.
split; first exact hL.
rewrite hEq real_power_product ?real_power_nonnegative ?ltW //.
by rewrite real_power_root_cancel ?normr_ge0 //; exact: lt_le_trans ltr01 hp.
Qed.

Local Lemma gt_7_45_integral_centering_bound (f : X -> R) a :
  L f -> Int f a -> `|a| <= real_power mass (1-p^-1)*N f.
Proof.
move=> hf ha.
case: (ltP (1:R) p)=> hp'; last first.
- have ep : p = 1 by apply/eqP; rewrite eq_le hp hp'.
  subst p.
  have hC := @measurable_total_constant R X [the topologicalType of ST] mu hm 1.
  have hOne : measure_almost_everywhere mu [set x : X | `|(1:R)| <= 1].
    apply: (@measure_almost_everywhere_mono R X mu hm setT _ _ (measure_almost_everywhere_true hm)).
    by move=> x _; rewrite /= normr1 lexx.
  have [i [hi hB]] := @total_scalar_pairing_bounded_factor R X mu hm f (C 1) 1 hf hC ler01 hOne.
  have e : (fun x => f x*1) = f by apply: funext=> x; rewrite mulr1.
  rewrite e in hi.
  have -> : a = i := EFin_inj (measure_integral_unique ha hi).
  rewrite invr1 subrr real_power_zero_exponent mul1r.
  by move: hB; rewrite mul1r.
have [a' [ha' hA']] := @gt_7_5_finite_mass_lone_bound R X mu hm p hp' mass f (ltW hMass) hMassE hf.
have [b [hb hAbs]] := @measure_integral_absolute_bound R X mu hm _ _ ha.
have hEq : b = a'%:E.
  apply: (measure_integral_unique hb _).
  apply: (measure_integral_graph_equivalent _ ha')=> x t.
  rewrite real_total_integrand_graph; split.
  - move=> ht; exists (f x)%:E; split; first by rewrite real_total_integrand_graph.
    by rewrite abse_EFin.
  move=> [z [hz ht]].
  move: hz; rewrite real_total_integrand_graph=> hz.
  by rewrite -hz abse_EFin in ht.
rewrite hEq abse_EFin lee_fin in hAbs.
have hExp : 1-p^-1 = q^-1.
  have h := finite_conjugate_exponent_reciprocals hp'.
  by rewrite -h [p^-1+q^-1]addrC addrK.
rewrite hExp.
exact: le_trans hAbs (le_trans (ler_norm a') hA').
Qed.

(** Source for [gt_7_45_centered_error]: the Lp approximation of
    the centred function in (7.45). Both means use the same domain. *)
Theorem gt_7_45_centered_error (u v : X -> R) a b :
  L (fun x => u x-v x) -> Int u a -> Int v b ->
  L (fun x => (u x-a/mass)-(v x-b/mass)) /\
  N (fun x => (u x-a/mass)-(v x-b/mass)) <= 2*N (fun x=>u x-v x).
Proof.
move=> hErr hU hV.
pose d := (a-b)/mass.
pose f x := u x-v x.
have hI := @real_total_integral_subtract R X mu hm u v a b hU hV.
have hA := gt_7_45_integral_centering_bound hErr hI.
have [hLd hNd] := gt_7_45_constant_norm (-d).
have hN : N (C (-d)) <= N f.
  rewrite hNd normrN /d normrM normfV (ger0_norm (ltW hMass)).
  have h0 := real_power_nonnegative mass p^-1.
  have hInv : 0 <= mass^-1 by rewrite invr_ge0; exact: ltW hMass.
  have hMul := @ler_wpM2r R (mass^-1) hInv _ _ hA.
  have hMul' := @ler_wpM2r R _ h0 _ _ hMul.
  have hFact :
      real_power mass (1-p^-1) * N f * mass^-1 * real_power mass p^-1 =
      N f * (mass^-1 * (real_power mass (1-p^-1)*real_power mass p^-1)) by ring.
  have hPow : real_power mass (1-p^-1)*real_power mass p^-1 = mass.
    rewrite -(@real_power_add_exponents_positive R mass (1-p^-1) p^-1 hMass) subrK.
    exact: real_power_one_exponent (ltW hMass).
  rewrite hFact hPow (mulVf (lt0r_neq0 hMass)) mulr1 in hMul'.
  exact hMul'.
have e : (fun x => (u x-a/mass)-(v x-b/mass)) =
    (fun x => f x + C (-d) x).
  apply: funext=> x; rewrite /f /d; ring.
rewrite e.
split.
- exact: (@total_scalar_lp_add R X mu hm p%:E _ _ hErr hLd).
have hT := function_seminorm_triangle (@finite_total_scalar_lp_norm_laws R X mu hm p%:E) hErr hLd.
apply: le_trans hT _.
have h := lerD (lexx (N f)) hN.
by rewrite -mulr2n -mulr_natr [N f*2]mulrC in h.
Qed.
End MeanCentering.
