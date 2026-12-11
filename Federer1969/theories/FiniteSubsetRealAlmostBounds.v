(** Federer (1969), 4.1.31, p. 390:
    the original scalar ball means inherit
    bounds that hold almost everywhere.
    The actual finite subset integral is
    retained, using 2.4.4(5), p. 82. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialFunctionExtensionality MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP
  RestrictedIntegralIdentity FiniteMeasureBoundedNorm
  NonnegativeSubsetIntegralComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [finite_subset_real_almost_constant_bounds]:
    integrate the local lower and upper
    bounds in the pointwise orientation
    postscript of 4.1.31, p. 390,
    by the original integral comparison.
    Neither bound must be nonnegative. *)
Theorem finite_subset_real_almost_constant_bounds
    (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (A : set X) (u : X -> R) (mass J lo hi : R) :
  measure_measurable mu A -> mu A = mass%:E ->
  measure_almost_everywhere_on mu A [set x | lo <= u x <= hi] ->
  is_measure_subset_integral mu A (real_total_integrand u) J%:E ->
  lo * mass <= J <= hi * mass.
Proof.
move=> hA hMass hBound hJ.
pose nu := measure_restrict mu A.
have hNu := measure_restrict_is_measure hm A.
have hTotal : nu setT = mass%:E.
  by rewrite /nu /measure_restrict setIT hMass.
have hTotalGraph : real_total_integrand u =
    partial_function_total (fun x : X=>(u x)%:E).
  apply: partial_function_graph_extensionality=> x z.
  exact: real_total_integrand_graph.
rewrite hTotalGraph in hJ.
have hConstant (c : R) : is_measure_subset_integral mu A
    (partial_function_total (fun _ : X => (c%:E : extended_real_line R))) (c * mass)%:E.
  have hRestricted := @finite_measure_constant_integral R X nu hNu mass c hTotal.
  exact: ((@restricted_integral_zero_extension_iff R X mu hm A
    (partial_function_total (fun _ : X => (c%:E : extended_real_line R))) (c * mass)%:E hA).1 hRestricted).
have hImplication := (measure_almost_everywhere_on_implication _ _ _).1 hBound.
have hLower : measure_almost_everywhere_on mu A
    [set x | (lo%:E <= (1 : R)%:E * (u x)%:E)%E].
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hImplication)=> x hx hAx.
  change (lo%:E <= (1 : R)%:E * (u x)%:E)%E.
  rewrite -EFinM mul1r lee_fin; exact: (andP (hx hAx)).1.
have hUpper : measure_almost_everywhere_on mu A
    [set x | ((u x)%:E <= (1 : R)%:E * hi%:E)%E].
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hImplication)=> x hx hAx.
  change ((u x)%:E <= (1 : R)%:E * hi%:E)%E.
  rewrite -EFinM mul1r lee_fin; exact: (andP (hx hAx)).2.
have hLo := @subset_total_integral_positive_comparison R X mu hm A
  (fun _ => lo%:E) (fun x => (u x)%:E) 1 (lo * mass)%:E J%:E
  ltr01 (hConstant lo) hJ hLower.
have hHi := @subset_total_integral_positive_comparison R X mu hm A
  (fun x => (u x)%:E) (fun _ => hi%:E) 1 J%:E (hi * mass)%:E
  ltr01 hJ (hConstant hi) hUpper.
rewrite -EFinM mul1r lee_fin in hLo.
rewrite -EFinM mul1r lee_fin in hHi.
apply/andP; exact (conj hLo hHi).
Qed.
