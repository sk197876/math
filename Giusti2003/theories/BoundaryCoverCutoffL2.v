(** Giusti (2003), Theorem 10.3. Restrict a local derivative
    to its cell in the finite cover and extend by zero, preserving
    the cell's quadratic moment and its measurability. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasurableFunctionUP RestrictedFunctionMeasurability MeasurableGraphEquivalence
  PartialFunctionBasic PartialZeroExtension TotalScalarCutoff RestrictedTotalLone
  TotalScalarLpUP TotalScalarLpFiniteSeminorm
  SummableRealFunctionUP FiniteBorelProductRestriction RealNormUP NormMetric.
From GT2001 Require Import MollificationLpRestriction.
From Giusti2003 Require Import BoundaryTangentialGradientMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCoverCutoffL2.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable U P C : set X.
Hypotheses (hCU : C `<=` U) (hCP : C `<=` P) (hCM : measure_measurable mu C).
Local Notation nu := (measure_restrict mu U).
Local Notation hp := (measure_restrict_is_measure hm P).
Local Notation hn := (measure_restrict_is_measure hm U).
Local Notation hc := (measure_restrict_is_measure hm C).
Local Notation LP gamma f := (total_scalar_lp gamma (2:R)%:E f).
Local Notation N gamma f := (finite_total_scalar_lp_norm gamma (2:R)%:E f).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation MS f := (is_measure_measurable_function nu (total_scalar_function f)).
Local Notation I gamma g a := (is_measure_integral gamma (real_total_integrand g) a%:E).

Theorem giusti_10_3_cover_cell_cutoff_ltwo (f : X -> R) b :
  LP (measure_restrict mu P) f ->
  I (measure_restrict mu P) (fun x => (f x)^+2) b ->
  let z := total_scalar_cutoff C f in
  MS z /\ exists d, I nu (fun x => (z x)^+2) d /\ 0 <= d <= b.
Proof.
move=> hf hF z.
have hC0 := @measure_restrict_measurable R X mu P C hCM.
have hC1 := @measure_restrict_measurable R X mu U C hCM.
have hp2 : (1:R) <= 2 by rewrite ler1n.
have [hLC hN] := @gt_7_2_restriction_lp_bound R X (measure_restrict mu P) hp 2 hp2 C hC0 f hf.
rewrite (@measure_restrict_nested_subset R X mu P C hCP) in hLC hN.
have [hi0 hN0] := @giusti_10_3_scalar_lp_quadratic_moment R X (measure_restrict mu C) hc f hLC.
have [hi1 hN1] := @giusti_10_3_scalar_lp_quadratic_moment R X (measure_restrict mu P) hp f hf.
have hq : (N (measure_restrict mu C) f)^+2 <= b.
  have e1 := EFin_inj (measure_integral_unique hF hi1).
  by rewrite e1 (ler_sqr hN0 hN1).
have em := @measure_restrict_nested_subset R X mu U C hCU.
have hLC' : LP (measure_restrict nu C) f by rewrite em.
split.
- have hAux := @restricted_measurable_zero_extension R X ST nu hn 0 C (total_scalar_function f)
    hC1 hLC'.2.1.
  apply: (@measurable_function_graph_equivalent R X ST nu _ _ _ hAux)=> x a.
  case: (pselect (C x))=> hx.
  - rewrite /z (partial_function_zero_extension_on 0 (total_scalar_function f) a hx).
    change (f x = a <-> total_scalar_cutoff C f x = a).
    by rewrite total_scalar_cutoff_on.
  rewrite /z (partial_function_zero_extension_off 0 (total_scalar_function f) a hx).
  change (a = 0 <-> total_scalar_cutoff C f x = a).
  by rewrite total_scalar_cutoff_off //; split=> ha; exact: esym ha.
exists ((N (measure_restrict mu C) f)^+2); split; last by rewrite sqr_ge0 hq.
have h := (@restricted_real_integral_cutoff_iff R X nu hn C (fun x => (f x)^+2)
  ((N (measure_restrict mu C) f)^+2)%:E hC1).1 ltac:(by rewrite em).
have eqS : total_scalar_cutoff C (fun x => (f x)^+2) = fun x => (z x)^+2.
  apply: funext=> x; case: (pselect (C x))=> hx.
  - by rewrite /z !total_scalar_cutoff_on.
  by rewrite /z !total_scalar_cutoff_off // expr0n.
by rewrite eqS in h.
Qed.
End BoundaryCoverCutoffL2.
