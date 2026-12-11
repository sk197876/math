(** Federer (1969), 4.1.32, p. 393: successive cuts
    retain the literal intersection integral. This supporting
    adapter is only 2.1.2's measure restriction and 2.4.10's
    subset integral, with exact original partial domains and
    signed infinite values.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology
  PartialFunctionUP MeasureUP MeasureRestriction
  MeasureFiniteClosure MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [restricted_subset_intersection_integral_iff]: the
    exact intersection step underlying the finite linear-inequality
    region in Federer 4.1.32, p. 393. This result does not replace
    a partial integrand by a chosen total extension. *)
Theorem restricted_subset_intersection_integral_iff (R:realType)
    (X:choiceType) (mu:set X->\bar R) (hm:is_measure mu)
    (B A:set X) (hB:measure_measurable mu B)
    (hA:measure_measurable mu A)
    (F:partial_function X (extended_real_line R)) a:
  is_measure_subset_integral (measure_restrict mu B) A F a <->
    is_measure_subset_integral mu (B `&` A) F a.
Proof.
pose rho:=measure_restrict mu B.
pose hRho:=measure_restrict_is_measure hm B.
have hARho:measure_measurable rho A:=measure_restrict_measurable B hA.
have hBA:measure_measurable mu (B `&` A):=
  measure_measurable_intersection hm hB hA.
have hMeasure:measure_restrict rho A=measure_restrict mu (B `&` A).
  apply:funext=>D;by rewrite /rho /measure_restrict setIA.
have hFirst:=@restricted_integral_zero_extension_iff R X rho hRho A F a hARho.
have hSecond:=@restricted_integral_zero_extension_iff R X mu hm (B `&` A) F a hBA.
rewrite hMeasure in hFirst.
exact:iff_trans (iff_sym hFirst) hSecond.
Qed.
