(** Menne (2013), Lemma 3.6, p. 725. Restrict the
    finite nonnegative L1 moments to smaller balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureRestriction MeasureAlmostUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness RadialHolderExtensionPolar MeasurableFunctionUP SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower RealTotalMeasurabilityProjection TotalScalarMeasurability.
From GT2001 Require Import PotentialLpHolder.
From Federer Require Import FiniteLpLowerLimitFiniteness ExtendedPositivePower PartialFunctionUP
  FunctionLatticeSeminormUP.
From GT2001 Require Import MollificationLpRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NonnegativeMomentRestriction.
Variables (R : realType) (T : choiceType).
Variable mu : set T -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).

Lemma menne_3_6_nonnegative_integral_lone (gamma : set T -> \bar R) (hg : is_measure gamma)
    (f : T -> R) b :
  (forall x, 0 <= f x) -> I gamma f b ->
  total_scalar_lp gamma (1:R)%:E f /\ finite_total_scalar_lp_norm gamma (1:R)%:E f=b.
Proof.
move=> hF hi.
have hB : 0 <= b.
  have h := @total_integral_nonnegative R T gamma f b%:E hg hF hi.
  by move: h; rewrite lee_fin.
have hM := @real_total_scalar_measurable R T gamma hg f (@real_total_measurability_projection R T gamma hg f hi.1).
have hI : I gamma (fun x => real_power `|f x| 1) b.
  apply: (measure_integral_graph_equivalent _ hi)=> x t.
  by rewrite !real_total_integrand_graph (ger0_norm (hF x)) real_power_one_exponent.
have h := @gt_scalar_lp_of_power R T gamma hg 1 f b (lexx _) hB hM hI.
by rewrite invr1 real_power_one_exponent in h.
Qed.

Lemma menne_3_6_nonnegative_lone_integral (gamma : set T -> \bar R) (hg : is_measure gamma)
    (f : T -> R) :
  (forall x, 0 <= f x) -> total_scalar_lp gamma (1:R)%:E f ->
  I gamma f (finite_total_scalar_lp_norm gamma (1:R)%:E f).
Proof.
move=> hf hL.
have h0 := @function_seminorm_nonnegative R T _ _
  (@finite_total_scalar_lp_norm_laws R T gamma hg (1:R)%:E) _ hL.
have h := @nonnegative_total_lp_power_integral R T gamma hg 1 f hL hf.
rewrite (real_power_one_exponent h0) in h.
apply: (measure_integral_graph_equivalent _ h)=> x z.
rewrite real_total_integrand_graph.
have e : extended_positive_power (f x)%:E 1=(f x)%:E.
  by rewrite /extended_positive_power (real_power_one_exponent (hf x)).
change (extended_positive_power (f x)%:E 1=z <-> (f x)%:E=z).
by rewrite e.
Qed.

Lemma menne_3_6_nonnegative_moment_restrict (V : set T) (f : T -> R) b :
  measure_measurable mu V -> (forall x, 0 <= f x) -> I mu f b ->
  exists c, I (measure_restrict mu V) f c /\ c <= b.
Proof.
move=> hV hf hb.
have [hL hEq] := @menne_3_6_nonnegative_integral_lone mu hm f b hf hb.
have [hL' hEq'] := @gt_7_2_restriction_lp_bound R T mu hm 1 (lexx _) V hV f hL.
exists (finite_total_scalar_lp_norm (measure_restrict mu V) (1:R)%:E f); split.
- exact: (@menne_3_6_nonnegative_lone_integral _ (measure_restrict_is_measure hm V) f hf hL').
by rewrite -hEq.
Qed.
End NonnegativeMomentRestriction.
