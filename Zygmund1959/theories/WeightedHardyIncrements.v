(** Zygmund (1959), volume I, Chapter I, (9.16).
    The weighted Hölder bound applies to each increment
    of the primitive by restricting the function to (a,x]. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval.
From Federer Require Import RealPower ConjugateExponents RealNormUP NormMetric
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureSubsetIntegral MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasureNonnegativeLowerIntegral
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension RealSubsetIntegralGraph SummableRealFunctionUP
  MeasurableFunctionUP MeasurableTotalCutoff MeasurableGraphEquivalence TotalScalarLpUP
  RealTotalCharacteristicBounds NestedSubsetIntegralDifference SummableSubsetRestriction
  LebesgueScalarMeasure EuclideanLebesgueBoxes.
From Zygmund1959 Require Import WeightedHardyPrimitive WeightedHardyInfinity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyIncrements.
Variables (R : realType) (r s : R) (f F : R -> R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation q := (finite_conjugate_exponent r).
Local Notation p := (1-s/(r-1)).
Local Notation S := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation I x := (`]0,x]%classic : set R).
Local Notation g := (fun t : R => real_power t s*real_power (f t) r).
Local Notation h t := (real_power t (s/r)).
Local Notation M x f := (@is_measure_measurable_function R R [the topologicalType of S]
  (measure_restrict Leb (I x)) (total_scalar_function f)).
Local Notation J A f t := (is_measure_subset_integral Leb A (real_total_integrand f) t%:E).

Lemma zygmund_I_9_16_positive_prefix_measurable (x : R) :
  measure_measurable Leb (I x).
Proof.
have equal : I x=(`[0,x]%classic `\` [set (0:R)]).
  apply/seteqP; split=> t.
  - rewrite set_itvoc=> /andP[t0 tx]; split.
    + rewrite set_itvcc; apply/andP; split; first exact: ltW t0.
      exact: tx.
    by move=> tz; move: t0; change (t=0) in tz; rewrite tz ltxx.
  move=> [inside nonzero]; move: inside; rewrite set_itvcc=> /andP[t0 tx].
  rewrite set_itvoc; apply/andP; split; last exact: tx.
  by rewrite lt_neqAle eq_sym t0 andbT; apply/eqP.
rewrite equal.
exact: (@measure_measurable_difference R R Leb LM _ _ (lebesgue_scalar_segment_measurable 0 x)
  (@measure_null_measurable R R Leb LM _ (lebesgue_scalar_singleton 0))).
Qed.

Theorem zygmund_I_9_16_primitive_increment (a x : R) :
  1 < r -> s < r-1 -> 0 < a -> a <= x ->
  (forall t, 0 <= f t) -> is_measure_summable Leb (real_total_integrand g) ->
  M x (fun t => h t*f t) -> M x (fun t => real_power t (-(s/r))) ->
  J (I a) f (F a) -> J (I x) f (F x) ->
  exists e : R, 0 <= e /\ J (`]a,x]%classic) g e /\
    `|F x-F a| <= real_power e r^-1*real_power (p^-1*real_power x p) q^-1.
Proof.
move=> r1 s_max a0 ax f0 integrable weighted reciprocal Fa Fx.
have x0 := lt_le_trans a0 ax.
have r0 := lt_trans ltr01 r1.
pose L := (`]a,x]%classic : set R).
have nested : I a `<=` I x.
  move=> t; rewrite !set_itvoc=> /andP[t0 ta].
  by apply/andP; split; last exact: le_trans ta ax.
have cut_eq : I x `\` I a = L.
  apply/seteqP; split=> t.
  - move=> [it off]; move: it; rewrite set_itvoc=> /andP[t0 tx].
    rewrite /L set_itvoc; apply/andP; split; last exact tx.
    rewrite ltNge; apply/negP=> ta.
    have It : I a t by rewrite set_itvoc; apply/andP; split.
    exact: off It.
  rewrite /L set_itvoc=> /andP[above tx]; have t0 := lt_trans a0 above.
  split; first by rewrite set_itvoc; apply/andP; split.
  rewrite set_itvoc=> /andP[_ ta].
  by move: above; rewrite ltNge ta.
have measured_L : measure_measurable Leb L.
  rewrite -cut_eq.
  exact: (@measure_measurable_difference R R Leb LM _ _
    (zygmund_I_9_16_positive_prefix_measurable x) (zygmund_I_9_16_positive_prefix_measurable a)).
have inside t : L t -> I x t.
  by rewrite -cut_eq; move=> [].
have [e energy] := @summable_measurable_zero_extension R R Leb LM L _ measured_L integrable.
pose fL t := if pselect (L t) then f t else 0.
pose gL t := if pselect (L t) then g t else 0.
have energyL : is_measure_integral Leb (real_total_integrand gL) e%:E.
  apply: (@real_subset_integral_total R R Leb L g gL _ _ _).1 energy;
    by move=> t in_L; rewrite /gL; case: pselect.
have positive_energy : 0 <= e.
  have nonneg t : 0 <= gL t.
    rewrite /gL; case: (pselect (L t))=> Lt; last exact: lexx.
    exact: mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
  have lower := @measure_lower_integral_nonnegative R R Leb LM _
    (@real_total_nonnegative_almost R R Leb LM gL nonneg).
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) energyL.2.2) lee_fin in lower.
have on_L (h0 : R -> R) b :
    J L h0 b ->
    J (I x) (fun t => if pselect (L t) then h0 t else 0) b.
  move=> value; apply: (@measure_integral_graph_equivalent R R Leb _ _ _ _ value)=> t y.
  case: (pselect (L t))=> Lt.
  - rewrite (partial_function_zero_extension_on _ _ _ Lt)
      (partial_function_zero_extension_on _ _ _ (inside _ Lt)).
    by rewrite !real_total_integrand_graph; case: pselect.
  rewrite (partial_function_zero_extension_off _ _ _ Lt).
  case: (pselect (I x t))=> It.
  - by rewrite (partial_function_zero_extension_on _ _ _ It) real_total_integrand_graph; case: pselect=> // _; split=> <-.
  by rewrite (partial_function_zero_extension_off _ _ _ It).
have integrand_energy : (fun t => real_power t s*real_power (fL t) r)=gL.
  apply: funext=> t; rewrite /fL /gL; case: (pselect (L t))=> Lt //.
  by rewrite real_power_zero_base ?mulr0 ?gt_eqF.
have energy_prefix : J (I x) (fun t => real_power t s*real_power (fL t) r) e
  by rewrite integrand_energy; exact: on_L _ _ energy.
have measured_L' := @measure_restrict_measurable R R Leb (I x) L measured_L.
have measured_fL : M x (fun t => h t*fL t).
  have eL : (fun t => h t*fL t)=(fun t => if pselect (L t) then h t*f t else 0).
    by apply: funext=> t; rewrite /fL; case: (pselect (L t))=> Lt //; rewrite mulr0.
  rewrite eL.
  exact: (@measurable_total_cutoff R R S (measure_restrict Leb (I x))
    (measure_restrict_is_measure LM (I x)) L (fun t => h t*f t) 0 measured_L' weighted).
have fL0 t : I x t -> 0 <= fL t.
  move=> _; rewrite /fL; case: (pselect (L t))=> Lt; [exact: f0|exact: lexx].
have [prefix [F_L bound]] := @zygmund_I_9_16_primitive_bound R r s x fL e r1 s_max x0 positive_energy
  fL0 measured_fL reciprocal energy_prefix.
have inc := @nested_subset_integral_finite_difference R R Leb (real_total_integrand f) (I a) (I x) (F a) (F x)
  LM nested Fa Fx.
rewrite cut_eq in inc.
have eq := EFin_inj (measure_integral_unique F_L (on_L _ _ inc)).
by exists e; split=> //; split; last rewrite -eq.
Qed.

Theorem zygmund_I_9_16_primitive_at_infinity :
  1 < r -> s < r-1 -> (forall t, 0 <= f t) ->
  is_measure_summable Leb (real_total_integrand g) ->
  (forall x, 0 < x -> M x (fun t => h t*f t) /\ M x (fun t => real_power t (-(s/r))) /\ J (I x) f (F x)) ->
  forall eps, 0 < eps -> exists a, 0 < a /\ forall x, a <= x ->
    `|F x|*real_power x (-(p*q^-1)) <= eps.
Proof.
move=> r1 s_max nonnegative summable prefixes.
apply: (@zygmund_I_9_16_normalised_prefix_at_infinity R r s F g r1 s_max summable).
  by move=> t; apply: mulr_ge0; exact: real_power_nonnegative.
move=> a x a0 ax.
have [weighted [reciprocal Fx]] := prefixes x (lt_le_trans a0 ax).
have [_ [_ Fa]] := prefixes a a0.
exact: (@zygmund_I_9_16_primitive_increment a x r1 s_max a0 ax nonnegative summable weighted reciprocal Fa Fx).
Qed.

End WeightedHardyIncrements.
