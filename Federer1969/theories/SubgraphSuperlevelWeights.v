(** Federer (1969), 4.5.9(31), pp. 504–505. The weighted
    integrand over the superlevels is measurable in the
    original product measure. The conjugate norm of its weight
    follows from ((q-1)p=q), by 2.4.12–14, pp. 86–88. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology normed_module ring.
From Federer Require Import RealNormUP NormMetric RealMetricBackground NormMetricSubtractContinuity
  TopologicalProductMaps RealPower RealPowerContinuity
  LebesgueScalarMeasure StieltjesBorelRegularity
  MeasureUP MeasureBasic BorelRegularMeasureUP TopologicalBorel
  ProductMeasure ProductBorelRegularity CountableOpenBaseUP CountablyMeasurableUP
  CountablyMeasurableProduct CountablyMeasurableFunctions CountablyMeasurableNullModification
  PartialFunctionUP PartialFunctionBasic PartialNormPower PartialZeroExtension
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableZeroExtension
  MeasureLpNorm MeasureLpPowerIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  TotalScalarLpUP TotalScalarCutoff SummableRealFunctionUP
  ContinuousRealIntegrandMeasurable CovariantMeasureOpenMeasurability ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_superlevel_weight_norm]: the conjugate
    exponent in the superlevel integral used in Federer
    4.5.9(31), p. 505. *)
Lemma subgraph_superlevel_weight_norm (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (p q I : R)
    (u : X -> R) :
  1<=p -> 1<q -> p^-1+q^-1 = 1 -> (forall x, 0<=u x) ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) q)) I%:E ->
  let v := fun x => real_power (u x) (q-1) in
  @is_measure_measurable_function R X (real_norm_metric_space (@scalar_absolute_value_norm R))
    mu (total_scalar_function v) ->
  @measure_lp_norm R X R^o mu (fun x : R^o => `|x|) p (total_scalar_function v) =
    (real_power I p^-1)%:E.
Proof.
move=> hp hq hpq hu hI v hMeas.
have hp0 : 0<p := lt_le_trans ltr01 hp.
have hq0 : 0<q := lt_trans ltr01 hq.
have hq1 : 0<q-1 by rewrite subr_gt0.
have hqN : q != 0 by rewrite (gt_eqF hq0).
have hpN : p != 0 by rewrite (gt_eqF hp0).
have h := congr1 (fun t : R => q * t * p) hpq.
rewrite mulrDr (mulfV hqN) mulrDl
  -[q * p^-1 * p]mulrA (mulVf hpN) !mulr1 mul1r in h.
have ep : (q-1) * p = q.
  have e := congr1 (fun t : R => t-p) h.
  rewrite addrK in e.
  by rewrite mulrBl mul1r -e.
have hf x : real_power `|v x| p=real_power (u x) q.
  rewrite /v ger0_norm; last exact: real_power_nonnegative.
  by rewrite real_power_positive_iterate ?ep.
have hJ : is_measure_integral mu
    (partial_norm_power (fun y : R^o => `|y|) p (total_scalar_function v)) I%:E.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  rewrite real_total_integrand_graph; split.
  - move=> hz; exists (v x); by split=> //; rewrite hf.
  - move=> [a [ha hz]].
    have e : v x=a := ha.
    by rewrite -e hf in hz.
exact: (@measure_lp_norm_of_integral R X R^o (fun x => `|x|) (@scalar_absolute_value_norm R)
  mu p (total_scalar_function v) I%:E hm hp hMeas hJ).
Qed.

(** Source for [subgraph_superlevel_integrand_measurable]:
    the product integrand of the superlevel calculation in
    Federer 4.5.9(31), p. 505. The cutoff is the open set where
    (0<t<u(x)). *)
Theorem subgraph_superlevel_integrand_measurable (R : realType) (X : topologicalType)
    (mu : set X -> \bar R) (hm : is_measure mu) (hr : is_borel_regular_measure mu)
    (B : nat -> set X) (hB : is_countable_open_base B)
    (hC : measure_countably_measurable mu setT)
    (u : X -> R) (q : R) :
  continuous (u : X -> real_line_metric R) -> (forall x, 0<=u x) -> 1<q ->
  let L := @lebesgue_scalar_measure R in
  let hL := @lebesgue_scalar_is_measure R in
  let v := fun x => real_power (u x) (q-1) in
  is_countably_measure_measurable_function (product_measure hm hL)
    (0 : extended_real_line R)
    (real_total_integrand (fun z : X*R =>
      total_scalar_cutoff [set x | 0<z.2 /\ z.2<u x] v z.1)).
Proof.
move=> hu hu0 hq L hL v.
pose Y := real_line_metric R.
pose Z := [the topologicalType of (X*Y)%type].
pose A : set Z := [set z | 0<z.2 /\ z.2<u z.1].
pose P := product_measure hm hL.
have hP := product_measure_is_measure hm hL.
have [V hV] := @real_line_countable_open_base_exists R.
have hPR := @product_measure_borel_regular R X Y mu L hm hL B V hB hV hr
  (@lebesgue_scalar_borel_regular R).
have hP1 : continuous (fun z : Z => (u z.1 : Y)).
  move=> z; exact: (continuous_comp (@first_projection_continuous X Y z) (hu z.1)).
have hP2 : continuous (fun z : Z => (z.2 : Y)) := @second_projection_continuous X Y.
have hDiff : continuous (fun z : Z => (u z.1 - z.2 : Y)).
  move=> z; exact: (@continuousB R R^o Z (fun w => u w.1) (fun w => w.2) z (hP1 z) (hP2 z)).
have hA : measure_measurable P A.
  apply: (borel_regular_open_measurable hPR).
  have e : A = [set z : Z | 0<z.2 /\ 0<u z.1-z.2].
    by apply/seteqP; split=> z [h1 h2]; split=> //; move: h2; rewrite subr_gt0.
  rewrite e; exact: (openI (@real_strict_upper_level_open R Z _ 0 hP2)
    (@real_strict_upper_level_open R Z _ 0 hDiff)).
pose vZ (z : Z) := v z.1.
have hq0 : 0<q-1 by rewrite subr_gt0.
have hv : continuous (vZ : Z -> Y) :=
  @real_power_continuous_comp R Z (fun z => u z.1) (q-1) hP1 (fun z=>hu0 z.1) hq0.
have hvM := @continuous_real_integrand_measurable R Z P vZ hP hPR hv.
have hCut := @measurable_zero_extension R Z (extended_real_line R) P hP 0%E A
  (real_total_integrand vZ) hA hvM.
have eF : (fun z : Z => total_scalar_cutoff [set x | 0<z.2 /\ z.2<u x] v z.1) =
    total_scalar_cutoff A vZ.
  apply: funext=> z; case: (pselect (A z))=> hz.
  - by rewrite !total_scalar_cutoff_on.
  - by rewrite !total_scalar_cutoff_off.
rewrite eF.
apply: (countably_measurable_function_on_countable_source hP (@extended_real_zero_closed R)).
  exact: (@product_whole_countably_measurable R X Y mu L hm hL hC
    (@lebesgue_scalar_countably_measurable R)).
apply: (measurable_function_graph_equivalent _ hCut)=> z y.
exact: total_scalar_cutoff_integrand_graph.
Qed.
