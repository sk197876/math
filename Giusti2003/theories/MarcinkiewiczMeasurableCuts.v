(** Giusti (2003), Theorems 2.12 and 2.13, pp. 63–66.
    Measurability of the weighted strict upper and closed lower pieces on
    the product of the level line with the original measure space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure MeasureSplit ProductMeasure ProductFirstCylinder
  ProductSecondCylinder PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  MeasurableFunctionUP MeasurableFunctionBorel MeasurableTotalBasic MeasurableTotalCutoff
  MeasurableRealEmbedding ScalarRemainderMeasurability BorelFunctionBasic TopologicalBorel
  RealNormUP NormMetric NormMetricContinuity RealMetricBackground ScalarApproximateTargetTopology
  RealPower RealPowerContinuity RealReciprocalBorel ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeasurableCuts.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (hMu : is_measure mu) (hNu : is_measure nu).
Local Notation prod := (product_measure hMu hNu).
Local Notation hProd := (product_measure_is_measure hMu hNu).
Local Notation Meas m f := (is_measure_measurable_function m
  (partial_function_total f)).

Lemma giusti_marcinkiewicz_first_coordinate (f : X -> real_line_metric R) :
  Meas mu f -> Meas prod (fun z : X*Y => f z.1).
Proof.
move=> hF; constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hProd.
move=> A hA; rewrite partial_function_total_preimage.
have h := measurable_function_borel_preimage hMu hF (open_borel_set hA).
rewrite partial_function_total_preimage in h.
have -> : (fun z : X*Y => f z.1) @^-1` A = (f @^-1` A) `*` setT.
  by apply/seteqP; split=> z; [move=> hz; split|move=> [hz _]].
exact: (product_first_cylinder_measurable hMu hNu h).
Qed.

Lemma giusti_marcinkiewicz_second_coordinate (g : Y -> real_line_metric R) :
  Meas nu g -> Meas prod (fun z : X*Y => g z.2).
Proof.
move=> hG; constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hProd.
move=> A hA; rewrite partial_function_total_preimage.
have h := measurable_function_borel_preimage hNu hG (open_borel_set hA).
rewrite partial_function_total_preimage in h.
have -> : (fun z : X*Y => g z.2) @^-1` A = setT `*` (g @^-1` A).
  by apply/seteqP; split=> z; [move=> hz; split|move=> [_ hz]].
exact: (product_second_cylinder_measurable hMu hNu h).
Qed.

Lemma giusti_marcinkiewicz_product_order_cut
    (f : X -> real_line_metric R) (g : Y -> real_line_metric R) :
  Meas mu f -> Meas nu g ->
  measure_measurable prod [set z : X*Y | f z.1 < g z.2].
Proof.
move=> hF hG.
exact: (measurable_total_real_strict_comparison hProd
  (giusti_marcinkiewicz_first_coordinate hF)
  (giusti_marcinkiewicz_second_coordinate hG)).
Qed.
End MeasurableCuts.

Section PositivePowers.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Local Notation Meas f := (is_measure_measurable_function mu (partial_function_total f)).

Lemma giusti_marcinkiewicz_real_scale (f : X -> real_line_metric R) (a : R) :
  Meas f -> Meas (fun x => (a * f x : real_line_metric R)).
Proof.
move=> hF; apply: (measurable_total_real_multiply hMu _ hF).
exact: (@measurable_total_constant R X (real_line_metric R) mu hMu a).
Qed.

Lemma giusti_marcinkiewicz_abs_power (f : X -> real_line_metric R) (a : R) :
  0 < a -> Meas f -> Meas (fun x => (real_power `|f x| a : real_line_metric R)).
Proof.
move=> ha hF.
apply: (@measurable_total_borel_postcomposition R X
  (real_line_metric R) (real_line_metric R) mu hMu f
  (fun t => real_power `|t| a) hF).
apply: continuous_borel_function.
apply: (@real_power_continuous_comp R (real_line_metric R)
  (fun t => `|t|) a _ (fun t => normr_ge0 t) ha).
move=> t.
apply: (@continuous_comp
  [the topologicalType of real_line_metric R]
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  [the topologicalType of real_line_metric R]
  (fun z : real_line_metric R => (z : real_norm_metric_space (scalar_absolute_value_norm R)))
  (fun z => (`|z| : real_line_metric R)) t).
- exact: real_scalar_norm_identity_continuous.
- exact: real_norm_metric_norm_continuous.
Qed.

Lemma giusti_marcinkiewicz_abs_real_power (f : X -> real_line_metric R) (a : R) :
  Meas f -> Meas (fun x => (real_power `|f x| a : real_line_metric R)).
Proof.
move=> hF.
have [->|ha0] := eqVneq a 0.
- have -> : (fun x => (real_power `|f x| 0 : real_line_metric R)) = (fun _ => 1).
    by apply: funext=> x; rewrite real_power_zero_exponent.
  exact: (@measurable_total_constant R X (real_line_metric R) mu hMu 1).
case: (ltP 0 a)=> ha; first exact: giusti_marcinkiewicz_abs_power ha hF.
have haN : 0 < -a by rewrite oppr_gt0 lt_neqAle ha0 ha.
have hPower := giusti_marcinkiewicz_abs_power haN hF.
have hInv := @measurable_total_borel_postcomposition R X
  (real_line_metric R) (real_line_metric R) mu hMu
  (fun x => real_power `|f x| (-a)) (fun t => t^-1) hPower (@real_reciprocal_borel R).
have <- : (fun x => ((real_power `|f x| (-a))^-1 : real_line_metric R)) =
    (fun x => (real_power `|f x| a : real_line_metric R)).
  apply: funext=> x.
  have [h0|h0] := eqVneq `|f x| 0.
  - by rewrite h0 !real_power_zero_base ?oppr_eq0 // invr0.
  rewrite -{2}(opprK a).
  have hPos : 0 < `|f x| by rewrite lt_neqAle eq_sym h0 normr_ge0.
  exact: esym (real_power_negative_exponent (-a) hPos).
exact hInv.
Qed.

Lemma giusti_marcinkiewicz_extended_cut (f : X -> real_line_metric R) (A : set X)
    (b : X -> bool) :
  Meas f -> measure_measurable mu A -> (forall x, A x <-> b x) ->
  Meas (fun x => ((if b x then f x else 0)%:E : extended_real_line R)).
Proof.
move=> hF hA hb.
have h := @measurable_total_cutoff R X (extended_real_line R) mu hMu A
  (fun x => (f x)%:E) 0%E hA (measurable_total_real_embedding hMu hF).
have <- : (fun x => if pselect (A x) then (f x)%:E else 0%E) =
    (fun x => (if b x then f x else 0)%:E).
  apply: funext=> x; case: pselect=> hX.
  - by rewrite ((hb x).1 hX).
  have hN : ~~ b x by apply/negP=> hB; exact: hX ((hb x).2 hB).
  by rewrite (negPf hN).
exact h.
Qed.
End PositivePowers.
