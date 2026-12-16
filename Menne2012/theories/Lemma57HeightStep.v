(** Menne (2012), proof of Lemma 5.7(8), p. 35. The step
    function here is the radius of the selected ball. Rescale
    the twice-radius function in Menne (2010), 3.15(6), to
    obtain the coefficient four in the original estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology normedtype ring.
From Federer Require Import MeasureUP MeasureBasic MeasurableFunctionUP
  RealNormUP NormMetric TotalScalarLpUP TotalScalarLpNormLaws TotalScalarMeasurability
  RealMetricBackground RealPower.
From Menne2012 Require Import Approximation315HeightStepBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightStep.
Variables (R : realType) (Y I0 : choiceType) (m : nat).
Variable nu : set Y -> \bar R.
Variables (I : set I0) (B : I0 -> set Y) (t : I0 -> R).
Local Notation U := (\bigcup_(i in I) B i).
Local Notation meas u := (@is_measure_measurable_function R Y
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  nu (total_scalar_function u)).

Theorem menne2012_5_7_8_balanced_step (omega p delta b : R) :
  is_measure nu -> (0 < m)%N -> 0 < omega -> 1 <= p -> 0 <= delta -> 0 <= b <= 2*delta ->
  countable I ->
  (forall i, I i -> measure_measurable nu (B i)) ->
  (forall i j, I i -> I j -> i != j -> forall y, B i y -> B j y -> False) ->
  (forall i, I i -> 0 <= t i) ->
  nu U = b%:E ->
  (forall i, I i -> nu (B i) = (omega*(t i)^+m)%:E) ->
  exists u : Y -> R, meas u /\ (forall y, 0 <= u y) /\
    (forall i y, I i -> B i y -> u y = t i) /\
    (total_scalar_lp_norm nu p%:E u <=
      (4*(real_power omega (m%:R)^-1)^-1*real_power delta (p^-1+(m%:R)^-1))%:E)%E.
Proof.
move=> measure_nu m0 omega0 p1 delta0 b_range count_I meas_B disjoint t0 vol_U vol_B.
have [f [f_meas [f0 [on_ball f_bound]]]] :=
  @menne_3_15_height_balanced_step R Y I0 m nu I B t omega p delta b measure_nu m0
  omega0 p1 delta0 b_range count_I meas_B disjoint t0 vol_U vol_B.
pose u y := (1/2)*f y.
have half : (0 : R) <= 1/2 by rewrite divr_ge0 ?ler0n ?ler01.
exists u; split.
- apply: (@total_scalar_continuous_operation R Y nu measure_nu f (fun y => (1/2)*y) _ f_meas).
  change (continuous (fun y : R^o => (1/2)*y)).
  by move=> y; apply: (@continuousM R R^o (fun _ => 1/2) id y); [exact: cvg_cst | exact: cvg_id].
split; first by move=> y; exact: mulr_ge0 half (f0 y).
have half_two : (1/2:R)*2 = 1 by rewrite divfK ?pnatr_eq0.
split.
- move=> i y hi By; rewrite /u (on_ball i y hi By).
  have -> : (1/2:R)*(2*t i) = ((1/2)*2)*t i by ring.
  by rewrite half_two mul1r.
rewrite /u (@total_scalar_lp_norm_scale R Y nu measure_nu p%:E (1/2) f
  (ltac:(by rewrite lee_fin) : (1 <= p%:E)%E) f_meas) (ger0_norm half).
have cap := lee_wpmul2l (ltac:(by rewrite lee_fin) : (0 <= ((1:R)/2)%:E)%E) f_bound.
apply: le_trans cap _; rewrite -EFinM lee_fin.
have half_eight : (1/2:R)*8 = 4.
  have -> : (1/2:R)*8 = ((1/2)*2)*4 by ring.
  by rewrite half_two mul1r.
have -> : (1/2:R)*(8*(real_power omega (m%:R)^-1)^-1*real_power delta (p^-1+(m%:R)^-1)) =
    ((1/2)*8)*(real_power omega (m%:R)^-1)^-1*real_power delta (p^-1+(m%:R)^-1) by ring.
by rewrite half_eight.
Qed.

End ComparisonHeightStep.
