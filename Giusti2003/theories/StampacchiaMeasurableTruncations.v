(** Giusti (2003), section 2.5. The level cuts in the proof of
    the interpolation theorem preserve measurability of the input. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureFiniteClosure MeasurableFunctionUP
  MeasurableTotalCutoff PartialFunctionBasic PartialFunctionPreimages
  RealNormUP NormMetric NormMetricContinuity CovariantMeasureOpenMeasurability.
From Giusti2003 Require Import MarcinkiewiczLevelSplit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeasurableTruncations.
Variables (R : realType) (E : choiceType) (V : lmodType R).
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation VT := (real_norm_metric_space hN).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> VT))).

Lemma giusti_2_14_measurable_truncations (u : E -> V) a : M u ->
  M (giusti_marcinkiewicz_upper N u a) /\ M (giusti_marcinkiewicz_lower N u a).
Proof.
move=> hu.
pose A := [set x : E | (a < N (u x))%R].
have hOpen : open [set v : VT | (a < N v)%R].
  exact: (@real_strict_upper_level_open R VT N a (@real_norm_metric_norm_continuous R V N hN)).
have hA : measure_measurable mu A.
  have h := @measurable_function_open_preimage R E VT mu _ hu _ hOpen.
  by rewrite partial_function_total_preimage in h.
split.
- have h := @measurable_total_cutoff R E VT mu hm A u 0 hA hu.
  have e : (fun x => if pselect (A x) then u x else 0) = giusti_marcinkiewicz_upper N u a.
    apply: funext=> x; rewrite /giusti_marcinkiewicz_upper /A.
    case: (pselect (a < N (u x)))=> hx.
    - change (u x = if a < N (u x) then u x else 0).
      by rewrite hx.
    change ((0:V) = if a < N (u x) then u x else 0).
    have he : ~~ (a < N (u x)) by apply/negP.
    by rewrite (negbTE he).
  by rewrite e in h.
have h := @measurable_total_cutoff R E VT mu hm (~` A) u 0 (measure_measurable_complement hA) hu.
have e : (fun x => if pselect ((~` A) x) then u x else 0) = giusti_marcinkiewicz_lower N u a.
  apply: funext=> x; rewrite /giusti_marcinkiewicz_lower /A.
  case: (pselect (~ (a < N (u x))))=> hx.
  - change (u x = if a < N (u x) then 0 else u x).
    have he : ~~ (a < N (u x)) by apply/negP.
    by rewrite (negbTE he).
  change ((0:V) = if a < N (u x) then 0 else u x).
  have he : a < N (u x).
    case: (boolP (a < N (u x)))=> ha; first by [].
    exfalso; apply: hx.
    by apply/negP.
  by rewrite he.
by rewrite e in h.
Qed.
End MeasurableTruncations.
