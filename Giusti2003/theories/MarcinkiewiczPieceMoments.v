(** Giusti (2003), Theorems 2.12 and 2.13, pp. 64–66.
    Integrate the upper and lower input moments against the level power.
    The values retain the threshold coefficient used in the proof. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure MeasureSplit MeasureIntegralUP
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic
  ProductMeasure CountablyMeasurableUP LebesgueScalarMeasure
  RealMetricBackground RealPower SummableRealFunctionUP ScalarRemainderMeasurability.
From Giusti2003 Require Import MarcinkiewiczMeasurableCuts MarcinkiewiczDistributionMeasurable
  MarcinkiewiczPowerIntegral MarcinkiewiczPieceFubini.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PieceMoments.
Variable R : realType.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable u : X -> real_line_metric R.
Hypotheses (hU : is_measure_measurable_function mu (partial_function_total u))
  (hu : forall x, 0 <= u x).
Hypothesis hCount : measure_countably_measurable mu setT.
Variable gamma : R.
Hypothesis hg : 0 < gamma.
Local Notation prod := (product_measure hLeb hMu).

Definition giusti_marcinkiewicz_strict_cut (t a : R) := gamma*t < a.
Definition giusti_marcinkiewicz_closed_cut (t a : R) := a <= gamma*t.

Lemma giusti_marcinkiewicz_strict_joint :
  measure_measurable prod [set z : R*X | giusti_marcinkiewicz_strict_cut z.1 (u z.2)].
Proof.
exact: (@giusti_marcinkiewicz_product_order_cut R R X Leb mu hLeb hMu _ _
  (giusti_marcinkiewicz_real_scale hLeb gamma (@giusti_marcinkiewicz_level_identity R)) hU).
Qed.

Lemma giusti_marcinkiewicz_strict_section t :
  measure_measurable mu [set x | giusti_marcinkiewicz_strict_cut t (u x)].
Proof.
exact: (measurable_total_real_strict_comparison hMu
  (@measurable_total_constant R X (real_line_metric R) mu hMu (gamma*t)) hU).
Qed.

Lemma giusti_marcinkiewicz_closed_joint :
  measure_measurable prod [set z : R*X | giusti_marcinkiewicz_closed_cut z.1 (u z.2)].
Proof.
have e : [set z : R*X | giusti_marcinkiewicz_closed_cut z.1 (u z.2)] =
    ~` [set z : R*X | giusti_marcinkiewicz_strict_cut z.1 (u z.2)].
  apply/seteqP; split=> z; by rewrite /= /giusti_marcinkiewicz_closed_cut
    /giusti_marcinkiewicz_strict_cut leNgt; move/negP.
rewrite e; exact: measure_measurable_complement giusti_marcinkiewicz_strict_joint.
Qed.

Lemma giusti_marcinkiewicz_closed_section t :
  measure_measurable mu [set x | giusti_marcinkiewicz_closed_cut t (u x)].
Proof.
have e : [set x | giusti_marcinkiewicz_closed_cut t (u x)] =
    ~` [set x | giusti_marcinkiewicz_strict_cut t (u x)].
  apply/seteqP; split=> x; by rewrite /= /giusti_marcinkiewicz_closed_cut
    /giusti_marcinkiewicz_strict_cut leNgt; move/negP.
rewrite e; exact: measure_measurable_complement (giusti_marcinkiewicz_strict_section t).
Qed.

Theorem giusti_2_12_integrated_upper_input (p s b : R) :
  1 < s -> s < p ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) p)) b%:E ->
  is_measure_integral Leb (partial_function_total (fun t =>
    ((giusti_marcinkiewicz_positive_level_power (p-s-1) t)%:E *
      giusti_marcinkiewicz_piece_moment mu u giusti_marcinkiewicz_strict_cut s t)%E))
      ((p-s)^-1 / real_power gamma (p-s) * b)%:E.
Proof.
move=> hs hsp hi.
exact: (@giusti_marcinkiewicz_piece_fubini R X mu hMu u hU hu _ _ _ _ _ _ hCount
  giusti_marcinkiewicz_strict_joint giusti_marcinkiewicz_strict_section
  (fun a ha => @giusti_2_12_strict_upper_piece_power_integral R p s a gamma hs hsp ha hg) hi).
Qed.

Theorem giusti_2_13_integrated_lower_input (p r b : R) :
  1 < p -> p < r ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) p)) b%:E ->
  is_measure_integral Leb (partial_function_total (fun t =>
    ((giusti_marcinkiewicz_positive_level_power (p-r-1) t)%:E *
      giusti_marcinkiewicz_piece_moment mu u giusti_marcinkiewicz_closed_cut r t)%E))
      ((r-p)^-1 / real_power gamma (p-r) * b)%:E.
Proof.
move=> hp hpr hi.
exact: (@giusti_marcinkiewicz_piece_fubini R X mu hMu u hU hu _ _ _ _ _ _ hCount
  giusti_marcinkiewicz_closed_joint giusti_marcinkiewicz_closed_section
  (fun a ha => @giusti_2_13_lower_piece_power_integral R p r a gamma hp hpr ha hg) hi).
Qed.
End PieceMoments.
