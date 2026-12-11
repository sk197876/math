(** Giusti (2003), Theorem 2.14, p. 67.
    The partition operator uses the cell averages as constants on their
    cells. Cellwise quasilinearity and the BMO bound pass to the step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureRestriction
  MeasureIntegralUP MeasureIntegralUniqueness MeasureVectorIntegralUP
  PartialFunctionBasic SummableRealFunctionUP.
From Giusti2003 Require Import PartitionOscillation.
From Giusti2003 Require Import PartitionOscillationQuasilinear.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StepOperator.
Variables (R : realType) (X : choiceType) (I : finType).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable cells : I -> set X.
Hypothesis hDisj : forall i j x, cells i x -> cells j x -> i = j.
Local Notation step a := (@giusti_partition_step R X I cells (fun i _ => a i)).

Lemma giusti_2_14_step_nonnegative (a : I -> R) :
  (forall i, 0 <= a i) -> forall x, 0 <= step a x.
Proof.
move=> hA x; case: (pselect (exists i, cells i x))=> [[i hi]|hNone].
- rewrite (@giusti_partition_step_on R X I cells hDisj _ i x hi).
  exact: hA.
rewrite (@giusti_partition_step_off R X I cells _ x) // => i hi.
apply: hNone; by exists i.
Qed.

Lemma giusti_2_14_step_bounded (a : I -> R) (b : R) :
  0 <= b -> (forall i, a i <= b) -> forall x, step a x <= b.
Proof.
move=> hb hA x; case: (pselect (exists i, cells i x))=> [[i hi]|hNone].
- rewrite (@giusti_partition_step_on R X I cells hDisj _ i x hi).
  exact: hA.
rewrite (@giusti_partition_step_off R X I cells _ x) // => i hi.
apply: hNone; by exists i.
Qed.

Lemma giusti_2_14_step_subadditive (a b c : I -> R) :
  (forall i, c i <= a i + b i) -> forall x, step c x <= step a x + step b x.
Proof.
move=> hC x; case: (pselect (exists i, cells i x))=> [[i hi]|hNone].
- rewrite !(@giusti_partition_step_on R X I cells hDisj _ i x hi).
  exact: hC.
have hOff i : ~ cells i x by move=> hi; apply: hNone; exists i.
by rewrite !(@giusti_partition_step_off R X I cells _ x hOff) addr0.
Qed.

Variables (W : lmodType R) (N : W -> R).
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Variable m : I -> R.
Hypothesis hMass : forall i, 0 < m i.
Local Notation VecInt i u y := (is_measure_vector_integral (measure_restrict mu (cells i))
  (partial_function_total (u : X -> T)) y).
Local Notation Int i f d := (is_measure_integral (measure_restrict mu (cells i))
  (real_total_integrand f) d%:E).
Local Notation osc i u y d := (Int i (fun x => N (u x - (m i)^-1 *: y)) d).

Theorem giusti_2_14_partition_step_quasilinear (u v : X -> W)
    (y z : I -> W) (a b c : I -> R) :
  (forall i, VecInt i u (y i)) -> (forall i, VecInt i v (z i)) ->
  (forall i, osc i u (y i) (a i)) -> (forall i, osc i v (z i) (b i)) ->
  (forall i, osc i (fun x => u x+v x) (y i+z i) (c i)) ->
  forall x, step (fun i => c i/m i) x <=
    step (fun i => a i/m i) x + step (fun i => b i/m i) x.
Proof.
move=> hu hv ha hb hc.
apply: giusti_2_14_step_subadditive=> i.
have [d [hd hB]] := @giusti_2_14_cell_quasilinear_average R X W N hN
    (measure_restrict mu (cells i)) (measure_restrict_is_measure hMu (cells i))
    u v (m i) (a i) (b i) (y i) (z i) (hMass i) (hu i) (hv i) (ha i) (hb i).
have e := EFin_inj (measure_integral_unique (hc i) hd).
by rewrite e.
Qed.
End StepOperator.
