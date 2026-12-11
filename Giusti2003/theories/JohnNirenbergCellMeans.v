(** Giusti (2003), Lemma 2.3, pp. 58–59.
    The vector mean on a cube is represented by the actual integral of
    its zero extension. Subtracting a mean shifts every child mean by
    the same constant and leaves the child oscillations unchanged. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses
  MeasureUP MeasureVectorIntegralUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasurableTotalCutoff
  MeasurableNormedBasic TotalVectorIntegralDomination TotalVectorIntegralArithmetic
  SummableRealFunctionUP SummableRealArithmetic SeparableVectorLone TotalVectorNormIntegrability ExtendedRealOrderTopology.
From Giusti2003 Require Import CalderonZygmundCellMeans CalderonZygmundMeanError.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CellMeans.
Variables (R : realType) (X : choiceType) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Hypotheses (hSeparable : is_separable_normed_space hN) (hComplete : is_complete_metric_space T).
Local Notation VectorInt u y := (is_measure_vector_integral mu (partial_function_total (u : X -> T)) y).
Local Notation RealInt f b := (is_measure_integral mu (real_total_integrand f) b%:E).

Definition giusti_jn_vector_cutoff (A : set X) (u : X -> W) (x : X) :=
  if pselect (A x) then u x else 0.

Lemma giusti_jn_vector_cutoff_norm (A : set X) (u : X -> W) :
  (fun x => N (giusti_jn_vector_cutoff A u x)) =
    giusti_calderon_zygmund_cutoff (fun x => N (u x)) A.
Proof.
apply: funext=> x; rewrite /giusti_jn_vector_cutoff /giusti_calderon_zygmund_cutoff.
by case: (pselect (A x))=> hX; rewrite ?(real_seminorm_zero hN.1).
Qed.

Lemma giusti_jn_vector_cutoff_measurable (A : set X) (u : X -> W) :
  measure_measurable mu A ->
  is_measure_measurable_function mu (partial_function_total (u : X -> T)) ->
  is_measure_measurable_function mu (partial_function_total
    (giusti_jn_vector_cutoff A u : X -> T)).
Proof.
exact: (@measurable_total_cutoff R X (real_norm_metric_space hN) mu hMu A u 0).
Qed.

Theorem giusti_2_3_vector_cell_integral (A : set X) (u : X -> W) :
  measure_measurable mu A ->
  is_measure_measurable_function mu (partial_function_total (u : X -> T)) ->
  is_measure_summable mu (real_total_integrand (fun x => N (u x))) ->
  exists y : W, VectorInt (giusti_jn_vector_cutoff A u) y /\
    N y <= giusti_calderon_zygmund_integral mu (fun x => N (u x)) A.
Proof.
move=> hA hu hL.
have hMeas := giusti_jn_vector_cutoff_measurable hA hu.
have hNorm := @giusti_2_10_cutoff_integral R X mu hMu (fun x => N (u x)) hL A hA.
exact: (@dominated_total_vector_integral_exists R X W N hN hComplete
  mu hMu (giusti_jn_vector_cutoff A u) _ _ hSeparable hMeas hNorm
  ltac:(move=> x; by rewrite -(giusti_jn_vector_cutoff_norm A u))).
Qed.

Lemma giusti_2_3_vector_constant_cell_integral (A : set X) (m : R) (c : W) :
  measure_measurable mu A -> mu A = m%:E ->
  VectorInt (giusti_jn_vector_cutoff A (fun _ => c)) (m*:c).
Proof.
move=> hA hMass.
pose u := giusti_jn_vector_cutoff A (fun _ => c).
have hMeas := giusti_jn_vector_cutoff_measurable hA
  (@measurable_normed_total_constant R X W N hN mu hMu c).1.
have hNorm : RealInt (fun x => N (u x)) (N c * m).
  rewrite /u giusti_jn_vector_cutoff_norm.
  exact: (@giusti_2_10_cutoff_constant_integral R X mu hMu A m (N c)
    hA hMass (real_seminorm_nonnegative hN.1 c)).
split.
- exact: (@total_vector_lone_from_norm_integral R X W N hN mu hMu
    u _ hSeparable hMeas hNorm).
move=> l hl.
have hOne := @giusti_2_10_cutoff_constant_integral R X mu hMu A m 1 hA hMass ler01.
rewrite mul1r in hOne.
have hI := @real_total_integral_scale R X mu hMu _ m (l c) hOne.
have eL : l (m*:c) = l c * m.
  rewrite linearZ; change (m * l c = l c * m).
  by rewrite mulrC.
rewrite eL.
apply: (measure_integral_graph_equivalent _ hI)=> x z.
rewrite real_total_integrand_graph.
change (((l c*giusti_calderon_zygmund_cutoff (fun _ => 1) A x)%:E = z) <->
  (exists w : W, u x = w /\ (l w)%:E = z)).
have e : l (u x) = l c*giusti_calderon_zygmund_cutoff (fun _ => 1) A x.
  rewrite /u /giusti_jn_vector_cutoff /giusti_calderon_zygmund_cutoff.
  by case: (pselect (A x))=> hx; rewrite ?mulr1 ?mulr0 ?linear0.
rewrite -e; split; first by move=> hz; exists (u x).
by move=> [w [<- hz]].
Qed.

Theorem giusti_2_3_centered_child_mean (A : set X) (m : R) (u : X -> W) (y c : W) :
  0 < m -> measure_measurable mu A -> mu A = m%:E ->
  VectorInt (giusti_jn_vector_cutoff A u) y ->
  VectorInt (giusti_jn_vector_cutoff A (fun x => u x-c)) (y-m*:c) /\
  m^-1*:(y-m*:c) = m^-1*:y-c.
Proof.
move=> hm hA hMass hu.
have hc := giusti_2_3_vector_constant_cell_integral c hA hMass.
have hSub := @total_vector_integral_subtract R X W N hN mu hMu _ _ _ _ hu hc.
have e : (fun x => giusti_jn_vector_cutoff A u x -
    giusti_jn_vector_cutoff A (fun _ => c) x) =
    giusti_jn_vector_cutoff A (fun x => u x-c).
  apply: funext=> x; rewrite /giusti_jn_vector_cutoff.
  by case: (pselect (A x))=> hx; rewrite ?subrr.
rewrite e in hSub; split=> //.
by rewrite scalerBr scalerA mulVf ?scale1r ?lt0r_neq0.
Qed.

Corollary giusti_2_3_centered_oscillation_invariant (m : R) (u : X -> W) (y c : W) :
  0 < m -> forall x, N ((u x-c)-m^-1*:(y-m*:c)) = N (u x-m^-1*:y).
Proof.
move=> hm x.
have -> : m^-1*:(y-m*:c) = m^-1*:y-c
  by rewrite scalerBr scalerA mulVf ?scale1r ?lt0r_neq0.
by rewrite opprB addrA subrK.
Qed.
End CellMeans.
