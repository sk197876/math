(** Giusti (2003), Theorem 2.14, p. 67.
    The mean used by the partition operator agrees with the integral
    of the zero-extended field used in Lemma 2.3. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric VectorDaniellHypotheses
  MeasureUP MeasureBasic MeasureRestriction MeasurableFunctionUP
  MeasureIntegralUP MeasureVectorIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  TotalVectorNormIntegrability RestrictedFunctionMeasurability RestrictedTotalLone
  TotalScalarCutoff WeakDerivativeFieldVectorIntegral.
From Giusti2003 Require Import CalderonZygmundCellMeans JohnNirenbergCellMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CellRestriction.
Variables (R : realType) (X : choiceType) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Hypothesis hSep : is_separable_normed_space hN.
Local Notation T := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable A : set X.
Hypothesis hA : measure_measurable mu A.
Local Notation muA := (measure_restrict mu A).
Local Notation hMuA := (measure_restrict_is_measure hMu A).
Local Notation cut := (@giusti_jn_vector_cutoff R X W A).

Lemma giusti_2_14_cell_scalar_cutoff (g : X -> R) :
  giusti_calderon_zygmund_cutoff g A = total_scalar_cutoff A g.
Proof.
apply: funext=> x; case: (pselect (A x))=> hx.
- by rewrite (@giusti_2_10_cutoff_on R X g A x hx) (total_scalar_cutoff_on g hx).
by rewrite (@giusti_2_10_cutoff_off R X g A x hx) (total_scalar_cutoff_off g hx).
Qed.

Theorem giusti_2_14_restricted_cell_mean (u : X -> W) (y : W) :
  is_measure_measurable_function mu (partial_function_total (u : X -> T)) ->
  is_measure_summable mu (real_total_integrand (fun x => N (u x))) ->
  is_measure_vector_integral mu (partial_function_total (cut u : X -> T)) y ->
  is_measure_vector_integral muA (partial_function_total (u : X -> T)) y.
Proof.
move=> hMeas hU hy.
have hLocal := @measurable_function_for_restricted_measure R X T mu hMu A _ hMeas.
have hNorm := @giusti_2_10_cutoff_integral R X mu hMu (fun x => N (u x)) hU A hA.
rewrite giusti_2_14_cell_scalar_cutoff in hNorm.
have hNint := (restricted_real_integral_cutoff_iff hMu _ _ hA).2 hNorm.
split.
- exact: (@total_vector_lone_from_norm_integral R X W N hN muA hMuA u _ hSep hLocal hNint).
move=> l hl.
have hL := hy.2 l hl.
have hReal : is_measure_integral mu (real_total_integrand (total_scalar_cutoff A (fun x => l (u x)))) (l y)%:E.
  apply: (measure_integral_graph_equivalent _ hL)=> x z.
  rewrite total_functional_evaluation_graph real_total_integrand_graph.
  have e : l (cut u x) = total_scalar_cutoff A (fun t => l (u t)) x.
    case: (pselect (A x))=> hx.
    - rewrite (total_scalar_cutoff_on _ hx) /giusti_jn_vector_cutoff.
      by case: (pselect (A x)).
    rewrite (total_scalar_cutoff_off _ hx) /giusti_jn_vector_cutoff.
    case: (pselect (A x))=> hAx.
    - exact: False_ind _ (hx hAx).
    by rewrite linear0.
  by rewrite e.
have hR := (restricted_real_integral_cutoff_iff hMu _ _ hA).2 hReal.
apply: (measure_integral_graph_equivalent _ hR)=> x z.
by rewrite total_functional_evaluation_graph real_total_integrand_graph.
Qed.
End CellRestriction.
