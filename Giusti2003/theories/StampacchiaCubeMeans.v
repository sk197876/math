(** Giusti (2003), Theorem 2.14, p. 67.
    Choose the actual cube integrals on each summable field. Their
    uniqueness gives additivity on the decomposition used in interpolation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP RealNormUP NormMetric CompleteMetricUP
  VectorDaniellHypotheses MeasureIntegralUP MeasureVectorIntegralUP MeasureIntegralUniqueness
  LatticeL1ApproximationLaws
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP TotalVectorIntegralArithmetic MeasurableNormedBasic.
From Giusti2003 Require Import JohnNirenbergCubes JohnNirenbergCellMeans JohnNirenbergMeanField.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubeMeans.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable root : set E.
Local Notation S := (giusti_jn_cube root).
Local Notation Q := (@giusti_jn_cube_domain R n root).
Variables (W : lmodType R) (N : W -> R).
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Hypotheses (hSep : is_separable_normed_space hN) (hComplete : is_complete_metric_space T).
Local Notation cut u s := (@giusti_jn_vector_cutoff R E W (Q s) u).
Local Notation VecInt u y := (is_measure_vector_integral Leb (partial_function_total (u : E -> T)) y).
Local Notation Summable u := (is_measure_summable Leb (real_total_integrand (fun x => N (u x)))).

Definition giusti_2_14_cube_integral (u : E -> W) s : W :=
  match pselect (exists y : W, VecInt (cut u s) y) with
  | left h => proj1_sig (@cid W (fun y => VecInt (cut u s) y) h)
  | right _ => 0
  end.

Lemma giusti_2_14_cube_integral_spec u s :
  (exists y : W, VecInt (cut u s) y) -> VecInt (cut u s) (giusti_2_14_cube_integral u s).
Proof.
move=> h; rewrite /giusti_2_14_cube_integral.
case: pselect=> [h'|h']; last by contradiction.
exact: (proj2_sig (@cid W (fun y => VecInt (cut u s) y) h')).
Qed.

Lemma giusti_2_14_cube_integral_summable u :
  is_measure_measurable_function Leb (partial_function_total (u : E -> T)) ->
  Summable u -> forall s, VecInt (cut u s) (giusti_2_14_cube_integral u s).
Proof.
move=> hm hU s; apply: giusti_2_14_cube_integral_spec.
have [y [hy _]] := @giusti_2_3_vector_cell_integral R E W N hN Leb hLeb hSep hComplete
  (Q s) u (giusti_jn_cube_measure s).1 hm hU.
by exists y.
Qed.

Lemma giusti_2_14_cube_integral_add (u v : E -> W) s :
  VecInt (cut u s) (giusti_2_14_cube_integral u s) ->
  VecInt (cut v s) (giusti_2_14_cube_integral v s) ->
  giusti_2_14_cube_integral (fun x => u x+v x) s =
    giusti_2_14_cube_integral u s+giusti_2_14_cube_integral v s.
Proof.
move=> hu hv.
have hSum := @total_vector_integral_add R E W N hN Leb hLeb _ _ _ _ hu hv.
have e : (fun x => cut u s x + cut v s x) = cut (fun x => u x+v x) s.
  apply: funext=> x; rewrite /giusti_jn_vector_cutoff.
  by case: (pselect (Q s x))=> hx; rewrite ?addr0.
rewrite e in hSum.
have hZ := @giusti_2_14_cube_integral_spec (fun x => u x+v x) s (ex_intro _ _ hSum).
exact: (@measure_vector_integral_unique R E W N hN Leb _ _ _ hZ hSum).
Qed.
Lemma giusti_2_14_cube_integral_zero s : giusti_2_14_cube_integral (fun _ => 0) s = 0.
Proof.
have [hMeas hMass] := @giusti_jn_cube_measure R n root s.
have hC := @giusti_2_3_vector_constant_cell_integral R E W N hN Leb hLeb hSep (Q s)
  (@giusti_jn_cube_mass R n root s) 0 hMeas hMass.
rewrite scaler0 in hC.
have hY := @giusti_2_14_cube_integral_spec (fun _ => 0) s (ex_intro _ _ hC).
exact: (@measure_vector_integral_unique R E W N hN Leb _ _ _ hY hC).
Qed.

Lemma giusti_2_14_cube_zero_oscillation s :
  @giusti_jn_oscillation R n root W N (fun _ => 0) (giusti_2_14_cube_integral (fun _ => 0)) s = 0.
Proof.
have hMeas := (@measurable_normed_total_constant R E W N hN Leb hLeb 0).1.
have hU : Summable (fun _ => 0).
  exists 0; rewrite (real_seminorm_zero hN.1); exact: real_total_zero_integral hLeb.
have hY := @giusti_2_14_cube_integral_summable (fun _ => 0) hMeas hU.
have hI := @giusti_2_3_centered_integral R n root W N hN hSep (fun _ => 0)
  hU (giusti_2_14_cube_integral (fun _ => 0)) hY s.
have e : @giusti_jn_centered_length R n root W N (fun _ => 0)
    (giusti_2_14_cube_integral (fun _ => 0)) s = fun _ => 0.
  apply: funext=> x.
  rewrite /giusti_jn_centered_length /giusti_jn_centered /giusti_jn_average
    giusti_2_14_cube_integral_zero scaler0 subr0 /giusti_jn_vector_cutoff.
  by case: (pselect (Q s x))=> hx; rewrite (real_seminorm_zero hN.1).
rewrite e in hI.
exact: EFin_inj (measure_integral_unique hI (real_total_zero_integral hLeb)).
Qed.
End CubeMeans.
