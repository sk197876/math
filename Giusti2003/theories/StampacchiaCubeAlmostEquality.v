(** Giusti (2003), Theorem 2.14. Cubical means, oscillations
    and the partition step depend on the almost-everywhere
    class, as required for the weak-gradient solution operator
    in section 10.4. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP RealNormUP NormMetric CompleteMetricUP
  VectorDaniellHypotheses MeasureIntegralUP MeasurableFunctionUP MeasurableAlmostModification
  MeasureVectorIntegralUP MeasureVectorIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureIntegralAlmostEquality
  MeasureIntegralUniqueness PartialFunctionBasic SummableRealFunctionUP
  AdmissibleDeformationRectifiableRestriction TotalScalarCutoff.
From Giusti2003 Require Import CalderonZygmundCubes JohnNirenbergCubes JohnNirenbergCellMeans JohnNirenbergMeanField
  StampacchiaCubeMeans StampacchiaCubeOperator StampacchiaCubePartition PartitionOscillation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StampacchiaCubeAlmostEquality.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable root : set E.
Local Notation S := [the choiceType of (giusti_jn_cube root)].
Local Notation Q := (@giusti_jn_cube_domain R n root).
Variables (W : lmodType R) (N : W -> R).
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Hypotheses (hSep : is_separable_normed_space hN) (hComplete : is_complete_metric_space T).
Local Notation y := (@giusti_2_14_cube_integral R n root W N hN).
Local Notation osc u := (@giusti_jn_oscillation R n root W N u (y u)).
Local Notation length u := (@giusti_jn_centered_length R n root W N u (y u)).
Local Notation cut := (@giusti_jn_vector_cutoff R E W).
Local Notation Meas u := (is_measure_measurable_function Leb (partial_function_total (u : E -> T))).
Local Notation Summable u := (is_measure_summable Leb (real_total_integrand (fun x => N (u x)))).
Local Notation AE u v := (measure_almost_everywhere Leb [set x : E | u x=v x]).
Variables (u v : E -> W).
Hypotheses (hu : Meas u) (hU : Summable u) (hUV : AE u v).

Lemma giusti_2_14_field_almost_equal : Meas v /\ Summable v.
Proof.
split.
- apply: (@measurable_function_almost_equal R E T Leb hLeb _ _ hu).
  exact: (@measure_almost_equal_total R E T Leb (fun x => (u x : T)) (fun x => (v x : T))).2 hUV.
have [a ha] := hU.
exists a.
apply: (@measure_integral_almost_equal R E Leb hLeb _ _ _ ha).
apply: (@measure_almost_everywhere_mono R E Leb hLeb _ _ _ hUV)=> x hx.
exists ((N (u x))%:E); rewrite !real_total_integrand_graph.
by rewrite hx.
Qed.

Lemma giusti_2_14_cube_mean_almost_equal s : y u s=y v s.
Proof.
have hu0 := @giusti_2_14_cube_integral_summable R n root W N hN hSep hComplete u hu hU s.
have hEq : @measure_almost_equal R E T Leb
  (partial_function_total (cut (Q s) u : E -> T)) (partial_function_total (cut (Q s) v : E -> T)).
  apply: (@measure_almost_equal_total R E T Leb _ _).2.
  apply: (@measure_almost_everywhere_mono R E Leb hLeb _ _ _ hUV)=> x hx.
  change (cut (Q s) u x=cut (Q s) v x).
  rewrite /cut /giusti_jn_vector_cutoff.
  by case: (pselect (Q s x))=> // _; exact: hx.
have hv0 := @measure_vector_integral_almost_equal R E W N hN Leb hLeb _ _ _ hu0 hEq.
have hv1 := @giusti_2_14_cube_integral_spec R n root W N hN v s (ex_intro _ _ hv0).
exact: (@measure_vector_integral_unique R E W N hN Leb _ _ _ hv0 hv1).
Qed.

Lemma giusti_2_14_cube_oscillation_almost_equal s : osc u s=osc v s.
Proof.
have [hv hV] := giusti_2_14_field_almost_equal.
have hu0 := @giusti_2_14_cube_integral_summable R n root W N hN hSep hComplete u hu hU.
have hv0 := @giusti_2_14_cube_integral_summable R n root W N hN hSep hComplete v hv hV.
have hI := @giusti_2_3_centered_integral R n root W N hN hSep u hU (y u) hu0 s.
have hJ := @giusti_2_3_centered_integral R n root W N hN hSep v hV (y v) hv0 s.
have hA : measure_almost_equal Leb (real_total_integrand (length u s)) (real_total_integrand (length v s)).
  apply: (@measure_almost_everywhere_mono R E Leb hLeb _ _ _ hUV)=> x hx.
  have e : length u s x=length v s x.
    rewrite /giusti_jn_centered_length /giusti_jn_centered /giusti_jn_average /giusti_jn_vector_cutoff.
    case: (pselect (Q s x))=> hs; last by [].
    by rewrite giusti_2_14_cube_mean_almost_equal hx.
  exists ((length u s x)%:E).
  by rewrite !real_total_integrand_graph e.
have hK := @measure_integral_almost_equal R E Leb hLeb _ _ _ hI hA.
exact: EFin_inj (measure_integral_unique hK hJ).
Qed.

Theorem giusti_2_14_cube_operator_almost_equal (F : {fset S}) :
  @giusti_2_14_cube_operator R n root F W N hN u =
  @giusti_2_14_cube_operator R n root F W N hN v.
Proof.
apply: funext=> x.
rewrite /giusti_2_14_cube_operator /giusti_2_14_cube_partition_step /giusti_partition_step.
apply: eq_bigr=> i _.
by rewrite /total_scalar_cutoff giusti_2_14_cube_oscillation_almost_equal.
Qed.
End StampacchiaCubeAlmostEquality.
