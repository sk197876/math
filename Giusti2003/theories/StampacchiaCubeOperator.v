(** Giusti (2003), Theorem 2.14, p. 67.
    The actual operator sends a field to its mean oscillation on each
    cube of the finite family. Its quasilinearity constant is one. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP RealNormUP NormMetric CompleteMetricUP
  VectorDaniellHypotheses MeasureIntegralUP MeasureVectorIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP RealPower ConjugateExponents
  RealMetricBackground RealTotalMeasurabilityProjection.
From Giusti2003 Require Import JohnNirenbergCubes JohnNirenbergMeanField
  JohnNirenbergCubeTail JohnNirenbergCellMeans.
From Giusti2003 Require Import StampacchiaCubePartition StampacchiaPartitionStep
  PartitionOscillationRestriction.
From Giusti2003 Require Import StampacchiaCubeMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubeOperator.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable root : set E.
Local Notation S := [the choiceType of (giusti_jn_cube root)].
Local Notation Q := (@giusti_jn_cube_domain R n root).
Local Notation m := (@giusti_jn_cube_mass R n root).
Variable F : {fset S}.
Local Notation I := [the finType of (@fset_sub_type S F)].
Local Notation cells := (fun i : I => Q (val i)).
Hypothesis hDisj : forall i j x, i \in F -> j \in F -> Q i x -> Q j x -> i = j.
Variables (W : lmodType R) (N : W -> R).
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Hypotheses (hSep : is_separable_normed_space hN) (hComplete : is_complete_metric_space T).
Local Notation y := (@giusti_2_14_cube_integral R n root W N hN).
Local Notation osc u := (@giusti_jn_oscillation R n root W N u (y u)).
Local Notation cost p u := (@giusti_jn_cube_cost R n root W N u (y u) p).
Local Notation Meas u := (is_measure_measurable_function Leb (partial_function_total (u : E -> T))).
Local Notation Summable u := (is_measure_summable Leb (real_total_integrand (fun x => N (u x)))).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Definition giusti_2_14_cube_operator u := @giusti_2_14_cube_partition_step R n root F W N u (y u).
Local Notation step := giusti_2_14_cube_operator.

Lemma giusti_2_14_cube_operator_nonnegative u : Meas u -> Summable u -> forall x, 0 <= step u x.
Proof.
move=> hu hU.
apply: (@giusti_2_14_step_nonnegative R E I cells (giusti_jn_cube_partition_disjoint hDisj))=> i.
apply: divr_ge0; last exact: ltW (giusti_jn_cube_mass_positive (val i)).
exact: (@giusti_2_3_centered_nonnegative R n root W N hN hSep u hU (y u)
  (@giusti_2_14_cube_integral_summable R n root W N hN hSep hComplete u hu hU) (val i)).
Qed.

Lemma giusti_2_14_cube_operator_bmo u B :
  0 <= B -> (forall s : S, osc u s / m s <= B) -> forall x, step u x <= B.
Proof.
move=> hB hOsc.
exact: (@giusti_2_14_step_bounded R E I cells (giusti_jn_cube_partition_disjoint hDisj)
  (fun i => osc u (val i)/m (val i)) B hB (fun i => hOsc (val i))).
Qed.

Lemma giusti_2_14_cube_operator_measurable u : Meas u -> Summable u ->
  is_measure_measurable_function Leb (partial_function_total (fun x => (`|step u x| : real_line_metric R))).
Proof.
move=> hu hU.
have hPos := giusti_2_14_cube_operator_nonnegative hu hU.
have hI := @giusti_2_14_cube_partition_moment R n root F hDisj W N u (y u) 1 ltr01.
have e : (fun x => real_power (step u x) 1) = fun x => `|step u x|.
  apply: funext=> x; by rewrite (real_power_one_exponent (hPos x)) (ger0_norm (hPos x)).
rewrite -e.
exact: (@real_total_measurability_projection R E Leb hLeb _ hI.1).
Qed.

Theorem giusti_2_14_cube_operator_subadditive (u v : E -> W) :
  Meas u -> Summable u -> Meas v -> Summable v ->
  Meas (fun x => u x+v x) -> Summable (fun x => u x+v x) ->
  forall x, step (fun t => u t+v t) x <= step u x+step v x.
Proof.
move=> hu hU hv hV hw hW.
pose w := fun x => u x+v x.
have hy a : Meas a -> Summable a -> forall s : S,
    is_measure_vector_integral Leb (partial_function_total (giusti_jn_vector_cutoff (Q s) a : E -> T)) (y a s).
  exact: (@giusti_2_14_cube_integral_summable R n root W N hN hSep hComplete a).
have hY := hy _ hu hU.
have hZ := hy _ hv hV.
have hR := hy w hw hW.
have hVec a (i : I) : Meas a -> Summable a ->
    is_measure_vector_integral (MeasureRestriction.measure_restrict Leb (cells i))
      (partial_function_total (a : E -> T)) (y a (val i)).
  move=> ha hA.
  exact: (@giusti_2_14_restricted_cell_mean R E W N hN hSep Leb hLeb (cells i)
    (giusti_jn_cube_measure (val i)).1 a _ ha hA (hy a ha hA (val i))).
have e (i : I) : y w (val i) = y u (val i)+y v (val i).
  exact: (@giusti_2_14_cube_integral_add R n root W N hN u v (val i) (hY (val i)) (hZ (val i))).
apply: (@giusti_2_14_partition_step_quasilinear R E I Leb hLeb cells (giusti_jn_cube_partition_disjoint hDisj)
  W N hN (fun i => m (val i)) (fun i => giusti_jn_cube_mass_positive (val i))
  u v (fun i => y u (val i)) (fun i => y v (val i))
  (fun i => osc u (val i)) (fun i => osc v (val i)) (fun i => osc w (val i))
  (fun i => hVec u i hu hU) (fun i => hVec v i hv hV)).
- move=> i; exact: (@giusti_2_14_cube_oscillation_restricted R n root W N hN hSep u hU (y u) hY (val i)).
- move=> i; exact: (@giusti_2_14_cube_oscillation_restricted R n root W N hN hSep v hV (y v) hZ (val i)).
move=> i; rewrite -(e i).
exact: (@giusti_2_14_cube_oscillation_restricted R n root W N hN hSep w hW (y w) hR (val i)).
Qed.
End CubeOperator.
