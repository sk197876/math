(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    The coefficient averages and the averages of their
    derivatives are Banach integrals on the unit interval.
    The integral preserves a uniform norm bound there. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality set_interval.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP MeasureUP MeasureRestriction
  MeasurableFunctionUP MeasurableTotalBasic MeasurableTotalPiecewise PartialFunctionUP PartialFunctionBasic
  LebesgueScalarMeasure EuclideanLebesgueBoxes BoundedRestrictedVectorIntegrability AdmissibleDeformationRectifiableRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureVectorIntegralUP MeasureVectorIntegralAlmostEquality TotalVectorIntegralAlmostDominatedNorm
  FiniteMeasureBoundedNorm SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetIntervalAverage.
Variables (R : realType) (Y : lmodType R) (N : Y -> R) (hN : is_real_norm N).
Local Notation T := (real_norm_metric_space hN).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation measure_Leb := (lebesgue_scalar_is_measure R).
Local Notation I := (`[0,1]%classic : set R).
Local Notation mu := (measure_restrict Leb I).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb I).
Local Notation total f := (partial_function_total (fun t : R => (f t : T))).

Theorem mk2_10_5_unit_interval_average (C : set T) (f : R -> Y) (M : R) :
  is_complete_metric_space [the metricType R of T] -> countable C -> dense C ->
  is_measure_measurable_function Leb (total f) -> 0 <= M -> (forall t, I t -> N (f t) <= M) ->
  exists v : Y, is_measure_vector_integral mu (total f) v /\ N v <= M.
Proof.
move=> complete count_C dense_C measurable_f M0 bound.
have Leb_I : Leb I = (1:R)%:E by rewrite lebesgue_scalar_segment ?ler01 // subr0.
have vol : mu setT=(1:R)%:E by rewrite /measure_restrict setIT Leb_I.
pose cut t := if pselect (I t) then f t else 0.
have measurable_cut : is_measure_measurable_function Leb (total cut).
  apply: (@measurable_total_piecewise R R T Leb measure_Leb I (fun t => (f t : T)) (fun _ => (0%R:T))).
  - exact: lebesgue_scalar_segment_measurable.
  - exact measurable_f.
  exact: (@measurable_total_constant R R T Leb measure_Leb (0%R:T)).
have global t : N (cut t) <= M.
  rewrite /cut; case: pselect=> [inside|outside]; first exact: bound.
  by rewrite (real_seminorm_zero hN.1).
have [v integral] := @bounded_restricted_vector_integral_exists R R Y N hN complete C Leb measure_Leb
  I 1 M cut count_C dense_C Leb_I measurable_cut global.
have inside := @measure_restrict_almost_everywhere_set R R Leb measure_Leb I.
have agree : measure_almost_equal mu (total cut) (total f).
  apply: (@measure_almost_everywhere_mono R R mu measure_mu _ _ _ inside)=> t within.
  exists (f t); split; last by [].
  by change (cut t=f t); rewrite /cut; case: pselect.
have actual := @measure_vector_integral_almost_equal R R Y N hN mu measure_mu _ _ v integral agree.
have Iconst := @finite_measure_constant_integral R R mu measure_mu 1 M vol.
rewrite mulr1 in Iconst.
have const : is_measure_integral mu (real_total_integrand (fun _ : R => M)) M%:E.
  by apply: (measure_integral_graph_equivalent _ Iconst)=> t z; rewrite real_total_integrand_graph.
exists v; split; first exact actual.
apply: (@total_vector_integral_almost_dominated_norm R R Y N hN mu measure_mu f v (fun _ => M) M actual const).
apply: (@measure_almost_everywhere_mono R R mu measure_mu _ _ _ inside)=> t within.
exact: bound t within.
Qed.

End DecayJetIntervalAverage.
