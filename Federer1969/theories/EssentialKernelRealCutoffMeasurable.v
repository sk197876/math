(** Federer (1969), 5.2.7, p. 542, using 2.4.10, p. 85:
    restriction of a measurable real kernel integrand to a measurable set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableTotalCutoff PartialFunctionBasic SummableRealFunctionUP ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [kernel_real_cutoff_measurable]: Federer 5.2.7,
    p. 542, the ball restrictions of the original real integrands.
    The zero extension uses the original scalar Lebesgue graph from
    2.4.10 rather than a different integral convention. *)
Lemma kernel_real_cutoff_measurable (R:realType) (X:choiceType)
    (mu:set X->\bar R) (hm:is_measure mu) (A:set X) (f:X->R) :
  measure_measurable mu A -> is_measure_measurable_function mu (real_total_integrand f) ->
  is_measure_measurable_function mu (real_total_integrand (fun x=>if pselect (A x) then f x else 0)).
Proof.
move=>hA hF.
have hRaw : is_measure_measurable_function mu
    (partial_function_total (fun x=>(f x)%:E : extended_real_line R)).
  apply: (measurable_function_graph_equivalent _ hF)=>x z.
  by rewrite real_total_integrand_graph.
have hCut := @measurable_total_cutoff R X (extended_real_line R) mu hm A
  (fun x=>(f x)%:E) 0%E hA hRaw.
apply: (measurable_function_graph_equivalent _ hCut)=>x z.
rewrite real_total_integrand_graph.
change (((if pselect (A x) then (f x)%:E else 0%E)=z) <->
  ((if pselect (A x) then f x else 0)%:E=z)).
by case:(pselect (A x)).
Qed.
