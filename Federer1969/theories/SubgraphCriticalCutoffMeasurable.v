(** Federer (1969), 4.5.15, p. 511. The log-log height and the
    differentiated profile are continuous on the active annulus.
    Their zero extensions are measurable by 2.3.2, p. 73. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import RealMetricBackground MeasureUP PartialFunctionUP PartialFunctionBasic
  MeasurableFunctionUP MeasurableRealEmbedding MeasurableGraphEquivalence TopologicalBorel BorelFunctionBasic
  BorelContinuousRegion SobolevTaylorMeasurability SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_critical_cutoff_measurable]:
    zero extension of the profile in Federer 4.5.15, p. 511,
    using relative inverse images of open sets as in 2.3.2,
    p. 73, and the zero extension of 2.4.10, p. 85. *)
Lemma subgraph_critical_cutoff_measurable (R : realType) (X Y : topologicalType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (hB : forall B, borel_set B -> measure_measurable mu B)
    (P : X -> bool) (f : X -> Y) (zero : Y) :
  borel_set [set x | P x] -> (forall x, P x -> {for x, continuous f}) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => if P x then f x else zero)).
Proof.
move=> hP hF.
have h := @borel_continuous_region_extension X Y [set x | P x] f zero hP hF.
have e : (fun x => if pselect ([set y | P y] x) then f x else zero) =
    (fun x => if P x then f x else zero).
  apply: funext=> x; case: pselect=> hx.
  - by rewrite (hx : P x).
  - by case hQ : (P x)=> //; exfalso; exact: hx hQ.
rewrite e in h.
exact: (@sobolev_borel_total_measurable R X Y mu hm hB _ h).
Qed.

(** Source for [subgraph_critical_scalar_cutoff_measurable]:
    finite real version for the weighted radial integrands in the
    displayed equality of Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_scalar_cutoff_measurable (R : realType)
    (X : topologicalType) (mu : set X -> \bar R) (hm : is_measure mu)
    (hB : forall B, borel_set B -> measure_measurable mu B)
    (P : X -> bool) (f : X -> real_line_metric R) :
  borel_set [set x | P x] -> (forall x, P x -> {for x, continuous f}) ->
  is_measure_measurable_function mu
    (real_total_integrand (fun x => if P x then f x else 0)).
Proof.
move=> hP hF.
have h := @measurable_total_real_embedding R X mu hm _
  (@subgraph_critical_cutoff_measurable R X (real_line_metric R) mu hm hB P f 0 hP hF).
apply: (measurable_function_graph_equivalent _ h)=> x z.
rewrite real_total_integrand_graph.
reflexivity.
Qed.
