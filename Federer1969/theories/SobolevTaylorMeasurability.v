(** Federer (1969), 5.2.4, p. 538, measurability of the real-valued
    majorants in the Taylor integral. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import RealMetricBackground RealNormUP NormMetric
  ExtendedRealOrderTopology MeasurableRealEmbedding CompactScalarVectorIdentification
  BorelFunctionUP BorelFunctionBasic BorelContinuousRegion TopologicalBorel
  MeasureUP MeasureRestriction MeasureAlmostBasic MeasurableFunctionUP
  PartialFunctionBasic PartialFunctionPreimages MeasurableGraphEquivalence
  CountablyMeasurableUP CountablyMeasurableFunctions CountablyMeasurableBasic CountablyMeasurableNullModification
  MeasureBasic MeasureSplit SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [sobolev_borel_total_measurable]: the conversion of the
    Borel majorants in Federer 5.2.4, p. 538, to measurable integrands.
    A source restriction inherits Borel measurability from the original
    measure. *)
Lemma sobolev_borel_total_measurable (R : realType)
    (X Y : topologicalType) (mu : set X -> \bar R)
    (hm : is_measure mu) (hB : forall B, borel_set B -> measure_measurable mu B)
    (f : X -> Y) :
  is_borel_function f -> is_measure_measurable_function mu (partial_function_total f).
Proof.
move=> hf; constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hm.
- move=> U hU; rewrite partial_function_total_preimage; exact: hB _ (hf _ hU).
Qed.

(** Source for [sobolev_borel_scalar_integrand_measurable]: the Borel
    real majorants in the integral of Federer 5.2.4, p. 538, under the
    finite-real inclusion into the extended-real integral. *)
Lemma sobolev_borel_scalar_integrand_measurable (R : realType)
    (X : topologicalType) (mu : set X -> \bar R)
    (hm : is_measure mu) (hB : forall B, borel_set B -> measure_measurable mu B)
    (f : X -> real_line_metric R) :
  is_borel_function f -> is_measure_measurable_function mu (real_total_integrand f).
Proof.
move=> hf.
have h := @measurable_total_real_embedding R X mu hm f
  (@sobolev_borel_total_measurable R X (real_line_metric R) mu hm hB f hf).
apply: (measurable_function_graph_equivalent _ h)=> x z.
by rewrite real_total_integrand_graph.
Qed.

(** Source for [sobolev_borel_scalar_norm_measurable]: the normed scalar
    formulation of the same measurability needed for Hölder's inequality
    in Federer 5.2.4, p. 538. *)
Lemma sobolev_borel_scalar_norm_measurable (R : realType)
    (X : topologicalType) (mu : set X -> \bar R)
    (hm : is_measure mu) (hB : forall B, borel_set B -> measure_measurable mu B)
    (f : X -> real_line_metric R) :
  is_borel_function f -> is_measure_measurable_function mu
    (partial_function_total (fun x => (f x : real_norm_metric_space (scalar_absolute_value_norm R)))).
Proof.
move=> hf; apply: (sobolev_borel_total_measurable hm hB).
exact: (borel_function_composition hf
  (continuous_borel_function (@real_scalar_norm_identity_continuous R))).
Qed.

(** Source for [sobolev_borel_scalar_countably_measurable]: the Fubini
    hypothesis for the Taylor majorant in Federer 5.2.4, p. 538.
    Both measures there are restricted to sets of finite measure. *)
Lemma sobolev_borel_scalar_countably_measurable (R : realType)
    (X : topologicalType) (mu : set X -> \bar R)
    (hm : is_measure mu) (hB : forall B, borel_set B -> measure_measurable mu B)
    (f : X -> real_line_metric R) :
  (mu setT < +oo)%E -> is_borel_function f ->
  is_countably_measure_measurable_function mu
    (0 : extended_real_line R) (real_total_integrand f).
Proof.
move=> hmT hf.
apply: (countably_measurable_function_on_countable_source hm).
- exact: extended_real_zero_closed.
- exact: finite_measurable_set_countably_measurable (measure_measurable_whole hm) hmT.
- exact: (@sobolev_borel_scalar_integrand_measurable R X mu hm hB f hf).
Qed.
