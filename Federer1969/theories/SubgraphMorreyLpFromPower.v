(** Federer (1969), 4.5.15, pp. 510–511. Convert the
    finite signed height power supplied by the
    subcritical estimate into its finite Lp membership. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormMetric RealPower TotalScalarLpUP TotalScalarSupport
  MeasureLpNorm MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  CountablyMeasurableUP CountablyMeasurableBasic CountablyMeasurableSubsets MeasurableFunctionUP
  PartialNormPower PartialFunctionUP SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_morrey_supported_lp_from_power]:
    finite-p norm and finite support in Federer 2.4.12,
    pp. 86–87, applied to the height power of 4.5.15,
    pp. 510–511. *)
Lemma subgraph_morrey_supported_lp_from_power
    (R : realType) (X : choiceType) (mu : set X -> \bar R) (hm : is_measure mu)
    (p : R) (f : X -> R) (K : set X) (D : R) :
  1 <= p -> is_measure_measurable_function mu (total_scalar_function f) ->
  measure_measurable mu K -> (mu K < +oo)%E ->
  (forall x, ~ K x -> f x = 0) ->
  is_measure_integral mu (real_total_integrand (fun x => real_power `|f x| p)) D%:E ->
  total_scalar_lp mu p%:E f.
Proof.
move=> hp hf hK hFinite hOff hD.
have hI : is_measure_integral mu
    (partial_norm_power (fun z : R => `|z|) p (total_scalar_function f)) D%:E.
  apply: (measure_integral_graph_equivalent _ hD)=> x z.
  rewrite real_total_integrand_graph.
  split.
  - by move=> hz; exists (f x).
  - move=> [a [ha hz]]; have e : f x = a := ha.
    by rewrite -e in hz.
have hNorm := @measure_lp_norm_of_integral R X R^o (fun z : R => `|z|)
  (@scalar_absolute_value_norm R) mu p (total_scalar_function f) D%:E hm hp hf hI.
split; first by rewrite lee_fin.
split=> //; split.
- change (@measure_lp_norm R X R^o mu (fun z : R => `|z|%R) p (total_scalar_function f)< +oo)%E.
  by rewrite hNorm; exact: ltry.
- constructor=> //.
  apply: (@measurable_subset_countably_measurable R X mu hm _ K
    (@total_scalar_nonzero_locus_measurable R X mu hm f hf)).
  + move=> x [z [hz hn]]; apply: contrapT=> hx.
    have ex : f x = z := hz.
    by move: hn; rewrite -ex hOff.
  + exact: (finite_measurable_set_countably_measurable hK hFinite).
Qed.
