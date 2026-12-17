(** Federer (1969), 4.5.15, p. 510. Apply Hölder, 2.4.14,
    p. 88, to the actual gradient norm and the power of |f|.
    Both Lp values are supplied by their power integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric PartialFunctionUP PartialFunctionBasic
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP SummableRealFunctionUP TotalScalarLpUP RealPower
  PartialNormPower PartialNormProduct MeasureLpNorm MeasureHolderNormProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphSobolevHolder.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation hN := (@scalar_absolute_value_norm R).
Local Notation N := (fun x : R^o => `|x|).

Local Lemma subgraph_sobolev_holder_norm p A (f : X -> R) :
  1<=p -> (forall x, 0<=f x) ->
  is_measure_measurable_function mu (total_scalar_function f) ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (f x) p)) A%:E ->
  @measure_lp_norm R X R^o mu N p (total_scalar_function f) = (real_power A p^-1)%:E.
Proof.
move=> hp hf hM hI.
have h := @measure_lp_norm_of_integral R X R^o N hN mu p (total_scalar_function f) A%:E hm hp hM.
apply: h; apply: (measure_integral_graph_equivalent _ hI)=> x z.
rewrite real_total_integrand_graph; split.
- move=> hz; exists (f x); by split=> //; rewrite (ger0_norm (hf x)).
- move=> [a [ha hz]].
  have e : f x = a := ha.
  by rewrite -e (ger0_norm (hf x)) in hz.
Qed.

(** Source for [subgraph_sobolev_holder]: the second estimate
    in the subcritical proof of Federer 4.5.15, p. 510. *)
Theorem subgraph_sobolev_holder p q (f g : X -> R) I G :
  1 <= p -> 1 <= q -> p^-1 + q^-1 = 1 -> (forall x, 0 <= f x) -> (forall x, 0 <= g x) ->
  is_measure_measurable_function mu (total_scalar_function f) ->
  is_measure_measurable_function mu (total_scalar_function g) ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (f x) p)) I%:E ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (g x) q)) G%:E ->
  exists A : R, 0<=A /\
    is_measure_integral mu (real_total_integrand (fun x => f x * g x)) A%:E /\
    A <= real_power I p^-1 * real_power G q^-1.
Proof.
move=> hp hq hpq hf hg hMF hMG hI hG.
have hIFn := @subgraph_sobolev_holder_norm p I f hp hf hMF hI.
have hGFn := @subgraph_sobolev_holder_norm q G g hq hg hMG hG.
have [A [hA [hInt hLe]]] := @measure_holder_finite_norms R X R^o R^o N N hN hN mu hm p q
  _ _ (total_scalar_function f) (total_scalar_function g) hp hq hpq hMF hMG hIFn hGFn.
exists A; split=> //; split; last exact hLe.
apply: (measure_integral_graph_equivalent _ hInt)=> x z.
rewrite (@partial_norm_product_graph R X R^o R^o N N hN hN) real_total_integrand_graph.
split.
- move=> [a [b [ha [hb hZ]]]].
  have eA : f x = a := ha.
  have eB : g x = b := hb.
  by rewrite -eA -eB (ger0_norm (hf x)) (ger0_norm (hg x)) in hZ.
- move=> hz; exists (f x), (g x); split=> //; split=> //.
  by rewrite (ger0_norm (hf x)) (ger0_norm (hg x)).
Qed.
End SubgraphSobolevHolder.
