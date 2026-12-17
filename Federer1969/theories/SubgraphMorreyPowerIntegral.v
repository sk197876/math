(** Federer (1969), 4.5.15, p. 511. The printed
    coefficient uses the power integral of the sum
    of the two density masses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormMetric RealPower TotalScalarLpUP
  TotalScalarLpClosure MeasureLpNorm MeasureLpPowerIntegral
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialNormPower SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_morrey_power_integral_of_lp]:
    exact norm and power integral in Federer 2.4.12,
    pp. 86–87, for the finite coefficient on p. 511
    in the supercritical case of 4.5.15. *)
Lemma subgraph_morrey_power_integral_of_lp
    (R : realType) (X : choiceType) (mu : set X -> \bar R) (hm : is_measure mu)
    (p : R) (g : X -> R) :
  (forall x, 0 <= g x) -> total_scalar_lp mu p%:E g ->
  exists D : R, 0 <= D /\
    is_measure_integral mu (real_total_integrand (fun x => real_power (g x) p)) D%:E.
Proof.
move=> hg hG.
have hp : 1 <= p by move: hG.1; rewrite lee_fin.
have hF := @total_scalar_lp_finite_value R X mu hm p%:E g hG.
pose a := fine (total_scalar_lp_norm mu p%:E g).
have e : @measure_lp_norm R X R^o mu (fun z : R => `|z|) p (total_scalar_function g) = a%:E.
  exact: (esym (fineK hF)).
have hI := @measure_power_integral_from_finite_lp_norm R X R^o
  (fun z : R => `|z|) (@scalar_absolute_value_norm R) mu hm p a
  (total_scalar_function g) hp hG.2.1 e.
exists (real_power a p); split; first exact: real_power_nonnegative.
apply: (measure_integral_graph_equivalent _ hI)=> x z.
rewrite real_total_integrand_graph.
split.
- move=> [c [hc hz]]; have eC : g x = c := hc.
  by rewrite -eC (ger0_norm (hg x)) in hz.
- move=> hz; exists (g x); split; first reflexivity.
  by rewrite (ger0_norm (hg x)).
Qed.
