(** Federer (1969), 2.4.14, p. 88, applied with the
    characteristic function of a finite-measure set in 4.5.15, p. 511. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueBoxes MetricClosedBalls TopologicalBorel
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  MeasureCharacteristicIntegral MeasureHolderScalar MeasureLpNorm MeasureLpPowerIntegral
  MeasureDensity MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialScalarProduct PartialNormPower SummableRealFunctionUP CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasurableNormedCharacteristic
  RealPower ExtendedPositivePower TotalScalarLpUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeasureHolderOnSet.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation lp p f := (@measure_lp_norm R X R^o mu (fun x : R^o => `|x|) p (total_scalar_function f)).

Local Lemma characteristic_lp_norm (A : set X) (s : X -> R) b q :
  is_characteristic_function A s -> measure_measurable mu A -> mu A=b%:E ->
  1<=q -> lp q s=(real_power b q^-1)%:E.
Proof.
move=> hs hA hb hq.
have hq0 : 0<q := lt_le_trans ltr01 hq.
have hMeas := (@measurable_normed_characteristic R X mu hm A s hs hA).1.
have hInt := @measure_characteristic_integral R X mu hm A s hs hA.
rewrite hb in hInt.
have hPow x : real_power `|s x| q=s x.
  case: (pselect (A x))=> hx.
  - by rewrite (characteristic_on_set hs hx) normr1 real_power_one_base.
  - by rewrite (characteristic_off_set hs hx) normr0 real_power_zero_base ?gt_eqF.
have hP : is_measure_integral mu
    (partial_norm_power (fun y : R => `|y|) q (total_scalar_function s)) b%:E.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hInt)=> x z.
  rewrite real_total_integrand_graph; split.
  - move=> hz; exists (s x); by split=> //; rewrite hPow.
  - move=> [a [ha hz]]; have e : s x=a := ha.
    by rewrite -e hPow in hz.
have e := @measure_lp_norm_of_integral R X R^o (fun y : R => `|y|)
  (scalar_absolute_value_norm R) mu q (total_scalar_function s) b%:E hm hq hMeas hP.
exact e.
Qed.

(** Source for [measure_holder_on_finite_set]: the application
    of 2.4.14, p. 88, to the ball in Federer 4.5.15, p. 511. *)
Theorem measure_holder_on_finite_set (p q a b : R) (g : X -> R) (A : set X) :
  1 <= p -> 1 <= q -> p^-1+q^-1 = 1 -> measure_measurable mu A -> mu A=b%:E ->
  @is_measure_measurable_function R X (real_norm_metric_space (@scalar_absolute_value_norm R))
    mu (total_scalar_function g) -> lp p g=a%:E ->
  exists c : R, is_measure_subset_integral mu A (real_total_integrand g) c%:E /\
    `|c| <= a * real_power b q^-1.
Proof.
move=> hp hq hpq hA hb hMeas hNorm.
pose s := @CharacteristicFunction.value R X A.
have hs := @CharacteristicFunction.laws R X A.
have hSM := (@measurable_normed_characteristic R X mu hm A s hs hA).1.
have hSN := @characteristic_lp_norm A s b q hs hA hb hq.
have [c [hI hc]] := @measure_holder_scalar_finite R X mu hm p q a (real_power b q^-1)
  (total_scalar_function g) (total_scalar_function s) hp hq hpq hMeas hSM hNorm hSN.
exists c; split; last exact hc.
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hI)=> x z.
rewrite partial_scalar_product_graph partial_function_zero_extension_graph real_total_integrand_graph.
have eG : (exists a b, partial_function_graph (total_scalar_function g) x a /\
      partial_function_graph (total_scalar_function s) x b /\ (a*b)%:E=z) <-> (g x*s x)%:E=z.
  split; last by move=> e; exists (g x), (s x); split=> //; split.
  move=> [u [v [hu [hv e]]]].
  have eu : g x=u := hu; have ev : s x=v := hv.
  by rewrite eu ev.
rewrite eG; case: (pselect (A x))=> hx.
- have eS : s x = 1 := characteristic_on_set hs hx.
  rewrite eS mulr1.
  split; first by move=> h; left; split.
  by move=> [[_ h]|[hn _]]; [exact h|case: (hn hx)].
- have eS : s x = 0 := characteristic_off_set hs hx.
  rewrite eS mulr0.
  split; first by move=> h; right; split.
  by move=> [[hy _]|[_ h]]; [case: (hx hy)|exact (esym h)].
Qed.
End MeasureHolderOnSet.
