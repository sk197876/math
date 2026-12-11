(** Giusti (2003), Theorems 2.12 and 2.13, pp. 64–66.
    Express the power integral by integrating the measures of strict
    superlevels, using the original real Lebesgue measure for the levels. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureIntegralUniqueness MeasureExtendedCharacteristicIntegral
  PartialFunctionUP PartialFunctionBasic
  CountablyMeasurableUP CountablyMeasurableProduct ProductMeasure ProductMeasureUP TotalNonnegativeProductIntegral
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  LebesgueScalarMeasure ExtendedRealOrderTopology RealPower RealPowerRadialIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed LatticeL1ApproximationLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DistributionIntegral.
Variable R : realType.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Definition giusti_distribution_weight (p t : R) :=
  if 0 < t then p * real_power t (p-1) else 0.

Definition giusti_distribution_slice (p a t : R) :=
  if t < a then giusti_distribution_weight p t else 0.

Lemma giusti_distribution_weight_nonnegative (p t : R) :
  0 < p -> 0 <= giusti_distribution_weight p t.
Proof.
move=> hp; rewrite /giusti_distribution_weight; case: ifP=> // _.
exact: mulr_ge0 (ltW hp) (real_power_nonnegative _ _).
Qed.

Lemma giusti_marcinkiewicz_scalar_off_point (a : R) :
  measure_almost_everywhere Leb [set t : R | t != a].
Proof.
have e : (~` [set t : R | t != a]) = [set a].
  apply/seteqP; split=> t.
  - change ((~ is_true (t != a)) -> t=a).
    case e : (t == a); first by move=> _; exact/eqP.
    by move=> ht; exfalso; apply: ht.
  by move=> ->; change (~ is_true (a != a)); rewrite eqxx.
by rewrite /measure_almost_everywhere e lebesgue_scalar_singleton.
Qed.

Lemma giusti_distribution_slice_power (p a : R) :
  0 < p -> 0 <= a -> Int (giusti_distribution_slice p a) (real_power a p).
Proof.
move=> hp ha.
case: (ltP 0 a)=> haPos.
- have h := @positive_radius_power_integral R p a hp haPos.
  have hi := @real_total_integral_scale R R Leb hLeb _ _ p h.
  rewrite mulrA mulfV ?mul1r 1?lt0r_neq0 // in hi.
  apply: (@measure_integral_almost_equal R R Leb hLeb _ _ _ hi).
  apply: (measure_almost_everywhere_mono hLeb _ (giusti_marcinkiewicz_scalar_off_point a))=> t ht.
  exists (giusti_distribution_slice p a t)%:E; split; last exact/real_total_integrand_graph.
  rewrite real_total_integrand_graph.
  rewrite /giusti_distribution_slice /giusti_distribution_weight /positive_radius_power.
  case h0 : (0<t); last by rewrite /= mulr0; case: (t<a).
  have ht' : (t <= a) = (t < a) by rewrite le_eqVlt (negPf ht).
  by rewrite /= ht'; case: (t<a); rewrite ?mulr0.
have ea : a = 0 by apply/eqP; rewrite eq_le ha haPos.
rewrite ea (real_power_zero_base (lt0r_neq0 hp)).
have -> : giusti_distribution_slice p 0 = (fun _ : R => 0).
  apply: funext=> t; rewrite /giusti_distribution_slice /giusti_distribution_weight.
  by case ht : (t<0); rewrite // (lt_gtF ht).
exact: (@real_total_zero_integral R R Leb hLeb).
Qed.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable u : X -> R.
Variable p : R.
Local Notation prod := (product_measure hLeb hm).

Theorem giusti_2_12_distribution_power_integral (v : \bar R) :
  0 < p -> (forall x, 0 <= u x) ->
  measure_countably_measurable mu setT ->
  (forall t, measure_measurable mu [set x | t < u x]) ->
  is_measure_measurable_function prod
    (partial_function_total (fun z : R*X =>
      ((giusti_distribution_slice p (u z.2) z.1)%:E : extended_real_line R))) ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) p)) v ->
  is_measure_integral Leb
    (partial_function_total (fun t =>
      ((giusti_distribution_weight p t)%:E*mu [set x | (t < u x)%R])%E)) v.
Proof.
move=> hp hu hCount hLevel hJoint hi.
pose F (z : R*X) := (giusti_distribution_slice p (u z.2) z.1)%:E.
have hProd := @product_whole_countably_measurable R R X Leb mu hLeb hm
  (lebesgue_scalar_countably_measurable R) hCount.
have hPos z : (0 <= F z)%E.
  rewrite /F lee_fin /giusti_distribution_slice.
  by case: ifP=> _; [exact: giusti_distribution_weight_nonnegative hp | exact: lexx].
have hH x : is_measure_integral Leb (partial_function_total (fun t : R => F (t,x)))
    (real_power (u x) p)%:E.
  apply: (measure_integral_graph_equivalent _ (giusti_distribution_slice_power hp (hu x)))=> t z.
  by rewrite real_total_integrand_graph.
have hV t : is_measure_integral mu (partial_function_total (fun x : X => F (t,x)))
    ((giusti_distribution_weight p t)%:E*mu [set x | (t < u x)%R])%E.
  pose A := [set x | t < u x].
  pose s := @CharacteristicFunction.value R X A.
  have hS := @CharacteristicFunction.laws R X A.
  have hp0 : (0 <= (giusti_distribution_weight p t)%:E)%E.
    rewrite lee_fin; exact: giusti_distribution_weight_nonnegative hp.
  have h := @measure_nonnegative_extended_characteristic_integral R X mu hm A s
    (giusti_distribution_weight p t)%:E hS (hLevel t) hp0.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  change (((giusti_distribution_weight p t)%:E*(s x)%:E)%E = z <-> F (t,x) = z).
  rewrite /F /giusti_distribution_slice.
  case hx : (t < u x).
  - have hA : A x := hx.
    by rewrite /s (characteristic_on_set hS hA) mule1.
  have hA : ~A x by rewrite /A /= hx.
  by rewrite /s (characteristic_off_set hS hA) mule0.
have hHorizontal := @total_nonnegative_product_sections R R X Leb mu hLeb hm
  F (fun x => (real_power (u x) p)%:E) hProd hPos hJoint hH.
have hVertical := @total_nonnegative_product_vertical_sections R R X Leb mu hLeb hm
  F (fun t => ((giusti_distribution_weight p t)%:E*mu [set x | (t < u x)%R])%E)
  hProd hPos hJoint hV.
have hi' : is_measure_integral mu (partial_function_total (fun x => (real_power (u x) p)%:E)) v.
  apply: (measure_integral_graph_equivalent _ hi)=> x z.
  by rewrite real_total_integrand_graph.
by rewrite (measure_integral_unique hHorizontal hi') in hVertical.
Qed.
End DistributionIntegral.
