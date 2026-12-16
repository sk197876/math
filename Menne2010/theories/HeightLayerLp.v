(** Menne (2010), proof of Lemma 3.15(6), pp. 396–398, and
    Menne (2012), proof of Lemma 5.7(8), pp. 33–34. Domination of
    nonnegative height distributions gives the finite-q estimate.
    The gain in each superlevel threshold and the multiplier of
    its measure become separate factors after taking the qth root. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureIntegralBounds
  MeasureNonnegativeLowerIntegral MeasureTotalPositiveScale PartialExtendedOrderLoci
  SummableRealFunctionUP CountablyMeasurableUP PartialFunctionBasic
  RealPower ExtendedPositivePower ExtendedPowerProduct.
From Menne2010 Require Import HeightLayerComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightLayerLp.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (measure_mu : is_measure mu) (measure_nu : is_measure nu)
  (countable_mu : measure_countably_measurable mu setT)
  (countable_nu : measure_countably_measurable nu setT).
Variables (f : X -> R) (g : Y -> R).
Hypotheses (f0 : forall x, 0 <= f x) (g0 : forall y, 0 <= g y)
  (meas_f : forall t : R, 0 < t -> measure_measurable mu [set x | t < f x])
  (meas_g : forall t : R, 0 < t -> measure_measurable nu [set y | t < g y]).

Theorem menne_height_lp_of_superlevels (p c k : R) a b :
  1 <= p -> 0 < c -> 0 < k ->
  (forall t : R, 0 < t -> (mu [set x | (t < f x)%R] <= c%:E * nu [set y | (t < k*g y)%R])%E) ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (f x) p)) a ->
  is_measure_integral nu (real_total_integrand (fun y => real_power (g y) p)) b ->
  (extended_positive_power a p^-1 <=
    (k*real_power c p^-1)%:E * extended_positive_power b p^-1)%E.
Proof.
move=> p1 c0 k0 compare f_int g_int.
have p0 := lt_le_trans ltr01 p1.
have inv0 : 0 < p^-1 by rewrite invr_gt0.
pose F x := real_power (f x) p.
pose G y := real_power (k*g y) p.
pose W y := real_power (g y) p.
have F0 x : 0 <= F x := real_power_nonnegative _ _.
have G0 y : 0 <= G y := real_power_nonnegative _ _.
have g_gain y : 0 <= k*g y := mulr_ge0 (ltW k0) (g0 y).
have power_level (v : R) t : 0 <= v -> 0 < t ->
    (t < real_power v p) = (real_power t p^-1 < v).
  move=> v0 t0.
  by rewrite !ltNge (real_power_le_root v0 (ltW t0) p0).
have F_level t (t0 : 0 < t) :
    [set x | t < F x] = [set x | real_power t p^-1 < f x].
  apply: funext=> x.
  change (is_true (t < F x) = is_true (real_power t p^-1 < f x)).
  by rewrite /F (@power_level (f x) t (f0 x) t0).
have G_level t (t0 : 0 < t) :
    [set y | t < G y] = [set y | real_power t p^-1 < k*g y].
  apply: funext=> y.
  change (is_true (t < G y) = is_true (real_power t p^-1 < k*g y)).
  by rewrite /G (@power_level (k*g y) t (g_gain y) t0).
have F_meas t : 0 < t -> measure_measurable mu [set x | t < F x].
  by move=> t0; rewrite F_level //; apply: meas_f; exact: real_power_strictly_positive.
have G_meas t : 0 < t -> measure_measurable nu [set y | t < G y].
  move=> t0; rewrite G_level //.
  have e : [set y | real_power t p^-1 < k*g y] = [set y | real_power t p^-1/k < g y].
    apply: funext=> y.
    change (is_true (real_power t p^-1 < k*g y) = is_true (real_power t p^-1/k < g y)).
    by rewrite ltr_pdivrMr // [g y*k]mulrC.
  rewrite e; apply: meas_g.
  exact: (divr_gt0 (@real_power_strictly_positive R t p^-1 t0) k0).
have W_integrable : is_measure_integral nu (partial_function_total (fun y => (W y)%:E)) b.
  apply: (@measure_integral_graph_equivalent R Y nu _ _ _ _ g_int)=> y z.
  by rewrite real_total_integrand_graph.
have power_pos_k : 0 < real_power k p := real_power_strictly_positive p k0.
have G_integrable : is_measure_integral nu (real_total_integrand G) ((real_power k p)%:E*b).
  have h := @measure_total_positive_scale_integral R Y nu measure_nu
    (fun y => (W y)%:E) (real_power k p) b power_pos_k W_integrable.
  apply: (@measure_integral_graph_equivalent R Y nu _ _ _ _ h)=> y z.
  rewrite real_total_integrand_graph.
  change (((real_power k p * W y)%:E = z) <-> (G y)%:E = z).
  by rewrite /G /W (real_power_product p (ltW k0) (g0 y)).
have distribution t : 0 < t ->
    (mu [set x | (t < F x)%R] <= c%:E * nu [set y | (t < G y)%R])%E.
  by move=> t0; rewrite F_level // G_level //; apply: compare; exact: real_power_strictly_positive.
have area := @menne_nonnegative_layer_comparison R X Y mu nu measure_mu measure_nu countable_mu
  countable_nu F G F0 G0 F_meas G_meas c _ _ c0 distribution f_int G_integrable.
have nonnegative_integral (T : choiceType) (m : set T -> \bar R) (hm : is_measure m)
    (u : T -> R) v : (forall x, 0 <= u x) -> is_measure_integral m (real_total_integrand u) v -> (0 <= v)%E.
  move=> u0 law.
  have lb := @measure_lower_integral_unique R T m _ _ v
    (measure_lower_integral_specification m _) law.2.2.
  rewrite -lb; apply: (@measure_lower_integral_nonnegative R T m hm).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
  by exists (u x)%:E; split; [apply/real_total_integrand_graph | rewrite lee_fin].
have a0 := @nonnegative_integral X mu measure_mu F a F0 f_int.
have b0 := @nonnegative_integral Y nu measure_nu W b (fun y => real_power_nonnegative (g y) p) g_int.
have cb0 : (0 <= (real_power k p)%:E * b)%E.
  by apply: mule_ge0; [rewrite lee_fin; exact: ltW |].
have bound := @extended_positive_power_monotone R a (c%:E*((real_power k p)%:E*b)) p^-1 a0 area inv0.
rewrite (@extended_positive_power_positive_scale R c p^-1 _ c0 inv0 cb0)
  (@extended_positive_power_positive_scale R (real_power k p) p^-1 b power_pos_k inv0 b0)
  (real_power_root_cancel (ltW k0) p0) muleA -EFinM mulrC in bound.
exact: bound.
Qed.

End HeightLayerLp.
