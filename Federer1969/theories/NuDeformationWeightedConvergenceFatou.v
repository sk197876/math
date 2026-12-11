(** Federer (1969), 4.2.26, p. 431. For nonnegative weighted
    measures with the right limiting total integral, the Fatou
    inequality is an equality almost everywhere when the pointwise
    lower limit dominates the target. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology ExtendedRealOrderLimit
  ExtendedLowerLimit ExtendedLowerLimitUP ExtendedConvergentLowerLimit
  TotalExtendedLowerLimit PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralOrderEquality MeasureIntegralComparison MeasureFatou
  MeasureFiniteUpperApproximant.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.

(** Source for [nu_deformation_fatou_equality_almost]: the
    exact limiting average of 4.2.7(1), p. 404, will force
    equality almost everywhere in the Fatou inequality
    (2.4.6, p. 84) for the weighted variations of 4.2.26,
    p. 431. The integrands themselves may be infinite on null sets. *)
Lemma nu_deformation_fatou_equality_almost (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (f : nat -> X -> extended_real_line R) (g : X -> extended_real_line R)
    (a : nat -> \bar R) (b : R) :
  (forall i x, (0 <= f i x)%E) -> (forall x, (0 <= g x)%E) ->
  (forall i, is_measure_integral mu (partial_function_total (f i)) (a i)) ->
  is_measure_integral mu (partial_function_total g) b%:E ->
  extended_order_limit a b%:E ->
  measure_almost_everywhere mu
    [set x | (g x <= total_extended_lower_limit f x)%E] ->
  measure_almost_everywhere mu [set x | g x = total_extended_lower_limit f x].
Proof.
move=> hf0 hg0 hf hg hLimit hLower.
pose F i := partial_function_total (f i).
pose l := total_extended_lower_limit f.
pose L := partial_function_total l.
have hF0 i : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (F i)).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm))
    => x _; exists (f i x); split=> //; exact: hf0.
have [hL hFatou] := @measure_fatou R X mu hm F L
  (total_extended_lower_limit_specification f) (fun i => (hf i).1) hF0.
have eA : (fun i => measure_lower_integral mu (F i)) = a.
  apply: funext=> i; exact: (measure_lower_integral_unique
    (measure_lower_integral_specification mu (F i)) (hf i).2.2).
have eLim := extended_lower_limit_unique (extended_lower_limit_laws a)
  (extended_convergent_lower_limit hLimit).
rewrite eA eLim in hFatou.
have hOrder : measure_almost_everywhere mu
    (partial_extended_le_locus (partial_function_total g) L).
  apply: (measure_almost_everywhere_mono hm _ hLower) => x hx.
  by exists (g x), (l x); split=> //; split.
have hGe := measure_integral_monotone hm hg hL hOrder.
have eL : measure_lower_integral mu L = b%:E.
  by apply/eqP; rewrite eq_le hFatou hGe.
rewrite eL in hL.
have hGfin : (measure_upper_integral mu (partial_function_total g) < +oo)%E.
  rewrite (measure_upper_integral_unique
    (measure_upper_integral_specification _ _) hg.2.1).
  exact: ltry.
have hLfin : (measure_upper_integral mu L < +oo)%E.
  rewrite (measure_upper_integral_unique
    (measure_upper_integral_specification _ _) hL.2.1).
  exact: ltry.
have hConull := measure_almost_everywhere_and hm hLower
  (measure_almost_everywhere_and hm
    (finite_upper_integral_below_infinity_almost hm hGfin)
    (finite_upper_integral_below_infinity_almost hm hLfin)).
have hFiniteOrder : measure_almost_everywhere mu [set x | exists r s : R,
    partial_function_graph (partial_function_total g) x r%:E /\
    partial_function_graph L x s%:E /\ (r <= s)%R].
  apply: (measure_almost_everywhere_mono hm _ hConull) => x.
  move=> [hLe [[y [hy hyF]] [z [hz hzF]]]].
  have hL0 := @total_extended_lower_limit_nonnegative R X f hf0 x.
  have hgF : (g x < +oo)%E by rewrite (hy : g x = y).
  have hlF : (l x < +oo)%E by rewrite (hz : l x = z).
  have hgNum : g x \is a fin_num by rewrite (ge0_fin_numE (hg0 x)).
  have hlNum : l x \is a fin_num by rewrite (ge0_fin_numE hL0).
  have eg : g x = (fine (g x))%:E := esym (fineK hgNum).
  have el : l x = (fine (l x))%:E := esym (fineK hlNum).
  exists (fine (g x)), (fine (l x)); split; first exact: eg.
  split; first exact: el.
  by rewrite -lee_fin -eg -el.
have hEqual := measure_integral_order_equality hm hg hL hFiniteOrder.
apply: (measure_almost_everywhere_mono hm _ hEqual) => x [z [hgx hlx]].
exact: (eq_trans hgx (esym hlx)).
Qed.
