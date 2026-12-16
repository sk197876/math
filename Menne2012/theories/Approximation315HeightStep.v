(** Menne (2010), proof of Lemma 3.15(6), p. 398, and
    Menne (2012), proof of Lemma 5.7(8), p. 35. The step
    function is twice the radius on each selected ball and
    zero elsewhere. Its powered integral is bounded using the
    total volume of the disjoint balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureCountableClosure MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison MeasureSubsetConstantIntegral MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureNonnegativeLowerIntegral PartialExtendedOrderLoci PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialFunctionPreimages ExtendedRealOrderTopology SummableRealFunctionUP
  TotalScalarLpUP MeasurableFunctionUP
  RealPower RealPowerNaturalHausdorff ExtendedPositivePower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightStep.
Variables (R : realType) (Y I0 : choiceType).
Variable nu : set Y -> \bar R.
Hypothesis measure_nu : is_measure nu.
Variables (I : set I0) (B : I0 -> set Y) (t : I0 -> R).
Local Notation U := (\bigcup_(i in I) B i).
Hypotheses (count_I : countable I)
  (measurable : forall i, I i -> measure_measurable nu (B i))
  (disjoint : forall i j, I i -> I j -> i != j -> forall y, B i y -> B j y -> False)
  (nonnegative : forall i, I i -> 0 <= t i).

Theorem menne_3_15_height_step :
  exists u : Y -> R,
    (forall y, 0 <= u y) /\
    (forall i y, I i -> B i y -> u y = 2*t i) /\
    (forall y, ~ U y -> u y = 0) /\
    (forall A : set R, measure_measurable nu (u @^-1` A)).
Proof.
have choose_index y : U y -> exists i, I i /\ B i y.
  by move=> [i hi hy]; exists i.
pose u y := if pselect (U y) is left h then 2*t (projT1 (cid (choose_index y h))) else 0.
have on_ball i y : I i -> B i y -> u y = 2*t i.
  move=> hi By; rewrite /u; case: pselect=> [within|outside].
  - case: (cid (choose_index y within))=> j [hj yj] /=.
    case: (eqVneq j i)=> [-> //|neq]; exfalso; exact: (@disjoint j i hj hi neq y yj By).
  - by exfalso; apply: outside; exists i.
have outside_zero y : ~ U y -> u y = 0.
  by move=> outside; rewrite /u; case: pselect=> // within; exfalso; apply: outside.
exists u; split.
  move=> y; case: (pselect (U y))=> [[i hi By]|outside].
  - by rewrite (@on_ball i y hi By) mulr_ge0 ?ler0n ?nonnegative.
  - by rewrite outside_zero.
split; first exact: on_ball.
split; first exact: outside_zero.
move=> A.
pose indices := [set i | I i /\ A (2*t i)].
pose outside := [set y | ~ U y /\ A 0].
have sub_I : indices `<=` I by move=> i [].
have preimageE : u @^-1` A = (\bigcup_(i in indices) B i) `|` outside.
  apply/seteqP; split=> [y hy|y [[i hi By]|[not_U A0]]].
  - case: (pselect (U y))=> [[i Ii By]|not_U].
    + left; exists i=> //; split=> //.
      by change (A (u y)) in hy; rewrite (@on_ball i y Ii By) in hy.
    + right; split=> //.
      by change (A (u y)) in hy; rewrite (@outside_zero y not_U) in hy.
  - by change (A (u y)); rewrite (@on_ball i y hi.1 By); exact: hi.2.
  - by change (A (u y)); rewrite (@outside_zero y not_U).
have outside_meas : measure_measurable nu outside.
  have U_meas := @measure_measurable_countable_union R Y I0 nu measure_nu I B count_I measurable.
  case: (pselect (A 0))=> A0.
  - have -> : outside = ~` U by apply/seteqP; split=> y //; move=> [].
    exact: measure_measurable_complement U_meas.
  - have -> : outside = set0 by apply/seteqP; split=> y //; move=> [_ no]; exact: A0 no.
    exact: measure_measurable_empty measure_nu.
rewrite preimageE; apply: (measure_measurable_union measure_nu _ outside_meas).
apply: (@measure_measurable_countable_union R Y I0 nu measure_nu).
- exact: sub_countable (subset_card_le sub_I) count_I.
- by move=> i hi; exact: measurable hi.1.
Qed.

Theorem menne_3_15_height_step_lp n (omega b p : R) (u : Y -> R) a :
  (0 < n)%N -> 0 < omega -> 0 <= b -> 1 <= p ->
  nu U = b%:E ->
  (forall i, I i -> nu (B i) = (omega*(t i)^+n)%:E) ->
  (forall i y, I i -> B i y -> u y = 2*t i) ->
  (forall y, ~ U y -> u y = 0) ->
  is_measure_integral nu (real_total_integrand (fun y => real_power (u y) p)) a ->
  (extended_positive_power a p^-1 <=
     (2*real_power (b/omega) (n%:R)^-1*real_power b p^-1)%:E)%E.
Proof.
move=> n0 omega0 b0 p1 mass_U volumes on_ball outside_zero integral.
have p0 := lt_le_trans ltr01 p1.
have inv_p : 0 < p^-1 by rewrite invr_gt0.
have nR0 : 0 < (n%:R : R) by rewrite ltr0n.
pose diameter := 2*real_power (b/omega) (n%:R)^-1.
have diam0 : 0 <= diameter := mulr_ge0 (ler0n R 2) (real_power_nonnegative _ _).
have cap i (hi : I i) : t i <= real_power (b/omega) (n%:R)^-1.
  have compare := @measure_mono R Y nu measure_nu (B i) U ltac:(by move=> y By; exists i).
  rewrite (volumes i hi) mass_U lee_fin mulrC -ler_pdivlMr // in compare.
  have radius0 := @nonnegative i hi.
  move: compare; rewrite -(@real_power_natural_exponent R (t i) n radius0).
  by rewrite (real_power_le_root radius0 (divr_ge0 b0 (ltW omega0)) nR0).
have meas_U := @measure_measurable_countable_union R Y I0 nu measure_nu I B count_I measurable.
pose C := real_power diameter p.
pose g := partial_function_zero_extension (0 : extended_real_line R) U
  (partial_function_total (fun _ : Y => (C%:E : extended_real_line R))).
have g_integral : is_measure_integral nu g (C%:E*b%:E)%E.
  rewrite -mass_U; apply: measure_nonnegative_constant_subset_integral=> //.
  by rewrite lee_fin; exact: real_power_nonnegative.
have comparison : (a <= C%:E*b%:E)%E.
  apply: (measure_integral_monotone measure_nu integral g_integral).
  apply: (measure_almost_everywhere_mono measure_nu _ (measure_almost_everywhere_true measure_nu)).
  move=> y _.
  case: (pselect (U y))=> [inside|outside].
  - exists (real_power (u y) p)%:E,C%:E; split; first by apply/real_total_integrand_graph.
    split.
    + apply/(partial_function_zero_extension_on _ _ _ inside).
      by change ((fun _ : Y => (C%:E : extended_real_line R)) y = C%:E).
    + have [i hi By] := inside; rewrite lee_fin (on_ball i y hi By).
      apply: real_power_monotone; first exact: mulr_ge0 (ler0n R 2) (nonnegative hi).
      * rewrite /diameter; exact: (ler_wpM2l (ler0n R 2) (@cap i hi)).
      * exact: p0.
  - exists (real_power (u y) p)%:E,0%E; split; first by apply/real_total_integrand_graph.
    split; first by apply/(partial_function_zero_extension_off _ _ _ outside).
    by rewrite (outside_zero y outside) real_power_zero_base ?gt_eqF // lee_fin.
have limit0 : (0 <= a)%E.
  have lb := @measure_lower_integral_unique R Y nu _ _ a
    (measure_lower_integral_specification nu _) integral.2.2.
  rewrite -lb; apply: (@measure_lower_integral_nonnegative R Y nu measure_nu).
  apply: (measure_almost_everywhere_mono measure_nu _ (measure_almost_everywhere_true measure_nu)).
  move=> y _; exists (real_power (u y) p)%:E.
  by split; [apply/real_total_integrand_graph | rewrite lee_fin real_power_nonnegative].
have bound := @extended_positive_power_monotone R a (C%:E*b%:E)%E p^-1 limit0 comparison inv_p.
rewrite -EFinM in bound.
change (is_true (extended_positive_power a p^-1 <= (real_power (C*b) p^-1)%:E)%E) in bound.
rewrite /C
  (real_power_product _ (real_power_nonnegative diameter p) b0)
  (real_power_root_cancel diam0 p0) /diameter in bound.
exact: bound.
Qed.

End HeightStep.
