(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163,
    (7.41). The time interval and spatial ball carry the finite
    Borel product measure required by the two orders of integration. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric EuclideanLebesgueDimensions
  EuclideanLebesgueHaar EuclideanLebesgueBoxes RealMetricBackground LebesgueScalarMeasure
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  BorelRegularMeasureUP BorelRegularRestriction TopologicalBorel StieltjesBorelRegularity
  EuclideanCartesianAlmost ProductMeasure ProductRectangleValue ProductBorelRegularity
  CountablyMeasurableBasic CountablyMeasurableFunctions CountablyMeasurableUP
  ExtendedRealOrderTopology PartialFunctionUP MeasureIntegralUP.
From Federer Require Import AdmissibleDeformationRectifiableRestriction.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanProductData.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation M := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation I := [set t : R | t \in `[0,1]].
Local Notation time := (measure_restrict L1 I).
Local Notation ht := (measure_restrict_is_measure hL1 I).
Variable U : set T.
Hypothesis hU : borel_set U.
Local Notation space := (measure_restrict Leb U).
Local Notation hs := (measure_restrict_is_measure hLeb U).
Local Notation pair := (product_measure ht hs).
Local Notation hm := (product_measure_is_measure ht hs).
Local Notation TM := [the topologicalType of (M*T)%type].

Lemma gt_7_16_mean_time_borel : @borel_set M I.
Proof.
apply: (@closed_borel_set [the topologicalType of M] I).
exact: interval_closed.
Qed.

Lemma gt_7_16_mean_time_finite : (time setT < +oo)%E.
Proof.
rewrite /measure_restrict setIT.
have hSub : I `<=` [set t : R | t \in `]-1,2[].
  move=> t; rewrite /mkset !in_itv => /andP [ht0 ht1].
  apply/andP; split.
  - exact: lt_le_trans (@ltrN10 R) ht0.
  exact: le_lt_trans ht1 (@ltr1n R 2).
apply: le_lt_trans (@measure_mono R R L1 hL1 _ _ hSub) _.
have hEnds : (-1:R) <= 2 by apply: le_trans (@lerN10 R) _; rewrite ler0n.
by rewrite (lebesgue_scalar_open_interval hEnds) ltry.
Qed.

Lemma gt_7_16_mean_time_positive_almost :
  measure_almost_everywhere time [set t : R | 0 < t <= 1].
Proof.
have h0 : measure_almost_everywhere L1 [set t : R | t != 0].
  rewrite /measure_almost_everywhere.
  have e : (~` [set t : R | t != 0]) = [set (0:R)].
    apply/seteqP; split=> t /=.
    - case: (boolP (t == 0))=> [/eqP e _|he h]; first exact: e.
      by case: h.
    by move=> ->; rewrite eqxx.
  by rewrite e lebesgue_scalar_singleton.
have hz := @measure_restrict_almost_everywhere R R L1 hL1 I _ h0.
have hi := @measure_restrict_almost_everywhere_set R R L1 hL1 I.
have hBoth := @measure_almost_everywhere_and R R time ht _ _ hi hz.
apply: (@measure_almost_everywhere_mono R R time ht _ _ _ hBoth)=> t [hI hZ].
have hBounds : 0 <= t <= 1 by move: hI; rewrite /mkset in_itv.
have /andP [h0t h1t] := hBounds.
change (is_true (t != 0)) in hZ.
apply/andP; split; last exact: h1t.
by rewrite lt_neqAle eq_sym hZ h0t.
Qed.

Lemma gt_7_16_mean_product_regular : @is_borel_regular_measure R TM pair.
Proof.
have hAT := @borel_regular_restrict_borel R M L1 hL1
  (@lebesgue_scalar_borel_regular R) I gt_7_16_mean_time_borel.
have hBT := @borel_regular_restrict_borel R T Leb hLeb
  (@euclidean_lebesgue_borel_regular R n) U hU.
have [V hV] := @real_line_countable_open_base_exists R.
have [W hW] := @euclidean_countable_open_base R n.
exact: (@product_measure_borel_regular R M T time space ht hs V W hV hW hAT hBT).
Qed.

Lemma gt_7_16_mean_product_mass v :
  space setT = v%:E -> exists m : R, pair setT = m%:E.
Proof.
move=> hV.
have hTime0 := @measure_nonnegative R R time ht setT.
have hFin : time setT \is a fin_num.
  by rewrite (ge0_fin_numE hTime0) gt_7_16_mean_time_finite.
have hTime := fineK hFin.
have hA : pair setT = (time setT*space setT)%E.
  rewrite -setXTT.
  exact: (@product_measure_rectangle_value R R T time space ht hs setT setT
    (measure_measurable_whole ht) (measure_measurable_whole hs)).
exists (fine (time setT)*v).
by rewrite hA hV -hTime EFinM.
Qed.

Lemma gt_7_16_mean_product_countable v :
  space setT = v%:E -> measure_countably_measurable pair setT.
Proof.
move=> hV.
have [m hmE] := @gt_7_16_mean_product_mass v hV.
apply: finite_measurable_set_countably_measurable; first exact: measure_measurable_whole hm.
by rewrite hmE ltry.
Qed.
End MeanProductData.
