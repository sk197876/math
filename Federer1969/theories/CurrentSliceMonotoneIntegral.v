(** Supporting measure and monotone-profile lemmas for Federer (1969),
    4.2.1, pp. 395--396.  The strict open band is compared with the
    distribution-function increment, and 2.5.18 and 2.9.19 supply the
    interval estimate through the actual partial derivative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology normedtype lra ring.
From Federer Require Import RealMetricBackground PositiveRadiusLimits
  PositiveRadiusUnboundedValues ExtendedRealOrderLimit ExtendedRealOrderTopology
  MeasureUP MeasureBasic MeasurePushforward
  MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  PartialFunctionUP
  PartialFunctionBasic PartialFunctionPreimages PartialZeroExtension
  PartialExtendedOrderLoci
  SummableRealFunctionUP FunctionLatticeUP MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureUpperIntegralMonotone MeasureUpperIntegralScale
  MeasureNonnegativeIntegral MeasureNonnegativeSubsetBound
  MeasureIntegralComparison MeasureSubsetIntegral MeasureSubsetIntegralScale
  MeasureSubsetConstantIntegral RealTotalCharacteristicBounds
  StieltjesDistributionFunction StieltjesDistributionImage
  StieltjesImageMeasures StieltjesInducedPairLaws MeasureDerivationContext
  StieltjesDerivationClass
  RealCurveDerivativeUP RealCurveDerivativeIntegrands
  CurveArcLength StieltjesMonotone MonotoneStieltjesDifferentiation
  RealBVDerivativeIntegral
  AbsoluteContinuousPart AbsoluteContinuousPartBasic
  BorelRegularMeasureUP TopologicalBorel LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section CurrentSliceMonotoneSets.
Variable R : realType.
Variable X : choiceType.
Variable u : X -> R.

(** Source for [current_slice_monotone_strict_superlevel]: the strict
    superlevel class in the monotone integration step of Federer 4.2.1,
    p. 395. *)
Definition current_slice_monotone_strict_superlevel (r : R) : set X :=
  [set x | (r < u x)%R].

(** Source for [current_slice_monotone_open_band]: the literal strict open
    band in the mass estimate and the interval estimate of Federer 4.2.1,
    pp. 395--396. *)
Definition current_slice_monotone_open_band (r h : R) : set X :=
  [set x | (r < u x < r+h)%R].

(** Source for [current_slice_monotone_between]: the target open band in
    the interval estimate of Federer 4.2.1, pp. 395--396. *)
Definition current_slice_monotone_between (a b : R) : set X :=
  [set x | (a < u x < b)%R].

(** Source for [current_slice_monotone_extended_band]: extended endpoints
    in the final integral bound of Federer 4.2.1, p. 395. *)
Definition current_slice_monotone_extended_band (a b : \bar R) : set X :=
  [set x | a < (u x)%:E < b].

(** Source for [current_slice_monotone_extended_interval]: the real domain
    between extended endpoints, retaining both strict inequalities. *)
Definition current_slice_monotone_extended_interval (a b : \bar R) : set R :=
  [set r | a < r%:E < b].

(** Source for [current_slice_monotone_right_closed_band]: the half-closed
    increment of the strict-superlevel profile.  This is used only for
    comparison; the interval estimate retains the strict open endpoints. *)
Definition current_slice_monotone_right_closed_band (r h : R) : set X :=
  [set x | (r < u x <= r+h)%R].

End CurrentSliceMonotoneSets.

Section CurrentSliceMonotoneMeasure.
Variable R : realType.
Variable X : choiceType.
Variables (mu : set X -> \bar R) (u : X -> R).
Hypothesis hm : is_measure mu.
Hypothesis hfin : mu setT < +oo.
Hypothesis hu : is_measure_measurable_function mu
  (partial_function_total (u : X -> real_line_metric R)).

Local Notation A := (current_slice_monotone_open_band u).
Local Notation B := (current_slice_monotone_right_closed_band u).
Local Notation S := (current_slice_monotone_strict_superlevel u).

(** Source for [current_slice_monotone_strict_superlevel_measurable]: the
    strict superlevel class is measurable for a real-valued measurable
    parameter. *)
Lemma current_slice_monotone_strict_superlevel_measurable r :
  measure_measurable mu (S r).
Proof.
have hOpen : open [set z : real_line_metric R | (r < z)%R] := @open_gt R r.
have hPre := measurable_function_open_preimage hu hOpen.
by rewrite partial_function_total_preimage in hPre.
Qed.

(** Source for [current_slice_monotone_band_measurable]: the band, right
    closed band are measurable for the represented finite measure. *)
Lemma current_slice_monotone_band_measurable r h :
  measure_measurable mu (A r h) /\
  measure_measurable mu (B r h).
Proof.
have hUpper := @sublevel_measurable R X mu u hu (r+h).
have hLow := current_slice_monotone_strict_superlevel_measurable r.
have hSuper := current_slice_monotone_strict_superlevel_measurable (r+h).
have hSetA : A r h = S r `&` [set x | (u x < r+h)%R].
  apply/seteqP; split=> x /=.
  - by move=> /andP [hx hxh]; split.
  - by move=> [hx hxh]; apply/andP.
have hSetB : B r h = S r `&` (~` S (r+h)).
  apply/seteqP; split=> x /=.
  - move=> /andP [hx hxh]; split=> // hn.
    by have := le_lt_trans hxh hn; rewrite ltxx.
  - move=> [hx hn]; apply/andP; split; first exact: hx.
    case: (pselect ((u x <= r + h)%R))=> hle; first by [].
    exfalso; apply: hn; change (r + h < u x)%R; lra.
split; [rewrite hSetA; exact: measure_measurable_intersection hLow hUpper|].
rewrite hSetB; exact: measure_measurable_intersection hLow
  (measure_measurable_complement hSuper).
Qed.

(** Source for [current_slice_monotone_set_finite]: every one of these
    classes has finite nonnegative measure. *)
Lemma current_slice_monotone_set_finite (E : set X) :
  mu E \is a fin_num.
Proof.
rewrite ge0_fin_numE ?measure_nonnegative //.
exact: le_lt_trans (measure_mono hm (subsetT E)) hfin.
Qed.

(** Source for [current_slice_monotone_strict_superlevel_partition]: finite
    total variation gives the exact partition of a strict superlevel into
    the open band and the closed upper superlevel. *)
Theorem current_slice_monotone_strict_superlevel_partition r h : (0 < h)%R ->
  fine (mu (S r)) = (fine (mu (A r h)) +
    fine (mu [set x | (r+h <= u x)%R]))%R.
Proof.
move=> hh.
pose C := [set x | (r+h <= u x)%R].
have hUpper : C = ~` [set x | (u x < r+h)%R].
  apply/seteqP; split=> x /=.
  - move=> hx hn; by have := lt_le_trans hn hx; rewrite ltxx.
  - move=> hn.
    case: (pselect ((r + h <= u x)%R))=> // hlt.
    exfalso; apply: hn; change (u x < r + h)%R; lra.
have hUpperM : measure_measurable mu C.
  rewrite hUpper; exact: measure_measurable_complement
    (@sublevel_measurable R X mu u hu (r+h)).
have hCover : C `<=` S r.
  move=> x hx; move: hx.
  change ((r + h <= u x)%R -> (r < u x)%R); lra.
have hSplit := hUpperM (S r); rewrite (setIidr hCover) in hSplit.
have hDifference : S r `\` C = A r h.
  apply/seteqP; split=> x /=.
  - move=> [hx hn]; apply/andP; split=> //.
    case: (pselect ((u x < r + h)%R))=> // hnle.
    exfalso; apply: hn; change (r + h <= u x)%R; lra.
  - move=> /andP [hx hxh]; split; [exact: hx|].
    move=> hc; by have := lt_le_trans hxh hc; rewrite ltxx.
rewrite hDifference in hSplit.
have := congr1 fine hSplit; rewrite fineD ?current_slice_monotone_set_finite //.
by move=> ->; rewrite addrC.
Qed.

(** Source for [current_slice_monotone_right_closed_band_partition]: the
    increment of the strict-superlevel profile is the right-closed band. *)
Theorem current_slice_monotone_right_closed_band_partition r h : (0 < h)%R ->
  fine (mu (S r)) = (fine (mu (B r h)) + fine (mu (S (r+h))))%R.
Proof.
move=> hh.
have hSplit := current_slice_monotone_strict_superlevel_measurable (r+h) (S r).
have hSub : S (r+h) `<=` S r.
  move=> x hx; move: hx.
  change ((r + h < u x)%R -> (r < u x)%R); lra.
rewrite (setIidr hSub) in hSplit.
have hDiff : S r `\` S (r+h) = B r h.
  apply/seteqP; split=> x /=.
  - move=> [hx hn]; apply/andP; split=> //.
    case: (pselect ((u x <= r + h)%R))=> // hgt.
    exfalso; apply: hn; change (r + h < u x)%R; lra.
  - move=> /andP [hx hxh]; split; [exact: hx|].
    move=> hs; by have := le_lt_trans hxh hs; rewrite ltxx.
rewrite hDiff in hSplit.
have := congr1 fine hSplit; rewrite fineD ?current_slice_monotone_set_finite //.
by move=> ->; rewrite addrC.
Qed.

(** Source for [current_slice_monotone_band_quotient_le_distribution]: the
    strict band quotient is bounded by the ordinary right difference
    quotient of Federer's distribution function. *)
Theorem current_slice_monotone_band_quotient_le_distribution r h :
  (0 < h)%R ->
  mu (A r h) / h%:E <=
    ((distribution_function mu u (r+h) - distribution_function mu u r)/h)%:E.
Proof.
move=> hh.
have hCell : A r h `<=` cell_set u r (r+h).
  move=> x /andP [hx hxh]; split=> //; exact: ltW hx.
have hCellFine : fine (mu (cell_set u r (r+h))) =
    (distribution_function mu u (r+h) - distribution_function mu u r)%R.
  have hrh : (r <= r + h)%R by rewrite lerDl; exact: ltW hh.
  exact: (@cell_set_measure R X mu u hm hfin hu r (r + h) hrh).
have hBFine : mu (A r h) = (fine (mu (A r h)))%:E.
  by rewrite fineK ?current_slice_monotone_set_finite.
have hCompare : (fine (mu (A r h)) <=
    fine (mu (cell_set u r (r+h))))%R.
  apply: fine_le; try exact: current_slice_monotone_set_finite.
  exact: (@measure_mono R X mu hm (A r h) (cell_set u r (r + h)) hCell).
have hScale : (0 <= h^-1)%R by rewrite invr_ge0; exact: ltW hh.
have hMul := ler_wpM2r hScale hCompare.
rewrite hBFine inver (gt_eqF hh) -EFinM -hCellFine.
by rewrite lee_fin; exact: hMul.
Qed.

(** Source for [current_slice_monotone_radial_liminf_le_derivative]: at an
    actual differentiability point of the distribution function, the strict
    band radial lower limit is bounded by its derivative. *)
Theorem current_slice_monotone_radial_liminf_le_derivative r v :
  has_real_curve_derivative (distribution_function mu u) r v ->
  positive_radius_lower_limit (fun h => mu (A r h) / h%:E) <= v%:E.
Proof.
move=> hder; apply: positive_radius_lower_bound_from_small_values.
move=> e d he hd; have [delta [hdelta hD]] := hder e he.
pose h : R := (Num.min d delta / 2)%R.
have hmin : (0 < Num.min d delta)%R by rewrite lt_min hd hdelta.
have hh : (0 < h)%R by rewrite /h; lra.
have hsmall : (h < Num.min d delta)%R by rewrite /h; lra.
have hhd : (h < d)%R by apply: lt_le_trans hsmall _; rewrite ge_min lexx.
have hhdelta : (h < delta)%R.
  apply: lt_le_trans hsmall _; by rewrite ge_min lexx orbT.
exists h; split; first by apply/andP.
have hnorm : (`|h| = h)%R by rewrite ger0_norm; lra.
have hError : (`|(distribution_function mu u (r+h) -
    distribution_function mu u r)/h-v| < e)%R.
  apply: hD; rewrite hnorm; apply/andP; split=> //.
have hUpper : ((distribution_function mu u (r+h) -
    distribution_function mu u r)/h < v+e)%R.
  by move: hError; rewrite ltr_distl=>/andP [_ hErrorUpper].
have hLe := current_slice_monotone_band_quotient_le_distribution r hh.
apply: le_trans hLe _; rewrite lee_fin; exact: ltW hUpper.
Qed.

End CurrentSliceMonotoneMeasure.

Section CurrentSliceMonotoneIntegration.
Variable R : realType.
Variable X : choiceType.
Variables (mu : set X -> \bar R) (u : X -> R).
Hypothesis hm : is_measure mu.
Hypothesis hfin : mu setT < +oo.
Hypothesis hu : is_measure_measurable_function mu
  (partial_function_total (u : X -> real_line_metric R)).
Variables (f : R -> R) (c : R).

Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation q := (distribution_function mu u).
Local Notation Dq := (real_curve_absolute_derivative_integrand q).
Local Notation radial := (fun r h =>
  mu (current_slice_monotone_open_band u r h) / h%:E).

(** Source for [current_slice_monotone_zero_extension_order]: comparisons
    of total zero extensions retain an almost-everywhere inequality without
    any measurability premise on the two integrands. *)
Lemma current_slice_monotone_zero_extension_order
    (A : set R) (F G : partial_function R (extended_real_line R)) :
  measure_almost_everywhere L1 (partial_extended_le_locus F G) ->
  measure_almost_everywhere L1 (partial_extended_le_locus
    (partial_function_zero_extension (0 : extended_real_line R) A F)
    (partial_function_zero_extension (0 : extended_real_line R) A G)).
Proof.
move=> hFG; apply: (@measure_almost_everywhere_mono R (real_line_metric R)
  L1 (lebesgue_scalar_is_measure R) _ _ _ hFG).
move=> x [a [b [ha [hb hab]]]]; case: (pselect (A x))=> hx.
- exists a,b; split.
  + apply/partial_function_zero_extension_graph; left; by split.
  split; [|exact: hab].
  apply/partial_function_zero_extension_graph; left; by split.
- exists 0,0; split.
  + apply/partial_function_zero_extension_graph; right; by split.
  split; [|exact: lexx].
  apply/partial_function_zero_extension_graph; right; by split.
Qed.

(** Source for [current_slice_monotone_distribution_derivative]: the
    distribution function of Federer 2.5.18(3) supplies the particular
    monotone profile used in the interval estimate of 4.2.1. *)
Lemma current_slice_monotone_distribution_derivative_properties :
  (forall s t : R, (s <= t)%R -> (q s <= q t)%R) /\
  curve_locally_finite_variation (q : R -> real_line_metric R) /\
  measure_almost_everywhere L1 [set r | exists v : R,
    (0 <= v)%R /\ has_real_curve_derivative q r v].
Proof.
have hMono := @distribution_function_nondecreasing R X mu u hm hfin.
have hBV := @monotone_locally_finite_variation R q hMono.
by split; [|split]; [exact: hMono|exact: hBV|
  exact: monotone_real_derivative_exists_ae hMono].
Qed.

(** Source for [current_slice_monotone_ae_dominates_derivative]: almost
    every nonnegative radial-lower-limit bound also dominates the actual
    absolute derivative.  No function value is assigned outside the genuine
    differentiability domain. *)
Theorem current_slice_monotone_ae_dominates_derivative : (0 <= c)%R ->
  measure_almost_everywhere L1 [set r |
    (f r)%:E <= c%:E * positive_radius_lower_limit (radial r)] ->
  measure_almost_everywhere L1 (partial_extended_le_locus
    (real_total_integrand f) (partial_extended_function_scale c Dq)).
Proof.
move=> hc hBound; have hL := lebesgue_scalar_is_measure R.
have hcE : 0 <= c%:E by rewrite lee_fin.
have [hMono [hBV hD]] := current_slice_monotone_distribution_derivative_properties.
have hBoth := measure_almost_everywhere_and hL hBound hD.
apply: (@measure_almost_everywhere_mono R (real_line_metric R) L1 hL _ _ _ hBoth).
move=> r [hBoundR [v [hv hder]]].
have hLim := @current_slice_monotone_radial_liminf_le_derivative
  R X mu u hm hfin hu r v hder.
have hScaled := lee_wpmul2l hcE hLim.
have hPoint : (f r)%:E <= (c * `|v|)%:E.
  rewrite EFinM (ger0_norm hv); exact: le_trans hBoundR hScaled.
exists (f r)%:E,(c * `|v|)%:E; split; first by apply/real_total_integrand_graph.
split; [|exact: hPoint].
exists (`|v|)%:E; split; last by rewrite EFinM.
by apply/real_curve_absolute_derivative_integrand_graph; exists v.
Qed.

Section BorelDomain.
Variable A : set (real_line_metric R).
Hypothesis hABorel : borel_set A.

Local Notation hA := (@borel_regular_borel_measurable R [the topologicalType of real_line_metric R]
  L1 (lebesgue_scalar_is_measure R) (lebesgue_scalar_borel_regular R) A hABorel).

(** Source for [current_slice_monotone_positive_borel_integral]: on a Borel
    domain, a positive coefficient times the open-band profile bounds the
    actual integral of every measurable nonnegative function satisfying the
    radial hypothesis. *)
Theorem current_slice_monotone_positive_borel_integral : (0 < c)%R ->
  is_measure_measurable_function L1 (real_total_integrand f) ->
  function_nonnegative f ->
  measure_almost_everywhere L1 [set r |
    (f r)%:E <= c%:E * positive_radius_lower_limit (radial r)] ->
  exists I : R, (0 <= I)%R /\
    is_measure_subset_integral L1 A (real_total_integrand f) I%:E /\
    I%:E <= c%:E * measure_pushforward u mu A.
Proof.
move=> hc hf hf0 hBound.
have hL := lebesgue_scalar_is_measure R.
have hcE : 0 <= c%:E by rewrite lee_fin; exact: ltW hc.
have hf0AE := real_total_nonnegative_almost hL hf0.
have [hfGlobal _] := nonnegative_measurable_function_integral hL hf hf0AE.
have hF := nonnegative_zero_extension_integral_bound hL hA hfGlobal hf0AE.
pose I0 := measure_lower_integral L1
  (partial_function_zero_extension (0 : extended_real_line R) A (real_total_integrand f)).
have hFInt : is_measure_subset_integral L1 A (real_total_integrand f) I0 := hF.1.
have hF0 : 0 <= I0 := hF.2.1.
have [hMono [hBV hD]] := current_slice_monotone_distribution_derivative_properties.
have [psip [psim hPair]] := @induced_measure_pair_exists R q hBV.
have hDInt := @real_bv_absolute_derivative_subset_integral_formula R q psip psim A hBV hPair hA.
have hScaledInt := @measure_subset_integral_positive_scale R (real_line_metric R)
  L1 A Dq c _ hL hc hDInt.
pose GP := @measure_continuous_part R [the topologicalType of real_line_metric R]
  psip L1.
pose GM := @measure_continuous_part R [the topologicalType of real_line_metric R]
  psim L1.
pose J := GP A + GM A.
change (is_measure_subset_integral L1 A (partial_extended_function_scale c Dq) (c%:E * J)) in hScaledInt.
have hCompare := @current_slice_monotone_ae_dominates_derivative (ltW hc) hBound.
have hCompareA := current_slice_monotone_zero_extension_order A hCompare.
have hLe : I0 <= c%:E * J.
  exact: (@measure_integral_monotone R (real_line_metric R) L1 hL _ _ _ _ hFInt hScaledInt hCompareA).
have [hCP hCM] := @stieltjes_induced_pair_derivation_class R q psip psim hBV hPair.
have hJP : GP A <= psip A.
  exact: (@measure_continuous_part_le R [the topologicalType of real_line_metric R]
    psip L1 hL (derivation_measure_borel_regular hCP) A).
have hJM : GM A <= psim A.
  exact: (@measure_continuous_part_le R [the topologicalType of real_line_metric R]
    psim L1 hL (derivation_measure_borel_regular hCM) A).
have hJ0P : 0 <= GP A.
  exact: (continuous_part_nonnegative (derivation_measure_law hCP)
    (measure_continuous_part_specification _ _) A).
have hJ0M : 0 <= GM A.
  exact: (continuous_part_nonnegative (derivation_measure_law hCM)
    (measure_continuous_part_specification _ _) A).
have hNeg : psim = (fun _ => 0%E).
  exact: (@distribution_induced_negative_zero R X mu u hm hfin psip psim hPair).
have hPush : measure_pushforward u mu A = psip A.
  exact: ((@distribution_image_induced_borel R X mu u hm hfin hu psip psim hPair).2 A hABorel).
have hJBound : J <= measure_pushforward u mu A.
  have hSum := leeD hJP hJM.
  by rewrite hNeg /= adde0 -hPush in hSum.
have hPushFin : measure_pushforward u mu A < +oo.
  rewrite /measure_pushforward.
  exact: le_lt_trans (measure_mono hm (subsetT _)) hfin.
have hJNum : J \is a fin_num.
  rewrite (ge0_fin_numE (adde_ge0 hJ0P hJ0M)).
  exact: le_lt_trans hJBound hPushFin.
have hCJFin : c%:E * J < +oo.
  by rewrite -(fineK hJNum) -EFinM; exact: ltry.
have hI0Num : I0 \is a fin_num.
  rewrite (ge0_fin_numE hF0); exact: le_lt_trans hLe hCJFin.
pose I := fine I0.
have hI0E : I0 = I%:E by rewrite /I fineK.
exists I; split; first by move: hF0; rewrite hI0E lee_fin.
split; first by rewrite -hI0E.
rewrite -hI0E; apply: le_trans hLe _.
by apply: lee_wpmul2l; [exact: hcE | exact: hJBound].
Qed.

(** Source for [current_slice_monotone_positive_borel_upper_integral]: the
    same estimate for Federer's upper integral.  The nonnegative input does
    not need to be measurable. *)
Theorem current_slice_monotone_positive_borel_upper_integral : (0 < c)%R ->
  measure_almost_everywhere L1 [set r |
    (f r)%:E <= c%:E * positive_radius_lower_limit (radial r)] ->
  measure_subset_upper_integral L1 A (real_total_integrand f) <=
    c%:E * measure_pushforward u mu A.
Proof.
move=> hc hBound; have hL := lebesgue_scalar_is_measure R.
have hcE : 0 <= c%:E by rewrite lee_fin; exact: ltW hc.
have [hMono [hBV hD]] := current_slice_monotone_distribution_derivative_properties.
have [psip [psim hPair]] := @induced_measure_pair_exists R q hBV.
have hDInt := @real_bv_absolute_derivative_subset_integral_formula R q psip psim A hBV hPair hA.
have hScaledInt := @measure_subset_integral_positive_scale R (real_line_metric R)
  L1 A Dq c _ hL hc hDInt.
pose GP := @measure_continuous_part R [the topologicalType of real_line_metric R] psip L1.
pose GM := @measure_continuous_part R [the topologicalType of real_line_metric R] psim L1.
pose J := GP A + GM A.
change (is_measure_subset_integral L1 A (partial_extended_function_scale c Dq) (c%:E * J)) in hScaledInt.
have hUpper := measure_upper_integral_unique
  (measure_upper_integral_specification L1 _) hScaledInt.2.1.
have hCompare := @current_slice_monotone_ae_dominates_derivative (ltW hc) hBound.
have hCompareA := current_slice_monotone_zero_extension_order A hCompare.
have hLe := @measure_upper_integral_monotone R (real_line_metric R) L1 hL _ _ hCompareA.
rewrite hUpper in hLe.
have [hCP hCM] := @stieltjes_induced_pair_derivation_class R q psip psim hBV hPair.
have hJP : GP A <= psip A.
  exact: (@measure_continuous_part_le R [the topologicalType of real_line_metric R]
    psip L1 hL (derivation_measure_borel_regular hCP) A).
have hJM : GM A <= psim A.
  exact: (@measure_continuous_part_le R [the topologicalType of real_line_metric R]
    psim L1 hL (derivation_measure_borel_regular hCM) A).
have hNeg : psim = (fun _ => 0%E).
  exact: (@distribution_induced_negative_zero R X mu u hm hfin psip psim hPair).
have hPush : measure_pushforward u mu A = psip A.
  exact: ((@distribution_image_induced_borel R X mu u hm hfin hu psip psim hPair).2 A hABorel).
have hJBound : J <= measure_pushforward u mu A.
  have hSum := leeD hJP hJM.
  by rewrite hNeg /= adde0 -hPush in hSum.
apply: le_trans hLe _; by apply: lee_wpmul2l; [exact: hcE | exact: hJBound].
Qed.

(** Source for [current_slice_monotone_zero_borel_integral]: a null
    coefficient forces the input to have zero integral on the Borel domain,
    using only the radial hypothesis and not differentiability. *)
Lemma current_slice_monotone_zero_borel_integral :
  is_measure_measurable_function L1 (real_total_integrand f) ->
  function_nonnegative f ->
  measure_almost_everywhere L1 [set r |
    (f r)%:E <= 0 * positive_radius_lower_limit (radial r)] ->
  exists I : R, (I = 0)%R /\
    is_measure_subset_integral L1 A (real_total_integrand f) I%:E.
Proof.
move=> hf hf0 hBound; have hL := lebesgue_scalar_is_measure R.
have hf0AE := real_total_nonnegative_almost hL hf0.
have [hfGlobal _] := nonnegative_measurable_function_integral hL hf hf0AE.
have hF := nonnegative_zero_extension_integral_bound hL hA hfGlobal hf0AE.
pose I0 := measure_lower_integral L1
  (partial_function_zero_extension (0 : extended_real_line R) A (real_total_integrand f)).
have hFInt : is_measure_subset_integral L1 A (real_total_integrand f) I0 := hF.1.
have hPoint : measure_almost_everywhere L1 (partial_extended_le_locus
    (real_total_integrand f) (partial_function_total (fun _ : R => (0 : extended_real_line R)))).
  apply: (@measure_almost_everywhere_mono R (real_line_metric R) L1 hL _ _ _ hBound).
  move=> r hr.
  have hr0 : (f r)%:E <= 0.
    rewrite -(mul0e (positive_radius_lower_limit (radial r))).
    exact: hr.
  exists (f r)%:E,0; split; first by apply/real_total_integrand_graph.
  by split; [by [] | exact: hr0].
have hCompareA := current_slice_monotone_zero_extension_order A hPoint.
have hZeroInt := @measure_nonnegative_constant_subset_integral R (real_line_metric R)
  L1 A 0 hL hA (lexx 0).
rewrite mul0e in hZeroInt.
have hLe : I0 <= 0.
  exact: (@measure_integral_monotone R (real_line_metric R) L1 hL _ _ _ _ hFInt hZeroInt hCompareA).
have hIzero : I0 = 0.
  apply/eqP; rewrite eq_le hLe /=; exact: hF.2.1.
exists 0%R; split; first by [].
change (is_measure_subset_integral L1 A (real_total_integrand f)
  (0 : \bar R)).
by rewrite -hIzero.
Qed.

(** Source for [current_slice_monotone_zero_borel_upper_integral]: the
    upper-integral form with a null coefficient. *)
Lemma current_slice_monotone_zero_borel_upper_integral :
  measure_almost_everywhere L1 [set r |
    (f r)%:E <= 0 * positive_radius_lower_limit (radial r)] ->
  measure_subset_upper_integral L1 A (real_total_integrand f) <= 0.
Proof.
move=> hBound; have hL := lebesgue_scalar_is_measure R.
have hPoint : measure_almost_everywhere L1 (partial_extended_le_locus
    (real_total_integrand f) (partial_function_total (fun _ : R => (0 : extended_real_line R)))).
  apply: (@measure_almost_everywhere_mono R (real_line_metric R) L1 hL _ _ _ hBound).
  move=> r hr.
  have hr0 : (f r)%:E <= 0.
    rewrite -(mul0e (positive_radius_lower_limit (radial r))).
    exact: hr.
  exists (f r)%:E,0; split; first by apply/real_total_integrand_graph.
  by split; [by [] | exact: hr0].
have hCompareA := current_slice_monotone_zero_extension_order A hPoint.
have hZeroInt := @measure_nonnegative_constant_subset_integral R (real_line_metric R)
  L1 A 0 hL hA (lexx 0).
rewrite mul0e in hZeroInt.
have hUpper := measure_upper_integral_unique
  (measure_upper_integral_specification L1 _) hZeroInt.2.1.
have hLe := @measure_upper_integral_monotone R (real_line_metric R) L1 hL _ _ hCompareA.
by rewrite hUpper in hLe.
Qed.

(** Source for [current_slice_monotone_borel_integral]: the nonnegative
    coefficient interval estimate, allowing the zero least Lipschitz
    constant. *)
Theorem current_slice_monotone_borel_integral : (0 <= c)%R ->
  is_measure_measurable_function L1 (real_total_integrand f) ->
  function_nonnegative f ->
  measure_almost_everywhere L1 [set r |
    (f r)%:E <= c%:E * positive_radius_lower_limit (radial r)] ->
  exists I : R, (0 <= I)%R /\
    is_measure_subset_integral L1 A (real_total_integrand f) I%:E /\
    I%:E <= c%:E * measure_pushforward u mu A.
Proof.
move=> hc hf hf0 hBound; case: (eqVneq c 0%R)=> hc0.
- subst c.
  have [I [hI hInt]] := current_slice_monotone_zero_borel_integral hf hf0 hBound.
  exists I; split; first by rewrite hI.
  split=> //; by rewrite hI mul0e.
- have hcpos : (0 < c)%R by rewrite lt_neqAle eq_sym hc0 hc.
  exact: (current_slice_monotone_positive_borel_integral hcpos hf hf0 hBound).
Qed.

(** Source for [current_slice_monotone_borel_upper_integral]: the same
    estimate for an arbitrary nonnegative total function, without any
    measurability or integrability premise on that function. *)
Theorem current_slice_monotone_borel_upper_integral : (0 <= c)%R ->
  measure_almost_everywhere L1 [set r |
    (f r)%:E <= c%:E * positive_radius_lower_limit (radial r)] ->
  measure_subset_upper_integral L1 A (real_total_integrand f) <=
    c%:E * measure_pushforward u mu A.
Proof.
move=> hc hBound; case: (eqVneq c 0%R)=> hc0.
- subst c; rewrite mul0e.
  exact: (current_slice_monotone_zero_borel_upper_integral hBound).
- have hcpos : (0 < c)%R by rewrite lt_neqAle eq_sym hc0 hc.
  exact: (current_slice_monotone_positive_borel_upper_integral hcpos hBound).
Qed.

End BorelDomain.
End CurrentSliceMonotoneIntegration.

Section CurrentSliceMonotoneFiniteInterval.
Variable R : realType.
Variable X : choiceType.
Variables (mu : set X -> \bar R) (u : X -> R) (f : R -> R) (c a b : R).

Local Notation hSetBorel := (open_borel_set
  (@interval_open R (BRight a) (BLeft b) isT isT)).

(** Source for [current_slice_monotone_open_interval_integral]: the interval
    estimate following the mass liminf bound on p. 395 of Federer 4.2.1.
    Both the input integral and the mass on the right use strict open
    endpoints. *)
Corollary current_slice_monotone_open_interval_integral
    (hm : is_measure mu) (hfin : mu setT < +oo)
    (hu : is_measure_measurable_function mu
      (partial_function_total (u : X -> real_line_metric R))) :
  (0 <= c)%R ->
  is_measure_measurable_function (@lebesgue_scalar_measure R) (real_total_integrand f) ->
  function_nonnegative f ->
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    (f r)%:E <= c%:E * positive_radius_lower_limit (fun h =>
      mu (current_slice_monotone_open_band u r h) / h%:E)] ->
  exists I : R, (0 <= I)%R /\
    is_measure_subset_integral (@lebesgue_scalar_measure R) `]a,b[
      (real_total_integrand f) I%:E /\
    I%:E <= c%:E * mu (current_slice_monotone_between u a b).
Proof.
move=> hc hf hf0 hBound.
have h := @current_slice_monotone_borel_integral R X mu u hm hfin hu f c
  (`]a,b[ : set (real_line_metric R)) hSetBorel hc hf hf0 hBound.
by rewrite /measure_pushforward in h.
Qed.

(** Source for [current_slice_monotone_open_interval_upper_integral]: the
    upper-integral counterpart of Federer's assertion, valid for an
    arbitrary nonnegative slice-mass function. *)
Corollary current_slice_monotone_open_interval_upper_integral
    (hm : is_measure mu) (hfin : mu setT < +oo)
    (hu : is_measure_measurable_function mu
      (partial_function_total (u : X -> real_line_metric R))) :
  (0 <= c)%R ->
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    (f r)%:E <= c%:E * positive_radius_lower_limit (fun h =>
      mu (current_slice_monotone_open_band u r h) / h%:E)] ->
  measure_subset_upper_integral (@lebesgue_scalar_measure R) `]a,b[
    (real_total_integrand f) <= c%:E * mu (current_slice_monotone_between u a b).
Proof.
move=> hc hBound.
have h := @current_slice_monotone_borel_upper_integral R X mu u hm hfin hu f c
  (`]a,b[ : set (real_line_metric R)) hSetBorel hc hBound.
by rewrite /measure_pushforward in h.
Qed.

End CurrentSliceMonotoneFiniteInterval.

Section CurrentSliceMonotoneExtendedInterval.
Variable R : realType.

(** Source for [current_slice_monotone_extended_interval_borel]: rays and
    finite open intervals make every extended-endpoint domain Borel. *)
Lemma current_slice_monotone_extended_interval_borel (a b : \bar R) :
  borel_set (current_slice_monotone_extended_interval a b : set (real_line_metric R)).
Proof.
rewrite /current_slice_monotone_extended_interval.
case: a=> [a| |]; case: b=> [b| |].
- have he : [set r : real_line_metric R | a%:E < r%:E < b%:E] = `]a,b[.
    by apply/seteqP; split=> r /=; rewrite !lte_fin.
  by rewrite he; exact: open_borel_set
    (@interval_open R (BRight a) (BLeft b) isT isT).
- have he : [set r : real_line_metric R | a%:E < r%:E < +oo] =
      [set r : real_line_metric R | (a < r)%R].
    by apply/seteqP; split=> r /=; rewrite lte_fin ltry andbT.
  by rewrite he; exact: open_borel_set (@open_gt R a).
- have he : [set r : real_line_metric R | a%:E < r%:E < -oo] = set0.
    by apply/seteqP; split=> r /=;
      rewrite [r%:E < -oo]ltNge leNye andbF.
  by rewrite he; exact: open_borel_set open0.
- have he : [set r : real_line_metric R | +oo < r%:E < b%:E] = set0.
    by apply/seteqP; split=> r /=.
  by rewrite he; exact: open_borel_set open0.
- have he : [set r : real_line_metric R | +oo < r%:E < +oo] = set0.
    by apply/seteqP; split=> r /=.
  by rewrite he; exact: open_borel_set open0.
- have he : [set r : real_line_metric R | +oo < r%:E < -oo] = set0.
    by apply/seteqP; split=> r /=.
  by rewrite he; exact: open_borel_set open0.
- have he : [set r : real_line_metric R | -oo < r%:E < b%:E] =
      [set r : real_line_metric R | (r < b)%R].
    by apply/seteqP; split=> r /=; rewrite ltNyr andTb lte_fin.
  by rewrite he; exact: open_borel_set (@open_lt R b).
- have he : [set r : real_line_metric R | -oo < r%:E < +oo] = setT.
    by apply/seteqP; split=> r /=; rewrite ltNyr ltry.
  by rewrite he; exact: open_borel_set openT.
- have he : [set r : real_line_metric R | -oo < r%:E < -oo] = set0.
    by apply/seteqP; split=> r /=;
      rewrite [r%:E < -oo]ltNge leNye andbF.
  by rewrite he; exact: open_borel_set open0.
Qed.

Section Estimate.
Variable X : choiceType.
Variables (mu : set X -> \bar R) (u : X -> R) (f : R -> R) (c : R) (a b : \bar R).

(** Source for [current_slice_monotone_extended_interval_integral]: the
    interval estimate of Federer 4.2.1 with arbitrary extended endpoints.
    The real integration domain and the open spatial band use the same two
    strict endpoint conditions. *)
Corollary current_slice_monotone_extended_interval_integral
    (hm : is_measure mu) (hfin : mu setT < +oo)
    (hu : is_measure_measurable_function mu
      (partial_function_total (u : X -> real_line_metric R))) :
  (0 <= c)%R ->
  is_measure_measurable_function (@lebesgue_scalar_measure R) (real_total_integrand f) ->
  function_nonnegative f ->
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    (f r)%:E <= c%:E * positive_radius_lower_limit (fun h =>
      mu (current_slice_monotone_open_band u r h) / h%:E)] ->
  exists I : R, (0 <= I)%R /\
    is_measure_subset_integral (@lebesgue_scalar_measure R)
      (current_slice_monotone_extended_interval a b) (real_total_integrand f) I%:E /\
    I%:E <= c%:E * mu (current_slice_monotone_extended_band u a b).
Proof.
move=> hc hf hf0 hBound.
have h := @current_slice_monotone_borel_integral R X mu u hm hfin hu f c
  (current_slice_monotone_extended_interval a b : set (real_line_metric R))
  (current_slice_monotone_extended_interval_borel a b) hc hf hf0 hBound.
by rewrite /measure_pushforward in h.
Qed.

(** Source for [current_slice_monotone_extended_interval_upper_integral]:
    arbitrary-endpoint upper-integral estimate without a measurability
    hypothesis on the nonnegative slice-mass function. *)
Corollary current_slice_monotone_extended_interval_upper_integral
    (hm : is_measure mu) (hfin : mu setT < +oo)
    (hu : is_measure_measurable_function mu
      (partial_function_total (u : X -> real_line_metric R))) :
  (0 <= c)%R ->
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    (f r)%:E <= c%:E * positive_radius_lower_limit (fun h =>
      mu (current_slice_monotone_open_band u r h) / h%:E)] ->
  measure_subset_upper_integral (@lebesgue_scalar_measure R)
    (current_slice_monotone_extended_interval a b) (real_total_integrand f) <=
    c%:E * mu (current_slice_monotone_extended_band u a b).
Proof.
move=> hc hBound.
have h := @current_slice_monotone_borel_upper_integral R X mu u hm hfin hu f c
  (current_slice_monotone_extended_interval a b : set (real_line_metric R))
  (current_slice_monotone_extended_interval_borel a b) hc hBound.
by rewrite /measure_pushforward in h.
Qed.

End Estimate.
End CurrentSliceMonotoneExtendedInterval.
