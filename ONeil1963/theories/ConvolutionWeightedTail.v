(** O'Neil (1963), Lemma 1.5, equation (1.7), p. 133.
    At u = f*(t), the weighted clipped integral consists of the
    constant u on the initial interval and the uncut weighted
    tail after t. The singleton at t has zero weighted measure. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval.
From Federer Require Import ExtendedRealOrderTopology MeasurableFunctionUP MeasureUP MeasureBasic MeasureDensityUP MeasureDensity MeasureDensityNullSets
  MeasureIntegralUP MeasureIntegralAddition MeasureIntegralAlmostEquality MeasureSubsetIntegral
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic PartialExtendedArithmetic
  PartialExtendedOrderLoci PartialZeroExtension ExtendedRealPartial
  CountablyMeasurableUP SummableRealFunctionUP
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureExtendedCharacteristicIntegral
  LebesgueScalarMeasure EuclideanLebesgueBoxes.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageClipping RearrangedPositiveDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionWeightedTail.
Variables (R : realType) (X Y : choiceType) (mu : set X -> \bar R) (eta : set Y -> \bar R).
Variables (f : X -> R) (g : Y -> R) (t u : R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation measure_Leb := (lebesgue_scalar_is_measure R).
Local Notation SF := (@oneil_1_2_rearrangement R X mu f).
Local Notation SG := (@oneil_1_2_rearrangement R Y eta g).
Local Notation Fav := (@oneil_1_2_rearranged_average R X mu f t).
Local Notation Gav := (@oneil_1_2_rearranged_average R Y eta g t).
Local Notation density := (partial_function_total (fun x : R =>
  (@oneil_1_5_positive_rearranged_density R Y eta g x : extended_real_line R))).
Local Notation nu := (measure_with_density Leb density).
Local Notation I := (`]0,t[%classic : set R).
Local Notation J := [set x : R | t < x].
Local Notation total f := (partial_function_total (fun x : R => (f x:extended_real_line R))).
Local Notation low x := (if (0 < x)%R then Order.min u%:E (SF x) else 0%E).
Local Notation chi := (@CharacteristicFunction.value R R I).
Local Notation hchi := (@CharacteristicFunction.laws R R I).

Theorem oneil_1_5_clipped_weighted_tail (b : \bar R) :
  0 < t -> 0 <= u -> SF t=u%:E ->
  is_measure_measurable_function Leb density -> (0 <= b)%E ->
  is_measure_subset_integral nu J (total SF) b ->
  is_measure_integral nu (total (fun x => low x)) ((t*u)%:E*Gav+b)%E.
Proof.
move=> t0 u0 quantile measurable_density b0 tail.
have density0 := @oneil_1_5_positive_rearranged_density_nonnegative R Y eta g.
have measure_nu := @measure_with_density_is_measure R R Leb measure_Leb density density0.
have mass : (t%:E*Gav=nu I)%E.
  rewrite /oneil_1_2_rearranged_average muleA -EFinM mulfV ?gt_eqF // mul1e.
  have positive x : I x -> 0 < x by rewrite set_itvoo=> /andP[].
  by rewrite (measure_with_density_laws Leb density I)
    (@oneil_1_5_positive_rearranged_density_subset R Y eta g I positive).
have measured_I : measure_measurable nu I.
  exact: (@measure_with_density_measurable R R Leb measure_Leb density I density0
    (@lebesgue_scalar_open_interval_measurable R 0 t)).
have value := @measure_nonnegative_extended_characteristic_integral R R nu measure_nu I chi u%:E hchi measured_I
  (ltac:(by rewrite lee_fin)).
have eu : (u%:E*nu I=(t*u)%:E*Gav)%E by rewrite -mass muleA -EFinM mulrC.
rewrite eu in value.
have amount0 : (0 <= (t*u)%:E*Gav)%E.
  by rewrite -eu mule_ge0 ?lee_fin ?measure_nonnegative.
have add_value : extended_add ((t*u)%:E*Gav)%E b = Some ((t*u)%:E*Gav+b)%E.
  by rewrite /extended_add (ge0_adde_def amount0 b0).
have joined := @measure_integral_add R R nu measure_nu _ _ _ _ _ value tail add_value.
apply: (@measure_integral_almost_equal R R nu measure_nu _ _ _ joined).
have none : nu [set t]=0%E := @measure_density_null_set R R Leb nu measure_Leb density [set t]
  (measure_with_density_laws Leb density) (@lebesgue_scalar_singleton R t).
have ae : measure_almost_everywhere nu (~` [set t]) by rewrite /measure_almost_everywhere setCK.
apply: (@measure_almost_everywhere_mono R R nu measure_nu _ _ _ ae)=> x xt.
exists (low x); split; last by [].
apply/partial_extended_function_add_graph.
case: (ltP t x)=> side.
- have inside : J x := side.
  have outside : ~ I x by rewrite set_itvoo=> /andP[_ less]; move: (lt_trans side less); rewrite ltxx.
  have pos := lt_trans t0 side.
  have star_le : (SF x <= u%:E)%E by rewrite -quantile; exact: oneil_1_2_rearrangement_antitone (ltW side).
  exists 0%E,(SF x); split.
  + change ((u%:E*(chi x)%:E)%E = 0%E).
    by rewrite (characteristic_off_set hchi outside) mule0.
  split; first by rewrite (partial_function_zero_extension_on _ _ _ inside).
  by rewrite /extended_add (ge0_adde_def (lexx 0%E) (oneil_1_2_rearrangement_nonnegative _ _ _))
    add0e pos (min_r star_le).
have outside : ~ J x by move=> high; move: side; rewrite leNgt high.
have strict : x < t by rewrite lt_neqAle side andbT; apply/eqP.
exists (u%:E*(chi x)%:E)%E,0%E; split; first by [].
split; first by rewrite (partial_function_zero_extension_off _ _ _ outside).
have def (c : \bar R) : extended_add c 0%E=Some c.
  have defined : adde_def c 0%E by apply: fin_num_adde_defl.
  by rewrite /extended_add defined adde0.
rewrite def.
case: (ltP 0 x)=> pos.
- have inside : I x by rewrite set_itvoo; apply/andP; split.
  have star_ge : (u%:E <= SF x)%E by rewrite -quantile; exact: oneil_1_2_rearrangement_antitone side.
  by rewrite ?pos (min_l star_ge) (characteristic_on_set hchi inside) mule1.
have not_pos : (0 < x) = false by rewrite ltNge pos.
have out : ~ I x by rewrite set_itvoo=> /andP[positive _]; rewrite not_pos in positive.
by rewrite ?not_pos (characteristic_off_set hchi out) mule0.
Qed.

Theorem oneil_1_5_add_clipped_and_excess (h h_low h_high b : \bar R) (w : R) :
  is_measure mu -> measure_countably_measurable mu setT ->
  (forall z, measure_measurable mu [set x | z < `|f x|]) ->
  0 < t -> 0 <= u -> 0 <= w -> SF t = u%:E -> (0 <= Gav)%E ->
  is_measure_integral mu (real_total_integrand (fun x => Num.max 0 (`|f x| - u))) w%:E ->
  (h <= h_low+h_high)%E -> (h_low <= (t*u)%:E*Gav+b)%E -> (h_high <= w%:E*Gav)%E ->
  (h <= t%:E*Fav*Gav+b)%E.
Proof.
move=> measure_mu count_mu levels t0 u0 w0 quantile Gav0 excess h_split low_bound high_bound.
have area := @oneil_1_4_rearranged_average_clipping R X mu f t u w%:E
  measure_mu count_mu levels t0 u0 quantile excess.
have rect0 : (0 <= (t*u)%:E)%E by rewrite lee_fin; exact: mulr_ge0 (ltW t0) u0.
have w_E0 : (0 <= w%:E)%E by rewrite lee_fin.
apply: le_trans h_split _.
have estimate := leeD low_bound high_bound.
rewrite area (ge0_muleDl _ rect0 w_E0) //.
by rewrite addeAC in estimate.
Qed.

End ConvolutionWeightedTail.
