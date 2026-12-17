(** Federer (1969), 4.3.11, p. 448: upper integrals suffice for the
    translation averages. The density-one assertion of 2.9.11, p. 158,
    recovers an almost-everywhere bound without measurability of the
    as-yet unextended integral flat slice distance. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import RealMetricBackground MetricClosedBalls
  CenteredBallRelations CenteredRatioOneLocalMass
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureDerivationContext MeasureRestriction MeasureDensityPoints
  DensityMeasurableSets MeasureSubsetIntegral MeasureCharacteristicUpperBound MeasureIntegralBounds
  MeasureStepIntegralIdentification
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureUpperIntegralMonotone MeasureUpperIntegralScale
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci ExtendedRealReciprocalBounds ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section SliceIntegralHolderDensity.
Variable R : realType.
Variable X : metricType R.
Variable mu : set X -> \bar R.
Hypothesis hContext : is_measure_derivation_context mu
  (@centered_closed_ball_relation R X).
Local Notation hm := (derivation_measure_law
  (derivation_context_measure hContext)).
Variable W : set X.
Variable u : X -> \bar R.
Hypothesis hu : forall x, 0 <= u x.
Variable c : R.
Hypothesis hc : (0 <= c)%R.
Hypothesis hBall : forall x r, (0 < r)%R -> 0 < mu (metric_closed_ball x r)
  /\ mu (metric_closed_ball x r) < +oo.
Hypothesis hAverage : forall x, W x -> exists s : R, (0 < s)%R /\
  forall r, (0 < r < s)%R ->
  measure_subset_upper_integral mu (metric_closed_ball x r)
    (partial_function_total u) <= c%:E * mu (metric_closed_ball x r).

(** Source for [slice_integral_holder_excess_null]: combine the
    upper-integral comparison and characteristic bound of 2.4.3(2),
    p. 81, and 2.4.5, p. 84, with 2.9.11, p. 158. *)
Local Lemma slice_integral_holder_excess_null (e : R) : (0 < e)%R ->
  mu (W `&` [set x | (c+e)%R%:E < u x]) = 0.
Proof.
move=> he.
pose A := W `&` [set x | (c+e)%R%:E < u x].
pose V := @centered_closed_ball_relation R X.
pose P := measure_density_one_points mu V A.
have hNull := (@density_one_points_conclusions R X mu V A hContext).2.1.
have hEmpty : A `&` P `<=` set0.
  move=> x [[hxW _] hxP].
  have [s [hs hS]] := @hAverage x hxW.
  pose a := (c+e)%R.
  pose b := (c+e/2)%R.
  have hHalf : (0 < e/2)%R by rewrite divr_gt0 // ltr0n.
  have hb : (0 < b)%R.
    apply: le_lt_trans hc _; by rewrite /b ltrDl.
  have hba : (b < a)%R by rewrite /a /b ltrD2l ltr_pdivrMr ?ltr0n // mulr_natr ltrDl.
  have ha := lt_trans hb hba.
  pose l := (a/b)%R.
  have hl : (1 < l)%R by rewrite /l ltr_pdivlMr // mul1r.
  have [d [hd hD]] := @centered_density_one_local_mass_comparison R X mu
    (measure_restrict mu A) x l (derivation_context_measure hContext) hxP hl.
  pose r := (Num.min d s / 2)%R.
  have hMin : (0 < Num.min d s)%R.
    change (is_true (0 < Num.min d s)%R); by rewrite lt_min hd hs.
  have hr0 : (0 < r)%R by rewrite /r divr_gt0 ?ltr0n.
  have hrSmall : (r < Num.min d s)%R.
    by rewrite /r ltr_pdivrMr ?ltr0n // mulr_natr ltrDl.
  have /andP [hrD hrS] : ((r < d) && (r < s))%R by rewrite -lt_min.
  pose B := metric_closed_ball x r.
  have [hB0 hBfin] := @hBall x r hr0.
  have hBnum : mu B \is a fin_num by rewrite (ge0_fin_numE (ltW hB0)).
  pose chi := @CharacteristicFunction.value R X (B `&` A).
  have hChi := @CharacteristicFunction.laws R X (B `&` A).
  pose v := partial_real_function_embed (partial_function_total chi).
  pose w := partial_extended_function_scale a v.
  have hMass := @measure_characteristic_upper_bound R X mu hm (B `&` A) chi hChi.
  have hBelow : a%:E * mu (B `&` A) <= measure_upper_integral mu w.
    rewrite /w (@measure_upper_integral_positive_scale R X mu hm a v ha).
    have hAe : 0 <= a%:E by rewrite lee_fin; exact: ltW ha.
    have hMul := lee_wpmul2l hAe hMass.
    by rewrite /v; exact hMul.
  have hAbove : measure_upper_integral mu w <=
      measure_subset_upper_integral mu B (partial_function_total u).
    apply: (@measure_upper_integral_monotone R X mu hm w
      (partial_function_zero_extension (0 : extended_real_line R) B (partial_function_total u))).
    apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> y _.
    have hVal : partial_function_graph w y (a%:E * (chi y)%:E).
      exists (chi y)%:E; split=> //.
      by exists (chi y).
    case: (pselect (B y))=> hy.
    - exists (a%:E * (chi y)%:E), (u y); split=> //; split.
        by rewrite partial_function_zero_extension_on.
      change (is_true (a%:E * (chi y)%:E <= u y)).
      rewrite /chi.
      case: (pselect (A y))=> hAy.
      + rewrite (characteristic_on_set hChi (conj hy hAy)) mule1.
        exact: ltW hAy.2.
      + by rewrite (characteristic_off_set hChi (fun h => hAy h.2)) mule0; exact: hu.
    - exists (a%:E * (chi y)%:E), 0; split=> //; split.
        by rewrite partial_function_zero_extension_off.
      change (is_true (a%:E * (chi y)%:E <= 0)).
      by rewrite /chi (characteristic_off_set hChi (fun h => hy h.1)) mule0.
  have hBounds : a%:E * mu (B `&` A) <= c%:E * mu B :=
    le_trans hBelow (le_trans hAbove (@hS r (introT andP (conj hr0 hrS)))).
  have hDensity := @hD r (introT andP (conj hr0 hrD)).
  have hBe : 0 <= b%:E by rewrite lee_fin; exact: ltW hb.
  have hScaled := lee_wpmul2l hBe hDensity.
  have hCancel : (b * l = a)%R by rewrite /l mulrC divfK // gt_eqF.
  change (is_true (b%:E * mu B <= b%:E * (l%:E * mu (A `&` B)))) in hScaled.
  rewrite [A `&` B]setIC muleA -EFinM hCancel in hScaled.
  have hBad := le_trans hScaled hBounds.
  pose q := fine (mu B).
  have hVol : mu B = q%:E by rewrite /q fineK.
  rewrite hVol -!EFinM lee_fin ler_pM2r in hBad.
  - have hbc : (c < b)%R by rewrite /b ltrDl divr_gt0 // ltr0n.
    by move: hbc; rewrite ltNge hBad.
  by move: hB0; rewrite -/B hVol lte_fin.
have hSet : A `\` P = A.
  apply/seteqP; split=> x; first exact: proj1.
  by move=> hx; split=> // hp; exact: (hEmpty x (conj hx hp)).
change (mu (A `\` P) = 0) in hNull.
by rewrite hSet in hNull.
Qed.

(** Source for [slice_integral_holder_almost_of_ball_upper]: the
    density deduction for the averages in Federer 4.3.10, pp. 447–448,
    with the integral gauge specified in 4.3.11, p. 448. *)
Theorem slice_integral_holder_almost_of_ball_upper :
  measure_almost_everywhere mu [set x | W x -> u x <= c%:E].
Proof.
pose e (j : nat) := ((j.+1%:R : R)^-1)%R.
have he j : (0 < e j)%R by rewrite /e invr_gt0 ltr0n.
have hA j : measure_almost_everywhere mu
    (~` (W `&` [set x | (c+e j)%R%:E < u x])).
  by rewrite /measure_almost_everywhere setCK; exact: slice_integral_holder_excess_null.
have hAll := measure_almost_everywhere_countable hm (countableP _)
  (fun j (_ : True) => hA j).
apply: (measure_almost_everywhere_mono hm _ hAll)=> x hx hxW.
apply: (@extended_real_reciprocal_upper_bound R (u x) c)=> j.
rewrite leNgt; apply/negP=> hStrict.
exact: (hx j Logic.I (conj hxW hStrict)).
Qed.
End SliceIntegralHolderDensity.
