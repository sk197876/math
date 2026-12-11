(** Giusti (2003), Theorems 2.12 and 2.13, pp. 64–66.
    Integrate the one-piece and two-piece distribution inequalities with
    the exact constants preceding the final choice of the threshold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureNonnegativeLowerIntegral PartialExtendedOrderLoci
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP
  CountablyMeasurableUP LebesgueScalarMeasure
  RealMetricBackground RealPower SummableRealFunctionUP ExtendedRealOrderTopology.
From Giusti2003 Require Import MarcinkiewiczDistributionIntegral MarcinkiewiczPieceFubini
  MarcinkiewiczPieceMoments MarcinkiewiczMomentComparison MarcinkiewiczWeightedLevel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MomentEstimate.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (hMu : is_measure mu) (hNu : is_measure nu).
Variables (u : X -> real_line_metric R) (a : Y -> real_line_metric R).
Hypotheses (hU : is_measure_measurable_function mu (partial_function_total u))
  (hA : is_measure_measurable_function nu (partial_function_total a))
  (hu : forall x, 0 <= u x) (ha : forall y, 0 <= a y).
Hypotheses (hMuCount : measure_countably_measurable mu setT)
  (hNuCount : measure_countably_measurable nu setT).
Variable gamma : R.
Hypothesis hg : 0 < gamma.
Local Notation U := (giusti_marcinkiewicz_piece_moment mu u (giusti_marcinkiewicz_strict_cut gamma)).
Local Notation L := (giusti_marcinkiewicz_piece_moment mu u (giusti_marcinkiewicz_closed_cut gamma)).
Local Notation Level t := (nu [set y | (t < a y)%R]).
Local Notation W p q t := ((giusti_marcinkiewicz_positive_level_power (p-q-1) t)%:E).

Lemma giusti_marcinkiewicz_input_moment_nonnegative (cut : R -> R -> bool) (q t : R) :
  (0 <= giusti_marcinkiewicz_piece_moment mu u cut q t)%E.
Proof.
apply: (measure_lower_integral_nonnegative hMu).
apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=> x _.
pose y := giusti_marcinkiewicz_piece_value u cut q t x.
exists y%:E; split; first by [].
rewrite lee_fin /y /giusti_marcinkiewicz_piece_value.
by case: ifP=> // _; exact: real_power_nonnegative.
Qed.

Theorem giusti_2_12_moment_estimate (p s K b : R) :
  1 < s -> s < p ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) p)) b%:E ->
  (forall t, 0 < t -> (Level t <= (K * real_power t (-s))%:E * U s t)%E) ->
  exists c : R, 0 <= c /\ c <= p*K*((p-s)^-1 / real_power gamma (p-s))*b /\
    is_measure_integral nu (real_total_integrand (fun y => real_power (a y) p)) c%:E.
Proof.
move=> hs hsp hi hWeak.
have hp : 1 < p := lt_trans hs hsp.
have hUpper := @giusti_2_12_integrated_upper_input R X mu hMu u hU hu
  hMuCount gamma hg p s b hs hsp hi.
have hM := giusti_marcinkiewicz_integral_level_scale (p*K) hUpper.
rewrite mulrA in hM.
apply: (@giusti_marcinkiewicz_output_moment_bound R Y nu hNu a ha hA p _ _
  hp hNuCount _ hM)=> t.
case: (ltP 0 t)=> ht.
- rewrite -giusti_marcinkiewicz_weight_product //.
  apply: (lee_wpmul2l _ (hWeak t ht)).
  rewrite lee_fin; exact: giusti_distribution_weight_nonnegative (lt_trans ltr01 hp).
rewrite /giusti_distribution_weight /giusti_marcinkiewicz_positive_level_power.
by rewrite (le_gtF ht) !mul0e mule0.
Qed.

Theorem giusti_2_13_moment_estimate (p s r Ks Kr b : R) :
  1 < s -> s < p -> p < r -> 0 <= Ks -> 0 <= Kr ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) p)) b%:E ->
  (forall t, 0 < t -> (Level t <= (Ks * real_power t (-s))%:E * U s t
    + (Kr * real_power t (-r))%:E * L r t)%E) ->
  exists c : R, 0 <= c /\
    c <= p*(Ks*((p-s)^-1 / real_power gamma (p-s)) +
            Kr*((r-p)^-1 / real_power gamma (p-r)))*b /\
    is_measure_integral nu (real_total_integrand (fun y => real_power (a y) p)) c%:E.
Proof.
move=> hs hsp hpr hKs hKr hi hWeak.
have hp : 1 < p := lt_trans hs hsp.
have hp0 : 0 < p := lt_trans ltr01 hp.
pose F t := ((p*Ks)%:E * (W p s t * U s t))%E.
pose G t := ((p*Kr)%:E * (W p r t * L r t))%E.
have hF := @giusti_2_12_integrated_upper_input R X mu hMu u hU hu
  hMuCount gamma hg p s b hs hsp hi.
have hG := @giusti_2_13_integrated_lower_input R X mu hMu u hU hu
  hMuCount gamma hg p r b hp hpr hi.
have hW q t : (0 <= W p q t)%E.
  rewrite lee_fin /giusti_marcinkiewicz_positive_level_power.
  by case: ifP=> // _; exact: real_power_nonnegative.
have hFn t : (0 <= F t)%E.
  apply: mule_ge0; first by rewrite lee_fin; exact: mulr_ge0 (ltW hp0) hKs.
  exact: (mule_ge0 (hW s t) (giusti_marcinkiewicz_input_moment_nonnegative _ s t)).
have hGn t : (0 <= G t)%E.
  apply: mule_ge0; first by rewrite lee_fin; exact: mulr_ge0 (ltW hp0) hKr.
  exact: (mule_ge0 (hW r t) (giusti_marcinkiewicz_input_moment_nonnegative _ r t)).
have hM := giusti_marcinkiewicz_integral_level_add hFn hGn
  (giusti_marcinkiewicz_integral_level_scale (p*Ks) hF)
  (giusti_marcinkiewicz_integral_level_scale (p*Kr) hG).
have e : p*Ks*((p-s)^-1 / real_power gamma (p-s)*b) +
    p*Kr*((r-p)^-1 / real_power gamma (p-r)*b) =
    p*(Ks*((p-s)^-1 / real_power gamma (p-s)) +
       Kr*((r-p)^-1 / real_power gamma (p-r)))*b by ring.
rewrite e in hM.
apply: (@giusti_marcinkiewicz_output_moment_bound R Y nu hNu a ha hA p _ _
  hp hNuCount _ hM)=> t.
case: (ltP 0 t)=> ht.
- rewrite /F /G -!giusti_marcinkiewicz_weight_product //.
  have hD : (0 <= (giusti_distribution_weight p t)%:E)%E.
    rewrite lee_fin; exact: giusti_distribution_weight_nonnegative hp0.
  have hUpper : (0 <= (Ks * real_power t (-s))%:E * U s t)%E.
    apply: mule_ge0; first by rewrite lee_fin mulr_ge0 ?real_power_nonnegative.
    exact: giusti_marcinkiewicz_input_moment_nonnegative.
  have hLower : (0 <= (Kr * real_power t (-r))%:E * L r t)%E.
    apply: mule_ge0; first by rewrite lee_fin mulr_ge0 ?real_power_nonnegative.
    exact: giusti_marcinkiewicz_input_moment_nonnegative.
  rewrite -ge0_muleDr //.
  exact: (@lee_wpmul2l R _ hD _ _ (hWeak t ht)).
rewrite /F /G /giusti_distribution_weight /giusti_marcinkiewicz_positive_level_power.
by rewrite (le_gtF ht) !mul0e !mule0 adde0.
Qed.
End MomentEstimate.
