(** Giusti (2003), Theorem 2.14, pp. 66–68.
    The strong and BMO bounds for a linear map on L^s give the
    centred inequality (2.50) with the powers in (2.51). *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureSplit RealNormUP NormMetric CompleteMetricUP
  VectorDaniellHypotheses MeasureIntegralUP MeasurableFunctionUP MeasurableNormedBasic
  CountablyMeasurableUP PartialFunctionBasic SummableRealFunctionUP LatticeL1ApproximationLaws RealPower.
From Giusti2003 Require Import CalderonZygmundCubes JohnNirenbergCubes JohnNirenbergMeanField
  JohnNirenbergCellMeans MarcinkiewiczLevelSplit.
From Giusti2003 Require Import StampacchiaCubeMeans StampacchiaHighEndpoint
  StampacchiaFiniteInput StampacchiaRestoringMean.
From mathcomp Require Import ring.
From Federer Require Import MeasureRestriction MeasureIntegralComparison MeasureLpNorm
  MeasureVectorIntegralUP RestrictedTotalLone RestrictedFunctionMeasurability
  RealTotalCharacteristicBounds SeparableTargetNormedMeasurability RealPowerContinuity.
From Giusti2003 Require Import CalderonZygmundCellMeans PartitionOscillationRestriction
  StampacchiaLocalCentering StampacchiaMeanNorm.
From Giusti2003 Require Import StampacchiaFiniteMeasureInclusion StampacchiaRestoredNorm.
From Giusti2003 Require Import StampacchiaCubeInterpolationAE.
From Giusti2003 Require Import JohnNirenbergCubeTail.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Stampacchia.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variables (s p : R).
Hypotheses (hs : 1 < s) (hsp : s < p).
Let q := p+1.
Let hpq : p < q.
Proof. by rewrite /q -{1}(addr0 p) ltrD2l ltr01. Qed.
Definition giusti_2_14_stampacchia_ae_constant := @giusti_2_14_cube_interpolation_constant_ae R n s p q hs hsp hpq.

Lemma giusti_2_14_stampacchia_ae_constant_positive : 0 < giusti_2_14_stampacchia_ae_constant.
Proof. exact: giusti_2_14_cube_interpolation_constant_ae_positive. Qed.

Variables (corner : R_n R n) (side : R).
Hypothesis hSide : 0 < side.
Local Notation root := (giusti_calderon_zygmund_domain corner side).
Local Notation S := [the choiceType of (giusti_jn_cube root)].
Local Notation m := (@giusti_jn_cube_mass R n root).
Local Notation r := (@giusti_2_14_root_cube R n corner side hSide).
Variables (X : choiceType) (V W : lmodType R).
Variables (NV : V -> R) (NW : W -> R).
Hypotheses (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Hypotheses (hSep : is_separable_normed_space hNW)
  (hComplete : is_complete_metric_space (real_norm_metric_space hNW)).
Variable mu : set X -> \bar R.
Hypotheses (hMu : is_measure mu) (hMuCount : measure_countably_measurable mu setT).
Variable mass : R.
Hypothesis hMass : mu setT = mass%:E.
Variable T : (X -> V) -> E -> W.
Local Notation y := (@giusti_2_14_cube_integral R n root W NW hNW).
Local Notation osc f := (@giusti_jn_oscillation R n root W NW f (y f)).
Local Notation InP u k b := (is_measure_integral mu
  (real_total_integrand (fun x => real_power (NV (u x)) k)) b%:E).
Local Notation OutP f k b := (is_measure_integral Leb
  (real_total_integrand (fun x => real_power (NW (f x)) k)) b%:E).
Local Notation Meas f := (is_measure_measurable_function Leb
  (partial_function_total (f : E -> real_norm_metric_space hNW))).
Local Notation Summable f := (is_measure_summable Leb (real_total_integrand (fun x => NW (f x)))).
Local Notation Ls u := (exists b : R, InP u s b).

Lemma giusti_2_14_higher_moment_in_domain u k b : s < k -> InP u k b -> Ls u.
Proof.
move=> hsk hb.
have [c hc] := @giusti_2_14_finite_cut_moment R X V NV hNV mu hMu mass hMass u s k b setT
  (lt_trans ltr01 hs) hsk (measure_measurable_whole hMu) hb.
exists c.
have e : giusti_jn_vector_cutoff setT u = u.
  apply: funext=> x; rewrite /giusti_jn_vector_cutoff.
  case: (pselect (setT x))=> hX; first by [].
  exact: False_ind _ (hX Logic.I).
by rewrite e in hc.
Qed.

Section AdmissibleInputs.
Variable admissible : (X -> V) -> Prop.
Hypothesis hTruncate : forall u a, admissible u ->
  admissible (giusti_marcinkiewicz_upper NV u a) /\
  admissible (giusti_marcinkiewicz_lower NV u a).
Local Notation D u := (admissible u /\ Ls u).
Hypothesis hData : forall u, D u -> Meas (T u) /\ Summable (T u).
Hypothesis hLinear : forall u v, D u -> D v ->
  measure_almost_everywhere Leb [set x : E | T (fun x => u x+v x) x = T u x+T v x].
Variables (As Ainf : R).
Hypotheses (hAs : 0 < As) (hAi : 0 < Ainf).
Hypothesis hStrong : forall u b, admissible u -> InP u s b ->
  exists l : R, OutP (T u) s l /\ l <= real_power As s * b.
Hypothesis hBMO : forall u M, D u -> 0 <= M -> (forall x, NV (u x) <= M) ->
  forall a : S, osc (T u) a / m a <= Ainf * M.

Let T0 (u : X -> V) := if pselect (D u) then T u else fun _ => 0.

Lemma giusti_2_14_extension_on_admissible_domain u : D u -> T0 u = T u.
Proof. by move=> h; rewrite /T0; case: pselect. Qed.

Theorem giusti_2_14_stampacchia_ae_on_domain u b : admissible u -> InP u p b ->
  let avg := (m r)^-1 *: y (T u) r in
  let centred := giusti_jn_vector_cutoff root (fun x => T u x-avg) in
  exists c : R, 0 <= c /\ OutP centred p c /\
    real_power c p^-1 <= giusti_2_14_stampacchia_ae_constant *
      real_power As (s/p) * real_power Ainf ((p-s)/p) * real_power b p^-1.
Proof.
move=> hAdm hb avg centred.
have hField v : Meas (T0 v) /\ Summable (T0 v).
  rewrite /T0; case: (pselect (D v))=> hV.
  - exact: hData.
  split.
  - exact: (@measurable_normed_total_constant R E W NW hNW Leb hLeb 0).1.
  have eZ : (fun _ : E => NW (0 : W)) = fun _ : E => (0 : R).
    apply: funext=> x; exact: (real_seminorm_zero (proj1 hNW)).
  rewrite eZ; exists (0 : R).
  exact: real_total_zero_integral hLeb.
have hZero v : ~ admissible v -> T0 v = fun _ => 0.
  move=> hV; rewrite /T0; case: pselect=> // hD.
  exact: False_ind _ (hV hD.1).
have hStrong0 v d : InP v s d -> exists l : R, OutP (T0 v) s l /\ l <= real_power As s * d.
  move=> hd; rewrite /T0; case: (pselect (D v))=> hD.
  - exact: (@hStrong v d hD.1 hd).
  have e : (fun _ : E => real_power (NW (0 : W)) s) = fun _ => 0.
    apply: funext=> x.
    by rewrite (real_seminorm_zero hNW.1) real_power_zero_base ?gt_eqF // (lt_trans ltr01 hs).
  have hd0 : 0 <= d.
    rewrite -lee_fin; apply: (@measure_integral_monotone R X mu hMu _ _ 0%E d%:E
      (real_total_zero_integral hMu) hd).
    exact: (@real_total_pointwise_order_almost R X mu hMu _ _ (fun x => real_power_nonnegative _ _)).
  exists (0:R); rewrite e; split; first exact: (@real_total_zero_integral R E Leb hLeb).
  exact: mulr_ge0 (real_power_nonnegative _ _) hd0.
have hBMO0 v M : 0 <= M -> (forall x, NV (v x) <= M) ->
    forall a : S, osc (T0 v) a / m a <= Ainf * M.
  move=> hM hv a; rewrite /T0; case: (pselect (D v))=> hD.
  - exact: (@hBMO v M hD hM hv a).
  rewrite (@giusti_2_14_cube_zero_oscillation R n root W NW hNW hSep hComplete a) mul0r.
  exact: mulr_ge0 (ltW hAi) hM.
have hSplit v k d : admissible v -> s < k -> InP v k d -> forall a : R, 0 < a ->
    measure_almost_everywhere Leb [set x : E |
      T0 v x = T0 (giusti_marcinkiewicz_upper NV v a) x + T0 (giusti_marcinkiewicz_lower NV v a) x].
  move=> hV hsk hd a _.
  have hv : D v := conj hV (giusti_2_14_higher_moment_in_domain hsk hd).
  have [hU hL] := @hTruncate v a hV.
  have [hUp hLo] := @giusti_2_14_truncations_in_domain R X V NV hNV mu hMu mass hMass
    v s k d a (lt_trans ltr01 hs) hsk hd.
  have hDUp : D (giusti_marcinkiewicz_upper NV v a) := conj hU hUp.
  have hDLo : D (giusti_marcinkiewicz_lower NV v a) := conj hL hLo.
  rewrite !(giusti_2_14_extension_on_admissible_domain hv).
  rewrite (giusti_2_14_extension_on_admissible_domain hDUp) (giusti_2_14_extension_on_admissible_domain hDLo).
  have h := @hLinear _ _ hDUp hDLo.
  by rewrite giusti_marcinkiewicz_split in h.
have h := @giusti_2_14_centered_cube_interpolation_on_domain_ae R n s p q hs hsp hpq corner side hSide X V W
  NV NW hNV hNW hSep hComplete mu hMu hMuCount T0 hField As Ainf hAs hAi hStrong0 hBMO0 admissible hZero hSplit u b hAdm hb.
rewrite /giusti_2_14_centered_operator (giusti_2_14_extension_on_admissible_domain (conj hAdm (giusti_2_14_higher_moment_in_domain hsp hb))) in h.
exact: h.
Qed.

Corollary giusti_2_14_stampacchia_ae_on_domain_integrable u b : admissible u -> InP u p b ->
  exists c : R, OutP (giusti_jn_vector_cutoff root (T u)) p c.
Proof.
move=> hAdm hb.
have [c [_ [hC _]]] := @giusti_2_14_stampacchia_ae_on_domain u b hAdm hb.
have [hMeas hVolume] := @giusti_jn_cube_measure R n root r.
have hU := (@hData u (conj hAdm (giusti_2_14_higher_moment_in_domain hsp hb))).1.
exact: (@giusti_2_14_add_mean_integrable R E W NW hNW Leb hLeb root hMeas (T u) p (m r) c
  ((m r)^-1 *: y (T u) r) (lt_trans (lt_trans ltr01 hs) hsp) hVolume hU hC).
Qed.
Local Notation LpRoot u :=
  (measure_lp_norm (measure_restrict Leb root) NW p
    (partial_function_total (u : E -> real_norm_metric_space hNW))).

Corollary giusti_2_14_stampacchia_ae_on_domain_full_norm u b : admissible u -> InP u p b ->
  let C := (giusti_2_14_stampacchia_ae_constant * real_power As (s/p) *
      real_power Ainf ((p-s)/p) +
      (real_power (m r) p^-1 / real_power (m r) s^-1) * As *
      real_power mass ((1-s/p)*s^-1)) in
  (LpRoot (T u) <= (C * real_power b p^-1)%:E)%E.
Proof.
move=> hAdm hb /=; set C := (_+_)%R.
pose rho := measure_restrict Leb root.
have hRho : is_measure rho := measure_restrict_is_measure hLeb root.
have hp : 1 < p := lt_trans hs hsp.
have hs0 : 0 < s := lt_trans ltr01 hs.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hMass0 : 0 <= mass.
  have hm := @measure_nonnegative R X mu hMu setT.
  by move: hm; rewrite hMass lee_fin.
have [a [ha [hA hALe]]] := @giusti_2_14_lower_moment_bound R X mu hMu
  (fun x => NV (u x)) mass s p b hMass0 hMass hs0 hsp
  (fun x => real_seminorm_nonnegative hNV.1 (u x)) hb.
have hDu : D u by split=> //; exists a.
have [hU hLone] := @hData u hDu.
have [l [hL hLLe]] := @hStrong u a hAdm hA.
have [hMeas hVolume] := @giusti_jn_cube_measure R n root r.
have hMassR : rho setT = (m r)%:E by rewrite /rho /measure_restrict setIT hVolume.
have hm0 := @giusti_jn_cube_mass_positive R n root r.
have [c [hc [hC hCLe]]] := @giusti_2_14_stampacchia_ae_on_domain u b hAdm hb.
pose yU := y (T u) r.
pose avg := (m r)^-1 *: yU.
pose g x := real_power (NW (T u x)) s.
have hSum : is_measure_summable Leb (real_total_integrand g) by exists l.
pose lR := giusti_calderon_zygmund_integral Leb g root.
have hI := @giusti_2_10_cutoff_integral R E Leb hLeb g hSum root hMeas.
have hlR : 0 <= lR := @giusti_2_10_integral_nonnegative R E Leb hLeb g hSum
  (fun x => real_power_nonnegative _ _) root hMeas.
have hRL : lR <= l.
  rewrite -lee_fin; apply: (measure_integral_monotone hLeb hI hL).
  apply: (@real_total_pointwise_order_almost R E Leb hLeb)=> x.
  case: (pselect (root x))=> hx.
  - by rewrite (@giusti_2_10_cutoff_on R E g root x hx).
  by rewrite (@giusti_2_10_cutoff_off R E g root x hx); exact: real_power_nonnegative.
rewrite (@giusti_2_14_cell_scalar_cutoff R E root g) in hI.
have hIR := (restricted_real_integral_cutoff_iff hLeb g lR%:E hMeas).2 hI.
have hY := @giusti_2_14_cube_integral_summable R n root W NW hNW hSep hComplete
  (T u) hU hLone r.
have hYR := @giusti_2_14_restricted_cell_mean R E W NW hNW hSep Leb hLeb root hMeas
  (T u) yU hU hLone hY.
have hMean := @giusti_2_14_mean_norm R E W NW hNW rho hRho (T u) (m r) s lR yU
  hm0 hMassR hs hYR hIR.
have hInvS : 0 < s^-1 by rewrite invr_gt0.
have hL0 := real_power_nonnegative As s.
have hLBound := le_trans hRL (le_trans hLLe (@ler_wpM2l R _ hL0 _ _ hALe)).
have hLP := @real_power_monotone R lR _ s^-1 hlR hLBound hInvS.
rewrite (@real_power_product R (real_power As s) _ s^-1 hL0
  (mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _))) in hLP.
rewrite (real_power_root_cancel (ltW hAs) hs0) in hLP.
rewrite (@real_power_product R (real_power b (s/p)) (real_power mass (1-s/p)) s^-1
  (real_power_nonnegative _ _) (real_power_nonnegative _ _)) in hLP.
have hPositiveRatio : 0 < s/p by rewrite divr_gt0.
have hPositiveConj : 0 < 1-s/p by rewrite subr_gt0 ltr_pdivrMr // mul1r.
have hb0 : 0 <= b.
  rewrite -lee_fin; apply: (@measure_integral_monotone R X mu hMu _ _ 0%:E b%:E
    (real_total_zero_integral hMu) hb).
  exact: (@real_total_pointwise_order_almost R X mu hMu _ _ (fun x => real_power_nonnegative _ _)).
rewrite !real_power_positive_iterate ?hb0 ?hMass0 ?hPositiveRatio ?hPositiveConj // in hLP.
have hE : (s/p)*s^-1 = p^-1 by rewrite [s/p]mulrC -mulrA mulfV ?mulr1 ?gt_eqF.
rewrite hE in hLP.
pose k := real_power (m r) p^-1 / real_power (m r) s^-1.
have hk0 : 0 <= k by rewrite /k divr_ge0 ?real_power_nonnegative.
have hFactor : real_power (m r) s^-1 != 0 by rewrite gt_eqF ?real_power_strictly_positive.
have hScaled := @ler_wpM2l R k hk0 _ _ (le_trans hMean hLP).
have eAvg : k * (NW avg * real_power (m r) s^-1) = NW avg * real_power (m r) p^-1.
  by rewrite mulrCA /k divfK.
rewrite eAvg in hScaled.
have hField0 := @measurable_function_for_restricted_measure R E _ Leb hLeb root _ hU.
have [D0 [hCount hDense]] := hSep.
have hField := @separable_target_measurable_normed R E W NW hNW D0 rho hRho _ hCount hDense hField0.
have hC' : is_measure_integral rho
  (real_total_integrand (fun x => real_power (NW (T u x-avg)) p)) c%:E.
  rewrite (@restricted_real_integral_cutoff_iff R E Leb hLeb root _ c%:E hMeas).
  rewrite -(@giusti_2_14_cell_scalar_cutoff R E root _) -(@giusti_2_14_power_cutoff R E W
    NW hNW root (fun x => T u x-avg) p hp0).
  exact: hC.
apply: le_trans (@giusti_2_14_restored_norm R E W NW hNW rho hRho (T u) p (m r) c avg
  (ltW hp) (ltW hm0) hMassR hField hC') _.
rewrite lee_fin.
apply: le_trans (lerD hCLe hScaled) _.
have -> : C * real_power b p^-1 =
  giusti_2_14_stampacchia_ae_constant * real_power As (s/p) *
    real_power Ainf ((p-s)/p) * real_power b p^-1 +
  k * (As * (real_power b p^-1 * real_power mass ((1-s/p)*s^-1))).
  rewrite /C /k; ring.
exact: lexx.
Qed.
End AdmissibleInputs.

Hypothesis hData : forall u, Ls u -> Meas (T u) /\ Summable (T u).
Hypothesis hLinear : forall u v, Ls u -> Ls v ->
  measure_almost_everywhere Leb [set x : E | T (fun x => u x+v x) x = T u x+T v x].
Variables (As Ainf : R).
Hypotheses (hAs : 0 < As) (hAi : 0 < Ainf).
Hypothesis hStrong : forall u b, InP u s b ->
  exists l : R, OutP (T u) s l /\ l <= real_power As s * b.
Hypothesis hBMO : forall u M, Ls u -> 0 <= M -> (forall x, NV (u x) <= M) ->
  forall a : S, osc (T u) a / m a <= Ainf * M.

Lemma giusti_2_14_extension_on_domain u : Ls u ->
  (if pselect (Ls u) then T u else fun _ => 0) = T u.
Proof. by move=> hu; case: pselect. Qed.

Local Notation LpRoot u :=
  (measure_lp_norm (measure_restrict Leb root) NW p
    (partial_function_total (u : E -> real_norm_metric_space hNW))).

Theorem giusti_2_14_stampacchia_ae u b : InP u p b ->
  let avg := (m r)^-1 *: y (T u) r in
  let centred := giusti_jn_vector_cutoff root (fun x => T u x-avg) in
  exists c : R, 0 <= c /\ OutP centred p c /\
    real_power c p^-1 <= giusti_2_14_stampacchia_ae_constant *
      real_power As (s/p) * real_power Ainf ((p-s)/p) * real_power b p^-1.
Proof.
move=> hb.
exact: (@giusti_2_14_stampacchia_ae_on_domain (fun _ => True)
  (fun _ _ _ => conj Logic.I Logic.I) (fun v hv => @hData v hv.2)
  (fun v w hv hw => @hLinear v w hv.2 hw.2) As Ainf hAs hAi
  (fun v a _ => @hStrong v a) (fun v M hv => @hBMO v M hv.2) u b Logic.I hb).
Qed.

Corollary giusti_2_14_stampacchia_ae_integrable u b : InP u p b ->
  exists c : R, OutP (giusti_jn_vector_cutoff root (T u)) p c.
Proof.
move=> hb.
exact: (@giusti_2_14_stampacchia_ae_on_domain_integrable (fun _ => True)
  (fun _ _ _ => conj Logic.I Logic.I) (fun v hv => @hData v hv.2)
  (fun v w hv hw => @hLinear v w hv.2 hw.2) As Ainf hAs hAi
  (fun v a _ => @hStrong v a) (fun v M hv => @hBMO v M hv.2) u b Logic.I hb).
Qed.

Corollary giusti_2_14_stampacchia_ae_full_norm u b : InP u p b ->
  let C := (giusti_2_14_stampacchia_ae_constant * real_power As (s/p) *
      real_power Ainf ((p-s)/p) +
      (real_power (m r) p^-1 / real_power (m r) s^-1) * As *
      real_power mass ((1-s/p)*s^-1)) in
  (LpRoot (T u) <= (C * real_power b p^-1)%:E)%E.
Proof.
move=> hb.
exact: (@giusti_2_14_stampacchia_ae_on_domain_full_norm (fun _ => True)
  (fun _ _ _ => conj Logic.I Logic.I) (fun v hv => @hData v hv.2)
  (fun v w hv hw => @hLinear v w hv.2 hw.2) As Ainf hAs hAi
  (fun v a _ => @hStrong v a) (fun v M hv => @hBMO v M hv.2) u b Logic.I hb).
Qed.

End Stampacchia.
