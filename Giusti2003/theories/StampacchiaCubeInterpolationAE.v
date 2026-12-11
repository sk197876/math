(** Giusti (2003), Theorem 2.14, (2.50)–(2.51), pp. 66–68.
    Assemble the centred estimate for the actual cube operator from
    the strong and BMO bounds and its additivity on the truncations. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanLebesgueHaar MeasureUP MeasureAlmostUP MeasureAlmostBasic
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses MeasureIntegralUP
  MeasurableFunctionUP CountablyMeasurableUP PartialFunctionBasic SummableRealFunctionUP
  RealMetricBackground RealTotalMeasurabilityProjection RealPower.
From Giusti2003 Require Import CalderonZygmundCubes JohnNirenbergCubes JohnNirenbergMeanField
  JohnNirenbergCellMeans JohnNirenbergCubeTail MarcinkiewiczLevelSplit MarcinkiewiczOperatorBounds StampacchiaFinalInterpolation.
From Giusti2003 Require Import StampacchiaCubeMeans StampacchiaHighEndpoint
  StampacchiaLowEndpoint StampacchiaMomentMeasurability.
From Giusti2003 Require Import StampacchiaCubeAlmostEquality StampacchiaOnCubesAE.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubeInterpolation.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variables (s p q : R).
Hypotheses (hs : 1 < s) (hsp : s < p) (hpq : p < q).
Let hq : 1 < q := lt_trans (lt_trans hs hsp) hpq.
Local Notation A := (@giusti_2_14_weak_cube_constant R n q hq).
Definition giusti_2_14_cube_interpolation_base :=
  real_power A q^-1 * real_power (q/(q-s)) q^-1 * 2 * real_power 2 (s/q).
Local Notation B := giusti_2_14_cube_interpolation_base.
Definition giusti_2_14_cube_interpolation_constant_ae := giusti_2_14_final_coefficient s p q B.

Lemma giusti_2_14_cube_interpolation_base_positive_ae : 0 < B.
Proof.
have hA := @giusti_2_14_weak_cube_constant_positive R n q hq.
have hq0 := lt_trans ltr01 hq.
have hQS : 0 < q-s by rewrite subr_gt0; exact: lt_trans hsp hpq.
rewrite /B !mulr_gt0 ?ltr0n //.
- exact: real_power_strictly_positive.
- exact: real_power_strictly_positive (divr_gt0 hq0 hQS).
apply: real_power_strictly_positive; by rewrite ltr0n.
Qed.

Lemma giusti_2_14_cube_interpolation_constant_ae_positive : 0 < giusti_2_14_cube_interpolation_constant_ae.
Proof.
have hp : 0 < p := lt_trans (lt_trans ltr01 hs) hsp.
have hPS : 0 < p-s by rewrite subr_gt0.
have hQP : 0 < q-p by rewrite subr_gt0.
rewrite /giusti_2_14_cube_interpolation_constant_ae /giusti_2_14_final_coefficient !mulr_gt0 ?ltr0n //.
- apply: real_power_strictly_positive.
  by rewrite mulr_gt0 // addr_gt0 ?invr_gt0.
- apply: real_power_strictly_positive; by rewrite ltr0n.
exact: real_power_strictly_positive giusti_2_14_cube_interpolation_base_positive_ae.
Qed.

Variables (corner : R_n R n) (side : R).
Hypothesis hSide : 0 < side.
Local Notation root := (giusti_calderon_zygmund_domain corner side).
Local Notation S := [the choiceType of (giusti_jn_cube root)].
Local Notation Q := (@giusti_jn_cube_domain R n root).
Local Notation m := (@giusti_jn_cube_mass R n root).
Local Notation r := (@giusti_2_14_root_cube R n corner side hSide).
Variables (X : choiceType) (V W : lmodType R).
Variables (NV : V -> R) (NW : W -> R).
Hypotheses (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Hypotheses (hSep : is_separable_normed_space hNW)
  (hComplete : is_complete_metric_space (real_norm_metric_space hNW)).
Variable mu : set X -> \bar R.
Hypotheses (hMu : is_measure mu) (hMuCount : measure_countably_measurable mu setT).
Variable T : (X -> V) -> E -> W.
Local Notation y := (@giusti_2_14_cube_integral R n root W NW hNW).
Local Notation op := (@giusti_2_14_centered_operator R n corner side hSide X V W NW hNW T).
Local Notation IntV u k b := (is_measure_integral mu
  (real_total_integrand (fun x => real_power (NV (u x)) k)) b%:E).
Local Notation IntW f k b := (is_measure_integral Leb
  (real_total_integrand (fun x => real_power (NW (f x)) k)) b%:E).
Local Notation Meas u := (is_measure_measurable_function Leb
  (partial_function_total (T u : E -> real_norm_metric_space hNW))).
Local Notation Summable u := (is_measure_summable Leb (real_total_integrand (fun x => NW (T u x)))).
Hypothesis hField : forall u, Meas u /\ Summable u.
Variables (As Ainf : R).
Hypotheses (hAs : 0 < As) (hAi : 0 < Ainf).
Hypothesis hStrong : forall u b, IntV u s b ->
  exists l : R, IntW (T u) s l /\ l <= real_power As s * b.
Hypothesis hBMO : forall u M, 0 <= M -> (forall x, NV (u x) <= M) ->
  forall a : S, @giusti_jn_oscillation R n root W NW (T u) (y (T u)) a / m a <= Ainf * M.
Section AdmissibleInputs.
Variable admissible : (X -> V) -> Prop.
Hypothesis hZero : forall u, ~ admissible u -> T u = fun _ => 0.
Hypothesis hSplit : forall u k b, admissible u -> s < k -> IntV u k b -> forall a : R, 0 < a ->
  measure_almost_everywhere Leb [set x : E |
    T u x = T (giusti_marcinkiewicz_upper NV u a) x + T (giusti_marcinkiewicz_lower NV u a) x].

Theorem giusti_2_14_centered_cube_interpolation_on_domain_ae u b : admissible u -> IntV u p b ->
  exists c : R, 0 <= c /\ IntW (op u) p c /\
    real_power c p^-1 <= giusti_2_14_cube_interpolation_constant_ae *
      real_power As (s/p) * real_power Ainf ((p-s)/p) * real_power b p^-1.
Proof.
move=> hAdm hb.
have hp0 := lt_trans (lt_trans ltr01 hs) hsp.
have hq0 := lt_trans hp0 hpq.
have hsq := lt_trans hsp hpq.
have hU := @giusti_2_14_measurable_length_from_power R X mu hMu (fun x => NV (u x)) p b
  hp0 (fun x => real_seminorm_nonnegative hNV.1 (u x)) hb.
have hY v := @giusti_2_14_cube_integral_summable R n root W NW hNW hSep hComplete
  (T v) (hField v).1 (hField v).2.
have hI := @giusti_2_3_centered_integral R n root W NW hNW hSep (T u) (hField u).2 (y (T u)) (hY u) r.
have hO := @real_total_measurability_projection R E Leb hLeb (fun x => NW (op u x)) hI.1.
pose cQ := @giusti_2_14_cube_coefficient_ae R s As Ainf q.
have hcQ : 0 <= cQ by rewrite /cQ /giusti_2_14_cube_coefficient_ae !mulr_ge0 ?ler0n ?real_power_nonnegative.
have hMom v b0 : IntV v q b0 -> forall F : {fset S},
    (forall i j x, i \in F -> j \in F -> Q i x -> Q j x -> i = j) ->
    \sum_(a <- F) @giusti_jn_cube_cost R n root W NW (T v) (y (T v)) q a <=
      real_power (cQ * real_power b0 q^-1) q.
  move=> hb0 F hF.
  case: (pselect (admissible v))=> hV; last first.
    rewrite (@hZero v hV) /giusti_jn_cube_cost.
    have e a : @giusti_jn_oscillation R n root W NW (fun _ => 0) (y (fun _ => 0)) a = 0 :=
      @giusti_2_14_cube_zero_oscillation R n root W NW hNW hSep hComplete a.
    have hqN : q != 0 by rewrite gt_eqF.
    have eSum : (\sum_(a <- F) m a * real_power
        (@giusti_jn_oscillation R n root W NW (fun _ => 0) (y (fun _ => 0)) a / m a) q) = 0.
      by apply: big1=> a _; rewrite e mul0r (@real_power_zero_base R q hqN) mulr0.
    by rewrite eSum; exact: real_power_nonnegative.
  have hv := @giusti_2_14_measurable_length_from_power R X mu hMu (fun x => NV (v x)) q b0
    hq0 (fun x => real_seminorm_nonnegative hNV.1 (v x)) hb0.
  exact: (@giusti_2_14_uniform_cube_moment_ae R n root X V W NV NW hNV hNW hSep hComplete
    mu hMu hMuCount T s As Ainf hs hAs hAi hField hStrong hBMO v q b0 hsq hv
    (@hSplit v q b0 hV hsq hb0) hb0 F hF).
have hHigh := @giusti_2_14_high_weak_endpoint R n corner side hSide X V W NV NW hNW hSep hComplete
    mu hMu T hField q hq cQ hcQ hMom.
have eConstants : real_power A q^-1 * cQ = B * real_power As (s/q) * real_power Ainf ((q-s)/q).
  rewrite /cQ /giusti_2_14_cube_coefficient_ae /B
    (@real_power_product R 2 As (s/q) (@ler0n R 2) (ltW hAs)).
  ring.
rewrite eConstants in hHigh.
have hLow := @giusti_2_14_low_weak_endpoint R n corner side hSide X V W NV NW hNW hSep hComplete
  mu T hField s As hs (ltW hAs) hStrong.
have hQuasi a : 0 < a -> measure_almost_everywhere Leb
    [set x | NW (op u x) <= NW (op (giusti_marcinkiewicz_upper NV u a) x) +
                    NW (op (giusti_marcinkiewicz_lower NV u a) x)].
  move=> ha.
  pose up := giusti_marcinkiewicz_upper NV u a.
  pose lo := giusti_marcinkiewicz_lower NV u a.
  have e : measure_almost_everywhere Leb [set x : E | T u x=T up x+T lo x] := @hSplit u p b hAdm hsp hb a ha.
  have ey : y (T u) r = y (T up) r + y (T lo) r.
    rewrite (@giusti_2_14_cube_mean_almost_equal R n root W NW hNW hSep hComplete
      (T u) (fun x => T up x+T lo x) (hField u).1 (hField u).2 e r).
    exact: (@giusti_2_14_cube_integral_add R n root W NW hNW (T up) (T lo) r (hY up r) (hY lo r)).
  apply: (@measure_almost_everywhere_mono R E Leb hLeb _ _ _ e)=> x et.
  have ex : op u x = op up x+op lo x.
    rewrite /giusti_2_14_centered_operator /giusti_jn_centered /giusti_jn_vector_cutoff.
    case: (pselect (Q r x))=> hx; last by rewrite addr0.
    rewrite /giusti_jn_average ey scalerDr et !opprD.
    by rewrite addrACA.
  rewrite /= ex.
  exact: real_seminorm_triangle hNW.1 (op up x) (op lo x).
exact: (@giusti_2_14_interpolate_centered R X E V W NV NW hNV hNW mu Leb hMu hLeb
  hMuCount (euclidean_lebesgue_countably_measurable R n) op u s p q As Ainf B b hs hsp hpq hAs hAi
  giusti_2_14_cube_interpolation_base_positive_ae hU hO hQuasi hLow hHigh hb).
Qed.
End AdmissibleInputs.

Hypothesis hSplit : forall u k b, s < k -> IntV u k b -> forall a : R, 0 < a ->
  measure_almost_everywhere Leb [set x : E |
    T u x = T (giusti_marcinkiewicz_upper NV u a) x + T (giusti_marcinkiewicz_lower NV u a) x].

Theorem giusti_2_14_centered_cube_interpolation_ae u b : IntV u p b ->
  exists c : R, 0 <= c /\ IntW (op u) p c /\
    real_power c p^-1 <= giusti_2_14_cube_interpolation_constant_ae *
      real_power As (s/p) * real_power Ainf ((p-s)/p) * real_power b p^-1.
Proof.
move=> hb.
exact: (@giusti_2_14_centered_cube_interpolation_on_domain_ae
  (fun _ => True) (fun v h => False_ind _ (h Logic.I))
  (fun v k d _ => @hSplit v k d) u b Logic.I hb).
Qed.
End CubeInterpolation.
