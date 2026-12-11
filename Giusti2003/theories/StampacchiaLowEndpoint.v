(** Giusti (2003), Theorem 2.14, p. 67.
    The strong L^s bound of the centred operator implies the lower
    weak endpoint with constant twice the original strong bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP MeasureIntegralComparison
  RealTotalCharacteristicBounds LatticeL1ApproximationLaws RealNormUP NormMetric
  CompleteMetricUP VectorDaniellHypotheses MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP RealPower RealPowerContinuity.
From Giusti2003 Require Import CalderonZygmundCubes JohnNirenbergCubes
  JohnNirenbergMeanField MarcinkiewiczOperatorBounds StampacchiaStrongEndpoint.
From Giusti2003 Require Import StampacchiaCubeMeans StampacchiaHighEndpoint StampacchiaLocalCentering.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LowEndpoint.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variables (corner : R_n R n) (side : R).
Hypothesis hSide : 0 < side.
Local Notation root := (giusti_calderon_zygmund_domain corner side).
Local Notation r := (@giusti_2_14_root_cube R n corner side hSide).
Variables (X : choiceType) (V W : lmodType R).
Variables (NV : V -> R) (NW : W -> R).
Hypothesis hNW : is_real_norm NW.
Hypotheses (hSep : is_separable_normed_space hNW)
  (hComplete : is_complete_metric_space (real_norm_metric_space hNW)).
Variable mu : set X -> \bar R.
Variable T : (X -> V) -> E -> W.
Local Notation y := (@giusti_2_14_cube_integral R n root W NW hNW).
Local Notation op := (@giusti_2_14_centered_operator R n corner side hSide X V W NW hNW T).
Local Notation IntV u q b := (is_measure_integral mu
  (real_total_integrand (fun x => real_power (NV (u x)) q)) b%:E).
Local Notation IntW f q b := (is_measure_integral Leb
  (real_total_integrand (fun x => real_power (NW (f x)) q)) b%:E).
Hypothesis hField : forall u, is_measure_measurable_function Leb
  (partial_function_total (T u : E -> real_norm_metric_space hNW)) /\
  is_measure_summable Leb (real_total_integrand (fun x => NW (T u x))).
Variables (s As : R).
Hypotheses (hs : 1 < s) (hAs : 0 <= As).
Hypothesis hBound : forall u b, IntV u s b ->
  exists l : R, IntW (T u) s l /\ l <= real_power As s * b.

Theorem giusti_2_14_centered_strong_endpoint v b : IntV v s b ->
  exists c : R, IntW (op v) s c /\ c <= real_power (2*As) s * b.
Proof.
move=> hb.
have [l [hL hLB]] := @hBound v b hb.
have hL0 : 0 <= l.
  have h := @measure_integral_monotone R E Leb hLeb _ _ 0%E l%:E (real_total_zero_integral hLeb) hL
    (@real_total_pointwise_order_almost R E Leb hLeb _ _ (fun x => real_power_nonnegative _ _)).
  by move: h; rewrite lee_fin.
have hY := @giusti_2_14_cube_integral_summable R n root W NW hNW hSep hComplete
  (T v) (hField v).1 (hField v).2 r.
have m0 := @giusti_jn_cube_mass_positive R n root r.
have [hMeas hMass] := @giusti_jn_cube_measure R n root r.
have [c [hc0 [hI hC]]] := @giusti_2_14_local_centered_strong_bound R E W NW hNW hSep
  Leb hLeb root hMeas (T v) _ s l (y (T v) r) m0 hMass hs (hField v).1 (hField v).2 hY hL.
exists c; split; first exact: hI.
have hs0 : 0 < s := lt_trans ltr01 hs.
have hPow := @real_power_monotone R _ _ s (real_power_nonnegative c s^-1) hC hs0.
rewrite (@real_power_product R 2 _ s (@ler0n R 2) (real_power_nonnegative _ _))
  !real_power_inverse_power // in hPow.
apply: le_trans hPow _.
rewrite (@real_power_product R 2 As s (@ler0n R 2) hAs) -mulrA.
exact: (@ler_wpM2l R (real_power 2 s) (real_power_nonnegative _ _) _ _ hLB).
Qed.

Theorem giusti_2_14_low_weak_endpoint :
  @giusti_marcinkiewicz_weak_endpoint R X E V W NV NW mu Leb op s (2*As).
Proof.
move=> v t b ht hb.
have [c [hI hC]] := giusti_2_14_centered_strong_endpoint hb.
exact: (@giusti_2_14_strong_to_weak R E Leb hLeb (fun x => NW (op v x))
  s t b c (2*As) (lt_trans ltr01 hs) ht hI hC).
Qed.
End LowEndpoint.
