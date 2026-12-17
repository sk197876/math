(** Federer (1969), 4.5.15, p. 511. The log-log height has finite
    integrals of every finite power q>=1, and its gradient has the
    original bounded integral of the critical power n. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanBallVolume LebesgueScalarMeasure
  MeasureUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  RealPower RealPowerContinuity RealExponentialUP RealExponentialSealed RealExponentialLaws
  EssentialKernelRadialPowerIntegral
  SubgraphCriticalLogProfile SubgraphCriticalProfileBounds SubgraphCriticalRadialBound
  SubgraphCriticalLogPrimitive SubgraphCriticalLogIntegral
  SubgraphCriticalRadialHeight SubgraphCriticalRadialIntegral SubgraphCriticalRadialMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalIntegrability.
Variables (R : realType) (j : nat).
Local Notation n := j.+2.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation alpha := (euclidean_unit_ball_volume R n).
Local Notation k := (@subgraph_critical_log_radius R).
Local Notation h := (@subgraph_critical_log_profile R).
Local Notation d := (@subgraph_critical_log_decay R).
Local Notation f := (@subgraph_critical_height R n).
Local Notation G := (@subgraph_critical_gradient R n).
Local Notation v := (fun r : R => if 0 < r < k then (d r)^+n else 0).

(** Source for [subgraph_critical_height_power_integral]: the finite
    L^q conclusion that precedes the example of Federer 4.5.15,
    p. 511. Here the exact height has the explicit majorant
    h(r)^q <= q^q/r on 0<r<k. Integrability of the positive radial
    power uses 3.2.13, p. 250, and 2.10.27, p. 191, through the
    radial power calculation also used in 5.2.7, p. 542. *)
Theorem subgraph_critical_height_power_integral (q : R) :
  1 <= q -> exists a : R, 0 <= a /\
    is_measure_integral Leb (real_total_integrand (fun x => real_power (f x) q)) a%:E.
Proof.
move=> hq1.
have hq := lt_le_trans ltr01 hq1.
have hk := (andP (@subgraph_critical_log_radius_range R)).1.
have hn : (0<n)%N := ltn0Sn j.+1.
have hn1 : 0 < n%:R+(-1 : R).
  change (0 < (n%:R : R)-1).
  by rewrite subr_gt0 ltr1n.
pose Q := @essential_kernel_ball_power_integrand R n (-1) k.
have hI := @essential_kernel_ball_power_integral R n (-1) k hn hn1 hk.
have hScaled := @real_total_integral_scale R X Leb hLeb Q _ (real_power q q) hI.
pose P x := real_power (f x) q.
have eP : P = (fun x => if 0 < N x < k then real_power (h (N x)) q else 0).
  apply: funext=> x; rewrite /P /f /subgraph_critical_height.
  by case: ifP=> // _; rewrite real_power_zero_base ?gt_eqF.
have hMeas : is_measure_measurable_function Leb (real_total_integrand P).
  rewrite eP; exact: subgraph_critical_height_power_measurable.
have hP0 x : 0 <= P x := real_power_nonnegative _ _.
have hBelow x : P x <= real_power q q * Q x.
  rewrite eP /Q /essential_kernel_ball_power_integrand.
  case: ifP=> [/andP [hr hrk]|_].
  - rewrite hr (ltW hrk) /= (@real_power_negative_exponent R (N x) 1 hr)
      (@real_power_one_exponent R (N x) (ltW hr)).
    exact: (@subgraph_critical_log_profile_power_bound R q (N x) hq
      (introT andP (conj hr hrk))).
  - apply: mulr_ge0; first exact: real_power_nonnegative.
    case: ifP=> // _; exact: real_power_nonnegative.
have [a [ha hAI]] := subgraph_critical_nonnegative_integral_comparison hLeb hMeas hP0 hBelow hScaled.
by exists a; split=> //; exact: (andP ha).1.
Qed.

(** Source for [subgraph_critical_gradient_power_integral]: the entire
    radial calculation in the display of Federer 4.5.15, p. 511.
    The value a is the one-dimensional radial integral, and the
    spatial integral has the factor n alpha(n). *)
Theorem subgraph_critical_gradient_power_integral :
  exists a : R, 0 <= a <= subgraph_critical_log_primitive j k /\
    is_measure_integral L (real_total_integrand (fun r => v r * r^+j.+1)) a%:E /\
    is_measure_integral Leb (real_total_integrand (fun x => (N (G x))^+n))
      (n%:R*alpha*a)%:E.
Proof.
have hV0 r : 0 <= v r.
  case: ifP=> // /andP [hr _].
  by rewrite exprn_ge0 ?ltW ?subgraph_critical_log_decay_positive.
have hA r : 0 <= v r * r^+j.+1.
  case hR : (0 < r < k); last by rewrite mul0r.
  have hD := hV0 r; rewrite hR in hD.
  exact: (mulr_ge0 hD (exprn_ge0 j.+1 (ltW (andP hR).1))).
have hCut : (fun r => v r * r^+j.+1) =
    (fun r => if 0 < r < k then (d r)^+n * r^+j.+1 else 0).
  by apply: funext=> r; case: ifP=> // _; rewrite mul0r.
have hM : is_measure_measurable_function L (real_total_integrand (fun r => v r * r^+j.+1)).
  rewrite hCut; exact: subgraph_critical_weighted_decay_measurable.
have hI := @subgraph_critical_log_majorant_integral R j.
have hBelow r : v r * r^+j.+1 <= subgraph_critical_log_majorant j r.
  rewrite /subgraph_critical_log_majorant; case hR : (0 < r < k).
  - have [hr hk] := andP hR.
    rewrite hr (ltW hk) /= /subgraph_critical_log_majorant_core
      [(d r)^+n * r^+j.+1]mulrC.
    exact: (@subgraph_critical_radial_gradient_bound R j.+1 r hr hk).2.
  - rewrite mul0r; case: ifP=> // /andP [hr hk].
    have hr1 := le_lt_trans hk (andP (@subgraph_critical_log_radius_range R)).2.
    have hLog : 0 < - RealExponential.logarithm r.
      by rewrite oppr_gt0 -(@real_logarithm_one R) ltNge
        (real_logarithm_order ltr01 hr) -ltNge.
    have hR0 : 0 <= r^-1 by rewrite invr_ge0; exact: ltW hr.
    have hL0 : 0 <= (- RealExponential.logarithm r)^-1 by rewrite invr_ge0; exact: ltW hLog.
    exact: (mulr_ge0 hR0 (exprn_ge0 n hL0)).
have [a [ha hAint]] := subgraph_critical_nonnegative_integral_comparison
  (lebesgue_scalar_is_measure R) hM hA hBelow hI.
have hMeas := @subgraph_critical_decay_power_measurable R n n.
have hZero r : r <= 0 -> v r = 0 by move=> hr; rewrite ltNge hr.
have hInat : (n-1)%N = j.+1 by rewrite subn1.
have hExact : is_measure_integral L (real_total_integrand
    (fun r => v r * r^+(n-1))) a%:E by rewrite hInat.
have hV := @subgraph_critical_radial_integral R n v hV0 a
  (ltn0Sn j.+1) hMeas hZero hExact.
have eNorm : (fun x => (N (G x))^+n) = (fun x => v (N x)).
  apply: funext=> x; rewrite subgraph_critical_gradient_norm.
  by case: ifP=> // _; rewrite exprS mul0r.
exists a; split=> //; split=> //.
by rewrite eNorm.
Qed.
End SubgraphCriticalIntegrability.
