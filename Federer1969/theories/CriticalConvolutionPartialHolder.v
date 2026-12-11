(** Federer (1969), 5.2.8(5), p. 543, and the closing remark of 5.2.8,
    p. 544, as applied in 5.2.13, p. 551: Hölder estimate for the
    partial derivatives of the convolution chi * K over all of R^m.
    Let K be of class infinity on R^m ~ {0} and positively homogeneous
    of degree 1-m, and let chi be bounded, vanish outside B(0,r) and
    satisfy h_delta(chi) <= beta with 0 < delta < 1. If |x| < t, then
    (chi * K)(y) equals the truncated integral g of 5.2.8(2) over
    B(0, r + t) for y near x. Hence D_i(chi * K) agrees with D_i g near
    x and x + h when t > |x| + |h|, and 5.2.8(5) gives
      |D_i(chi * K)(x + h) - D_i(chi * K)(x)|
        <= 2m [kappa_1 (1 + 1/delta) + kappa_2 (1-delta)^(-1) + kappa_0]
           beta |h|^delta,
    the bound being independent of the truncation radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates RealNormUP NormMetric CompleteMetricUP
  VectorDaniellHypotheses
  NormDifferentialUP NormClassOneUP NormRegularity NormBoundedBilinearUP
  NormPartialDerivative RealPower EuclideanLebesgueDimensions MetricClosedBalls
  PartialFunctionBasic MeasureUP MeasurableFunctionUP MeasureIntegralUP
  MeasureSubsetIntegral SummableRealFunctionUP HausdorffMeasure
  MeasureVectorIntegralUP EssentialHomogeneityUP EssentialKernelConvolutionUP
  CriticalKernelDerivative EssentialKernelHolderClassOne.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CriticalConvolutionPartialHolder.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Hypotheses (hSU : is_separable_normed_space hNU)
  (hSV : is_separable_normed_space hNV) (hSW : is_separable_normed_space hNW)
  (hCU : is_complete_metric_space (real_norm_metric_space hNU))
  (hCW : is_complete_metric_space (real_norm_metric_space hNW)).
Local Notation cutoff L A := (fun w => if pselect (A w) then L w else 0).

(** Source for [critical_convolution_partial_holder]: Federer 5.2.8(5),
    p. 543, with the closing remark of 5.2.8, p. 544, as applied in
    5.2.13, p. 551. For K of class infinity on R^m ~ {0}, positively
    homogeneous of degree 1-m, with the integrals kappa_0, kappa_1,
    kappa_2 of 5.2.8, and chi bounded, vanishing outside B(0,r), with
    h_delta(chi) <= beta and 0 < delta < 1, every partial derivative
    P = D_i(chi * K) of the convolution over R^m satisfies
      |P(x + h) - P(x)| <= 2m [kappa_1 (1 + 1/delta)
        + kappa_2 (1-delta)^(-1) + kappa_0] beta |h|^delta. *)
Theorem critical_convolution_partial_holder (K : X -> V)
    (Ki : 'I_m -> X -> V) (Kii : 'I_m -> 'I_m -> X -> V) (f : X -> U)
    (q : X -> W) (i : 'I_m) (P : X -> W)
    (r M beta delta kappa0 kappa1 kappa2 : R) :
  (0 < m)%N -> 0 <= r -> 0 < delta < 1 ->
  norm_class_all_orders hN hNV punctured K ->
  kernel_positively_homogeneous (1 - m%:R) K ->
  (forall (i : 'I_m) w, w != 0 ->
    has_norm_partial_derivative NV K w i (Ki i w)) ->
  (forall (i j : 'I_m) w, w != 0 ->
    has_norm_partial_derivative NV (Ki i) w j (Kii i j w)) ->
  is_measure_subset_integral H S
    (real_total_integrand (fun u => NV (K u))) kappa0%:E ->
  (forall (i : 'I_m) (c : R), is_measure_subset_integral H S
    (real_total_integrand (fun u => NV (Ki i u))) c%:E -> c <= kappa1) ->
  (forall (i j : 'I_m) (c : R), is_measure_subset_integral H S
    (real_total_integrand (fun u => NV (Kii i j u))) c%:E -> c <= kappa2) ->
  (forall z, NU (f z) <= M) -> (forall z, r < N z -> f z = 0) ->
  0 <= beta ->
  (forall z z', NU (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  is_bilinear_kernel_convolution hNW B f K q ->
  (forall x, has_norm_partial_derivative NW q x i (P x)) ->
  forall x h : X, NW (P (x + h) - P x) <=
    2 * m%:R * (kappa1 * (1 + delta^-1) + kappa2 * (1 - delta)^-1 + kappa0) *
      beta * real_power (N h) delta.
Proof.
move=> hm0 hr hDelta hK hHom hKi hKii hk0 hk1 hk2 hM hOff hBeta hHolder hq
  hP x h.
pose t := N x + N h + 1.
have ht : 0 < t.
  rewrite /t; apply: ltr_pwDr; first exact: ltr01.
  exact: addr_ge0 (real_seminorm_nonnegative hN.1 x)
    (real_seminorm_nonnegative hN.1 h).
have hRho : 0 < r + t by exact: ltr_pwDr ht hr.
have [g [Dg [hg [hDg [_ [_ hDgH]]]]]] :=
  critical_singular_derivative hB hPair hm0 hRho hDelta hK hHom hKi hKii
    hk0 hk1 hk2 hM hBeta hHolder hSU hSV hSW hCU hCW.
have hAt (y : X) : N y <= N x + N h -> P y = Dg i y.
  move=> hy.
  apply: (norm_partial_derivative_unique hNW (hP y)).
  apply: (essential_partial_derivative_local (f := q) (g := g) ltr01 _
    (hDg i y)).
  move=> z hz.
  apply: (essential_convolution_ball_local hB hOff _ hq hg).
  have hTz := real_seminorm_triangle hN.1 (z - y) y.
  rewrite subrK in hTz.
  by rewrite /t; move: hTz hz hy; lra.
have hx : N x <= N x + N h.
  by rewrite lerDl; exact: real_seminorm_nonnegative hN.1 h.
have hxh : N (x + h) <= N x + N h := real_seminorm_triangle hN.1 x h.
rewrite (hAt x hx) (hAt (x + h) hxh).
exact: hDgH.
Qed.
End CriticalConvolutionPartialHolder.
