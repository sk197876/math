(** Federer (1969), 5.2.8, p. 544, closing remark, in the case of the
    degree 1-m: if K is of class infinity on R^m \ {0} and essentially
    homogeneous of degree 1-m, and chi has compact support and satisfies
    a Hölder condition, then chi * K is of class 1. If spt chi is
    contained in B(0,r) and |x| < t, then (chi * K)(x) equals the
    truncated integral over B(0, r+t) of <chi(x-w), K(w)>. Hence the
    partial derivatives of chi * K agree near x with those of the
    truncated integral, which are continuous. Continuous partial
    derivatives imply class 1 by 3.1.1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses
  NormDifferentialUP NormClassOneUP NormRegularity NormBoundedBilinearUP
  NormedCurveDerivativeUP NormPartialDerivative RealPower
  EuclideanCoordinateMetric EuclideanLebesgueDimensions MetricClosedBalls
  TopologicalBorel EuclideanDistributionMeasureContext PartialFunctionBasic
  MeasureUP MeasurableFunctionUP MeasureIntegralUP SummableRealFunctionUP
  MeasureVectorIntegralUP LocallyIntegrableVectorFieldUP
  ContinuousCompactFieldIntegral EssentialHomogeneityUP
  EssentialKernelConvolutionUP EssentialKernelLocalIntegral
  EssentialKernelMeasurability EssentialKernelConvolutionContinuity
  BoundedKernelIntegral TruncatedKernelPartialLemmas KernelSphereVectorIntegral
  CoordinateClassSuccessor EssentialKernelHolderClassTruncated.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [essential_partial_derivative_local]: Federer 3.1.1,
    p. 211. The partial derivative D_i f(x) depends only on the values
    of f near x. *)
Lemma essential_partial_derivative_local (R : realType) m (Y : lmodType R)
    (NY : Y -> R) (f g : R_n R m -> Y) (x : R_n R m) (i : 'I_m) (d : R) (v : Y) :
  0 < d ->
  (forall y, inner_norm (@euclidean_inner_productP R m) (y - x) < d -> f y = g y) ->
  has_norm_partial_derivative NY g x i v -> has_norm_partial_derivative NY f x i v.
Proof.
move=> hd hfg hg e he.
have [d1 [hd1 h1]] := hg e he.
exists (Num.min d1 d); split; first by rewrite lt_min hd1 hd.
move=> h /andP [h0 hh].
have hh1 : `|h| < d1 by move: hh; rewrite lt_min=> /andP [].
have hhd : `|h| < d by move: hh; rewrite lt_min=> /andP [].
have hN := inner_norm_real_norm (@euclidean_inner_productP R m).
have hx : f x = g x.
  by apply: hfg; rewrite subrr (real_seminorm_zero hN.1).
have hxh : f (x + h *: (@coordinate_basis R m i)) =
    g (x + h *: (@coordinate_basis R m i)).
  apply: hfg.
  rewrite addrAC subrr add0r (real_seminorm_scale hN.1).
  by rewrite euclidean_coordinate_unit_norm mulr1.
rewrite /= hx hxh.
exact: h1 h (introT andP (conj h0 hh1)).
Qed.

Section EssentialKernelHolderClassOne.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Local Notation WT := (real_norm_metric_space hNW).
Local Notation cutoff L A := (fun w => if pselect (A w) then L w else 0).

(** Source for [essential_convolution_ball_local]: Federer 5.2.7,
    p. 542, and 5.2.8(2), p. 543. If chi vanishes outside B(0,r) and
    |x| < t, then <chi(x-w), K(w)> = 0 whenever |w| > r + t. Hence
    (chi * K)(x) equals the integral over B(0, r+t). *)
Lemma essential_convolution_ball_local (f : X -> U) (L : X -> V) (q g : X -> W)
    (r t : R) (x : X) :
  (forall z, r < N z -> f z = 0) -> N x < t ->
  is_bilinear_kernel_convolution hNW B f L q ->
  is_bilinear_kernel_convolution hNW B f (cutoff L (ball (r + t))) g ->
  q x = g x.
Proof.
move=> hOff hx hq hg.
have hEq : (fun w => (B (f (x - w)) (L w) : WT)) =
    (fun w => (B (f (x - w)) (cutoff L (ball (r + t)) w) : WT)).
  apply: funext=> w; case: (pselect (ball (r + t) w))=> hw //.
  have hFar : r + t < N w.
    rewrite ltNge; apply/negP=> hle; apply: hw.
    by change (N (0 - w) <= r + t); rewrite sub0r (real_seminorm_negate hN.1).
  have hTri := real_seminorm_triangle hN.1 (w - x) x.
  rewrite subrK (real_seminorm_subtract hN.1 w x) in hTri.
  have hOut : r < N (x - w).
    move: hFar hTri hx; move: (N w) (N (x - w)) (N x)=> a b c; lra.
  by rewrite (hOff _ hOut) !(bil0l hB).
have hqx := hq x.
rewrite hEq in hqx.
exact: (measure_vector_integral_unique hqx (hg x)).
Qed.

(** Source for [essential_kernel_holder_class_one]: Federer 5.2.8,
    p. 544, closing remark, in the case p = 1. Let K be of class
    infinity on R^m \ {0} and essentially homogeneous of degree 1-m,
    and let chi be bounded, vanish outside B(0,r) and satisfy
    h_delta(chi) <= beta with 0 < delta < 1. Then chi * K is of
    class 1. *)
Theorem essential_kernel_holder_class_one (f : X -> U) (L : X -> V) (q : X -> W)
    (r M beta delta : R) :
  (0 < m)%N -> 0 <= r -> 0 < delta < 1 ->
  norm_class_all_orders hN hNV punctured L ->
  is_essentially_homogeneous_kernel N (1 - m%:R) L ->
  (forall z, NU (f z) <= M) -> (forall z, r < N z -> f z = 0) -> 0 <= beta ->
  (forall z z', NU (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNU) ->
  is_complete_metric_space WT ->
  is_bilinear_kernel_convolution hNW B f L q ->
  norm_class hN hNW setT q 1%N.
Proof.
move=> hm0 hr hDelta01 hK hHom hM hOff hBeta hHolder hSU hSV hSW hCU hCW hq.
have [hDelta _] := andP hDelta01.
have hM0 : 0 <= M := le_trans (real_seminorm_nonnegative hNU.1 (f 0)) (hM 0).
have hf0 : norm_class_zero N NU (fun _ => True) f :=
  kernel_sphere_holder_class_zero hDelta hBeta hHolder.
have hMeasF := (continuous_euclidean_field_measurable_normed hNU hf0).1.
have hK0 : norm_class_zero N NV punctured L :=
  (norm_class_zeroP hN hNV punctured L).1 (hK 0%N).
have hDeg : 0 < m%:R + (1 - m%:R) :> R by rewrite addrCA subrr addr0 ltr01.
have hLocal := essential_kernel_compact_norm_integral hNV hm0 hDeg hK0 hHom.
have hMeasL := essential_kernel_measurable hNV hK0.
have hBB : norm_bounded_bilinear NU NV NW B.
  split; first exact hB.
  exists 1; split; first exact ler01.
  by move=> u v; rewrite mul1r.
have hq0 := essential_kernel_convolution_continuous hNU hm0 hM0 hM hOff hBB
  hSV hSW hK0 hLocal hq.
(* the truncated integrals over the balls B(0,rho) *)
have hBalls rho := @euclidean_distribution_measure_borel R m (ball rho)
  (closed_borel_set (@metric_closed_ball_closed R T 0 rho)).
have hBallConv rho : exists g,
    is_bilinear_kernel_convolution hNW B f (cutoff L (ball rho)) g.
  have [alpha hAlpha] := truncated_ball_norm_integral rho hLocal.
  pose F w := if pselect (N (w - 0) <= rho) then NV (L w) else 0.
  have hCutNorm w : NV (cutoff L (ball rho) w) <= F w.
    rewrite /F; case: (pselect (ball rho w))=> hw.
    - have hBall : N (0 - w) <= rho := hw.
      rewrite sub0r (real_seminorm_negate hN.1) in hBall.
      case: (pselect (N (w - 0) <= rho))=> hin; first exact: lexx.
      by exfalso; apply: hin; rewrite subr0.
    - rewrite (real_seminorm_zero hNV.1).
      case: (pselect (N (w - 0) <= rho))=> hin //.
      exact: real_seminorm_nonnegative hNV.1 _.
  have [g [hg _]] := bounded_kernel_convolution_exists hB hPair hCutNorm hAlpha
    hM0 hM (hBalls rho) hMeasF hMeasL hSU hSV hSW hCW.
  by exists g.
(* the partial derivatives in each coordinate direction *)
have hField (i : 'I_m) : exists P : X -> W, norm_class_zero N NW setT P /\
    forall x, has_norm_partial_derivative NW q x i (P x).
  have hTr (rho : R) : exists gP : (X -> W) * (X -> W), 0 < rho ->
      is_bilinear_kernel_convolution hNW B f (cutoff L (ball rho)) gP.1 /\
      norm_class_zero N NW setT gP.2 /\
      forall x, has_norm_partial_derivative NW gP.1 x i (gP.2 x).
    case: (ltrP 0 rho)=> hRho; last by exists (q, q).
    have [g hg] := hBallConv rho.
    have [P [hP hPg]] := essential_truncated_partial_continuous hB hPair
      i hm0 hRho hDelta01 hK hHom hM hBeta hHolder hSU hSV hSW hCU hCW hg.
    by exists (g, P).
  have [Gf hGf] := choice hTr.
  have hRad (s : R) : 0 < s -> 0 < r + s by move=> hs; lra.
  have hNear (y : X) (s : R) : N y < s -> forall z, N (z - y) < s - N y ->
      q z = (Gf (r + s)).1 z.
    move=> hy z hz.
    have hs : 0 < s := le_lt_trans (real_seminorm_nonnegative hN.1 y) hy.
    have [hg _] := hGf (r + s) (hRad s hs).
    apply: (essential_convolution_ball_local hOff _ hq hg).
    have hTri := real_seminorm_triangle hN.1 (z - y) y.
    rewrite subrK in hTri.
    move: hTri hz; move: (N z) (N (z - y)) (N y)=> a b c; lra.
  have hPartial (y : X) (s : R) : N y < s ->
      has_norm_partial_derivative NW q y i ((Gf (r + s)).2 y).
    move=> hy.
    have hs : 0 < s := le_lt_trans (real_seminorm_nonnegative hN.1 y) hy.
    have [_ [_ hD]] := hGf (r + s) (hRad s hs).
    have hsy : 0 < s - N y by rewrite subr_gt0.
    exact: (essential_partial_derivative_local hsy (hNear y s hy) (hD y)).
  pose P (x : X) := (Gf (r + (N x + 1))).2 x.
  have hP x : has_norm_partial_derivative NW q x i (P x).
    by apply: hPartial; rewrite ltrDl ltr01.
  exists P; split; last exact hP.
  move=> a _; split; first by exists 1; split.
  move=> e he.
  have hs : 0 < N a + 1.
    have hNa := real_seminorm_nonnegative hN.1 a.
    move: hNa; move: (N a)=> u hu; lra.
  have [_ [hC _]] := hGf (r + (N a + 1)) (hRad _ hs).
  have [d [hd hdb]] := (hC a Logic.I).2 e he.
  have hAgree y : N y < N a + 1 -> P y = (Gf (r + (N a + 1))).2 y.
    move=> hy.
    exact: (norm_partial_derivative_unique hNW (hP y) (hPartial y _ hy)).
  exists (Num.min d (1 / 2)); split.
    by rewrite lt_min hd divr_gt0 // ?ltr01 // ltr0n.
  move=> h _ hh.
  have hhd : N h < d by move: hh; rewrite lt_min=> /andP [].
  have hh2 : N h < 1 / 2 by move: hh; rewrite lt_min=> /andP [].
  have hya : N (a + h) < N a + 1.
    have hTri := real_seminorm_triangle hN.1 a h.
    move: hTri hh2; move: (N (a + h)) (N a) (N h)=> u v w; lra.
  have haa : N a < N a + 1 by rewrite ltrDl ltr01.
  rewrite (hAgree _ hya) (hAgree _ haa).
  exact: hdb h Logic.I hhd.
have [p hp] := choice hField.
have hClass i : norm_class hN hNW (fun _ => True) (p i) 0%N.
  exact: (norm_class_zeroP hN hNW _ (p i)).2 (hp i).1.
exact: (norm_class_successor_coordinate_fields hq0 (fun a i => (hp i).2 a) hClass).
Qed.
End EssentialKernelHolderClassOne.
