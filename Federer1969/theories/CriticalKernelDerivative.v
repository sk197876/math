(** Federer (1969), 5.2.8(5), p. 543, with the proof on p. 544: if
    lambda = 1-m and i in {1,...,m}, then
      D_i g(x) = int_{B(0,rho)} <chi(x-w) - chi(x), D_i K(w)> dL^m w
        - int_{S^(m-1)} <chi(x - rho u) - chi(x), u_i K(u)> dH^(m-1) u,
      |D_i g(x)| <= (kappa_1/delta + kappa_0) beta rho^delta and
      h_delta(D_i g) <= 2m [kappa_1 (1 + 1/delta) + kappa_2 (1-delta)^(-1)
        + kappa_0] beta.
    The proof uses 5.2.8(1) with y = chi(x), where m-1+lambda = 0, and
    applies 5.2.8(2) to K and 5.2.8(3) to D_i K, with K, lambda,
    kappa_0, kappa_1 replaced by D_i K, -m, kappa_1, kappa_2; D_i g_eps
    converges uniformly to D_i g as eps approaches 0 (see 5.2.2). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates
  FiniteNormMetricPolish HomSpaceTopology HomSpaceNormTopology
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses NormDifferentialUP
  NormClassOneUP NormRegularity NormedCurveDerivativeUP NormPartialDerivative
  RealPower HolderPowerCutoff EuclideanLebesgueDimensions
  MetricClosedBalls PartialFunctionBasic MeasureUP MeasurableFunctionUP
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP HausdorffMeasure
  MeasureVectorIntegralUP ContinuousRealFunctional
  EssentialHomogeneityUP EssentialKernelConvolutionUP
  EssentialKernelOperatorConvolution EssentialKernelSphereProfileIntegral
  HomogeneousAnnulusPolar KernelSphereVectorIntegral
  KernelDerivativeMeanZeroHomogeneity KernelDerivativeMeanZeroFunctional
  KernelDerivativeMeanZero HomogeneousTruncatedConvolution
  TruncatedKernelPartialScaled PartialDerivativeUniformLimit MeanZeroKernelFinal
  CriticalKernelDerivativeSmooth CriticalKernelDerivativeSphere.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CriticalKernelDerivative.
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
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Local Notation WT := (real_norm_metric_space hNW).
Local Notation cutoff L A := (fun w => if pselect (A w) then L w else 0).

(** Source for [critical_singular_derivative]: Federer 5.2.8(5),
    p. 543, with the proof on p. 544. Let K be of class infinity on
    R^m \ {0}, positively homogeneous of degree lambda = 1-m, with
    partial derivatives D_i K = Ki i and D_j D_i K = Kii i j, and let
    chi be bounded and Hölder continuous with exponent 0 < delta < 1
    and constant beta. Let kappa_0 be the H^(m-1) integral of |K| over
    S^(m-1), kappa_1 a bound of the integrals of |D_i K| and kappa_2 a
    bound of the integrals of |D_j D_i K| over S^(m-1); Federer's
    kappa_1 and kappa_2, the integrals of ||DK|| and ||D^2 K||, are
    such bounds. Then the singular integral g, the integral over
    B(0,rho) of <chi(x-w), K(w)> as in 5.2.8(2), has partial
    derivatives D_i g with
      D_i g(x) = int_{B(0,rho)} <chi(x-w) - chi(x), D_i K(w)> dL^m w
        - int_{S^(m-1)} <chi(x - rho u) - chi(x), u_i K(u)> dH^(m-1) u,
      |D_i g(x)| <= (kappa_1/delta + kappa_0) beta rho^delta and
      |D_i g(x+h) - D_i g(x)| <= 2m [kappa_1 (1 + 1/delta)
        + kappa_2 (1-delta)^(-1) + kappa_0] beta |h|^delta. *)
Theorem critical_singular_derivative (K : X -> V) (Ki : 'I_m -> X -> V)
    (Kii : 'I_m -> 'I_m -> X -> V) (f : X -> U)
    (M beta delta rho kappa0 kappa1 kappa2 : R) :
  (0 < m)%N -> 0 < rho -> 0 < delta < 1 ->
  norm_class_all_orders hN hNV punctured K ->
  kernel_positively_homogeneous (1 - m%:R) K ->
  (forall (i : 'I_m) w, w != 0 -> has_norm_partial_derivative NV K w i (Ki i w)) ->
  (forall (i j : 'I_m) w, w != 0 ->
    has_norm_partial_derivative NV (Ki i) w j (Kii i j w)) ->
  is_measure_subset_integral H S (real_total_integrand (fun u => NV (K u))) kappa0%:E ->
  (forall (i : 'I_m) (c : R), is_measure_subset_integral H S
    (real_total_integrand (fun u => NV (Ki i u))) c%:E -> c <= kappa1) ->
  (forall (i j : 'I_m) (c : R), is_measure_subset_integral H S
    (real_total_integrand (fun u => NV (Kii i j u))) c%:E -> c <= kappa2) ->
  (forall z, NU (f z) <= M) ->
  0 <= beta ->
  (forall z z', NU (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNU) ->
  is_complete_metric_space WT ->
  exists (g : X -> W) (Dg : 'I_m -> X -> W),
    is_bilinear_kernel_convolution hNW B f (cutoff K (ball rho)) g /\
    (forall (i : 'I_m) (x : X), has_norm_partial_derivative NW g x i (Dg i x)) /\
    (forall (i : 'I_m) (x : X), exists A Zrho : W,
      is_measure_vector_integral mu (partial_function_total (fun w =>
        (B (f (x-w) - f x) (cutoff (Ki i) (ball rho) w) : WT))) A /\
      is_measure_vector_integral H (partial_function_total (fun u : X =>
        ((if pselect (S u) then u i *: B (f (x - rho *: u) - f x) (K u) else 0 : W)
          : WT))) Zrho /\
      Dg i x = A - Zrho) /\
    (forall (i : 'I_m) (x : X),
      NW (Dg i x) <= (kappa1 / delta + kappa0) * beta * real_power rho delta) /\
    (forall (i : 'I_m) (x h : X), NW (Dg i (x + h) - Dg i x) <=
      2 * m%:R * (kappa1 * (1 + delta^-1) + kappa2 * (1 - delta)^-1 + kappa0) *
        beta * real_power (N h) delta).
Proof.
move=> hm0 hRho hDelta01 hK hHom hKi hKii hk0 hk1 hk2 hM hBeta hHolder.
move=> hSU hSV hSW hCU hCW.
have hM0 : 0 <= M := le_trans (real_seminorm_nonnegative hNU.1 (f 0)) (hM 0).
have hDelta : 0 < delta by case/andP: hDelta01.
have hDelta1 : delta < 1 by case/andP: hDelta01.
have hK0 : norm_class_zero N NV punctured K :=
  (norm_class_zeroP hN hNV punctured K).1 (hK 0%N).
have hk0N : 0 <= kappa0 := sphere_norm_integral_nonnegative hNV hk0.
have hDeg : 0 < m%:R + (1 - m%:R) :> R by lra.
have hs0 : (m-1)%N%:R + (1 - m%:R) = 0 :> R.
  by rewrite natrB // addrA subrK subrr.
have h2m : (2 : R) <= 2 * m%:R.
  by rewrite -[X in X <= _]mulr1 ler_wpM2l // ler1n.
have hSP : S `<=` punctured.
  move=> u hu; rewrite -(@real_norm_positive R X N hN.1 hN.2).
  by rewrite (_ : N u = 1) ?ltr01.
(* 5.2.8(2) for K, of degree 1-m > -m *)
have [gamma [g [ge [_ [hg [hge [_ [_ hgConv]]]]]]]] :=
  @homogeneous_truncated_kernel_convolution R m U V W NU NV NW hNU hNV hNW
    B hB hPair f K (1 - m%:R) rho delta M beta hm0 hDeg hRho hDelta01 hK0 hHom
    hM0 hM hBeta hHolder hSU hSV hSW hCW.
have hPoint : forall x tolerance, 0 < tolerance -> exists d, 0 < d /\
    forall e, 0 < e <= d -> NW (ge e x - g x) < tolerance.
  move=> x tolerance hTol; have [d [hd0 [_ hb]]] := hgConv tolerance hTol.
  by exists d; split=> // e he; exact: hb e he x.
have hDir : forall i : 'I_m, exists D : X -> W,
    (forall x : X, has_norm_partial_derivative NW g x i (D x)) /\
    (forall x : X, exists A Zrho : W,
      is_measure_vector_integral mu (partial_function_total (fun w =>
        (B (f (x-w) - f x) (cutoff (Ki i) (ball rho) w) : WT))) A /\
      is_measure_vector_integral H (partial_function_total (fun u : X =>
        ((if pselect (S u) then u i *: B (f (x - rho *: u) - f x) (K u) else 0 : W)
          : WT))) Zrho /\
      D x = A - Zrho) /\
    (forall x : X,
      NW (D x) <= (kappa1 / delta + kappa0) * beta * real_power rho delta) /\
    (forall x h : X, NW (D (x + h) - D x) <=
      2 * m%:R * (kappa1 * (1 + delta^-1) + kappa2 * (1 - delta)^-1 + kappa0) *
        beta * real_power (N h) delta).
  move=> i.
  (* 5.2.8(3) with K, lambda, kappa_0, kappa_1 replaced by D_i K, -m, c, kappa_2 *)
  have hKiA : norm_class_all_orders hN hNV punctured (Ki i) :=
    critical_kernel_partial_smooth hK (hKi i).
  have hKiHom : kernel_positively_homogeneous (- m%:R) (Ki i).
    have h := kernel_partial_derivative_homogeneous hNV hHom (hKi i).
    have hE : 1 - m%:R - 1 = - m%:R :> R by rewrite addrAC subrr add0r.
    by rewrite hE in h.
  have hKiMean : forall a : {linear V -> R^o}, is_continuous_real_functional hNV a ->
      is_measure_subset_integral H S
        (real_total_integrand (fun u => a (Ki i u))) 0%:E.
    move=> a ha.
    exact: (@kernel_derivative_functional_mean_zero R V NV hNV m i K (Ki i) a
      hm0 hK (hKi i) hHom ha).
  have hKi0 := kernel_partial_derivative_smooth_class_zero hK (hKi i).
  have [c hc] := kernel_sphere_profile_integral hNV hm0 hSP hKi0.
  have hc1 : c <= kappa1 := hk1 i c hc.
  have hc0 : 0 <= c := sphere_norm_integral_nonnegative hNV hc.
  have [G [ge' [_ [hge' [hG [hGB [hGconv hGH]]]]]]] :=
    @mean_zero_smooth_kernel_convolution R m U V W NU NV NW hNU hNV hNW B hB hPair
      f (Ki i) (Kii i) delta beta M c kappa2 rho hm0 hRho hDelta01 hKiA hKiHom
      hKiMean (hKii i) hc (hk2 i) hM0 hM hBeta hHolder hSU hSV hSW hCU hCW.
  (* the unit-sphere integrals of <chi(x - r u) - chi(x), u_i K(u)> *)
  have hZex : forall p : R * X, exists z : W, 0 < p.1 ->
      is_measure_vector_integral H (partial_function_total (fun u : X =>
        ((if pselect (S u) then u i *: B (f (p.2 - p.1 *: u) - f p.2) (K u)
          else 0 : W) : WT))) z /\
      NW z <= beta * real_power p.1 delta * kappa0.
    move=> [r x]; case: (pselect (0 < r))=> hr; last first.
      by exists 0=> /= hr'; exfalso; exact: hr hr'.
    have [z hz] := @critical_sphere_term R m U V W NU NV NW hNU hNV hNW B hB hPair
      f K i x r delta beta kappa0 hr hDelta hBeta hHolder hK0 hk0 hSW hCW.
    by exists z.
  have [Zf hZf] := choice hZex.
  pose Zs (r : R) (x : X) := Zf (r, x).
  have hZs (r : R) (x : X) : 0 < r ->
      is_measure_vector_integral H (partial_function_total (fun u : X =>
        ((if pselect (S u) then u i *: B (f (x - r *: u) - f x) (K u)
          else 0 : W) : WT))) (Zs r x) /\
      NW (Zs r x) <= beta * real_power r delta * kappa0 := hZf (r, x).
  (* D_i g_eps by 5.2.8(1) with y = chi(x) *)
  pose qe (e : R) (x : X) := ge' e x - Zs rho x + Zs e x.
  pose D (x : X) := G x - Zs rho x.
  have hd : 0 < rho / 2 by rewrite divr_gt0.
  have hDer : forall e, 0 < e <= rho / 2 -> forall x,
      has_norm_partial_derivative NW (ge e) x i (qe e x).
    move=> e /andP [he heh] x.
    have heR : e < rho by lra.
    have heR' : 0 <= e <= rho by apply/andP; split; lra.
    have heR'' : 0 < e <= rho by apply/andP; split; lra.
    have [A' [Zr' [Ze' [hA' [hZr' [hZe' hDv]]]]]] :=
      @truncated_kernel_partial_scaled R m U V W NU NV NW hNU hNV hNW B hB hPair
        i K (Ki i) f (ge e) (1 - m%:R) M beta delta e rho x (f x) hm0 he heR hK
        hHom (hKi i) hM hDelta hBeta hHolder hSU hSV hSW hCU hCW (hge e heR').
    have hAE : A' = ge' e x := measure_vector_integral_unique hA' (hge' e heR'' x).
    have hZrE : Zr' = Zs rho x :=
      measure_vector_integral_unique hZr' (hZs rho x hRho).1.
    have hZeE : Ze' = Zs e x := measure_vector_integral_unique hZe' (hZs e x he).1.
    rewrite hs0 !real_power_zero_exponent !scale1r hAE hZrE hZeE in hDv.
    exact: hDv.
  have hUnif : forall tolerance, 0 < tolerance -> exists d, 0 < d /\
      forall e, 0 < e <= d -> forall x, NW (qe e x - D x) < tolerance.
    move=> tolerance hTol.
    have hC1 : 0 <= beta * c / delta by rewrite divr_ge0 ?mulr_ge0 // ltW.
    have hC2 : 0 <= beta * kappa0 by rewrite mulr_ge0.
    have hC : 0 < beta * c / delta + beta * kappa0 + 1 by lra.
    have hTol2 : 0 < tolerance / 2 by rewrite divr_gt0.
    have [d2 [hd2 hb2]] := @holder_positive_power_cutoff R
      (beta * c / delta + beta * kappa0 + 1) delta (tolerance / 2) hC hDelta hTol2.
    exists (Num.min (rho / 2) d2); split; first by rewrite lt_min hd hd2.
    move=> e /andP [he hed] x.
    have hedr : e <= rho / 2 by move: hed; rewrite le_min=> /andP [].
    have hed2 : e <= d2 by move: hed; rewrite le_min=> /andP [].
    have heR'' : 0 < e <= rho by apply/andP; split; lra.
    have hA := hGconv e x heR''.
    have hZ := (hZs e x he).2.
    have hP := hb2 e (ltW he) hed2.
    have hp0 := real_power_nonnegative e delta.
    have hDiff : qe e x - D x = (ge' e x - G x) + Zs e x.
      by rewrite /qe /D addrAC opprB addrA subrK.
    rewrite hDiff.
    apply: le_lt_trans (real_seminorm_triangle hNW.1 _ _) _.
    have hT2 : tolerance / 2 + tolerance / 2 = tolerance by rewrite -splitr.
    move: hA hZ hP hp0 hT2 hTol; clear.
    move: (NW (ge' e x - G x)) (NW (Zs e x)) (real_power e delta)=> a b p.
    move=> h1 h2 h3 h4 h5 h6; lra.
  have hLim := @partial_derivative_parametric_uniform_limit R m W NW hNW
    (rho / 2) ge qe g D i hd hDer hPoint hUnif.
  exists D; split; first exact: hLim.
  split.
    move=> x; exists (G x), (Zs rho x); split; first exact: hG x.
    by split; first exact: (hZs rho x hRho).1.
  split.
    move=> x; rewrite /D.
    apply: le_trans (real_seminorm_triangle hNW.1 _ _) _.
    rewrite (real_seminorm_negate hNW.1).
    have hGx := hGB x.
    have hZx := (hZs rho x hRho).2.
    have hp0 := real_power_nonnegative rho delta.
    have hX : 0 <= (kappa1 - c) * (beta * real_power rho delta * delta^-1).
      by rewrite mulr_ge0 ?subr_ge0 // !mulr_ge0 // invr_ge0 ltW.
    move: hGx hZx hX; clear.
    move: (NW (G x)) (NW (Zs rho x)) (real_power rho delta) (delta^-1)=> a b p t.
    move=> h1 h2 h3; lra.
  move=> x h.
  have hZH := @critical_sphere_term_holder R m U V W NU NV NW hNU hNV hNW B hB hPair
    f K i (Zs rho) rho delta beta kappa0 hDelta hBeta hHolder hK0 hk0 hSW hCW
    (fun x => (hZs rho x hRho).1) x h.
  have hGx := hGH x h.
  have hDiff : D (x + h) - D x = (G (x + h) - G x) - (Zs rho (x + h) - Zs rho x).
    by rewrite /D critical_sphere_rearrange.
  rewrite hDiff.
  apply: le_trans (real_seminorm_triangle hNW.1 _ _) _.
  rewrite (real_seminorm_negate hNW.1).
  have hp0 := real_power_nonnegative (N h) delta.
  have ht : 0 <= 1 + delta^-1 by rewrite addr_ge0 // invr_ge0 ltW.
  have hu : 0 <= (1 - delta)^-1 by rewrite invr_ge0 subr_ge0 ltW.
  have hb1 : 0 <= 2 * m%:R * ((kappa1 - c) * (1 + delta^-1)) *
      (beta * real_power (N h) delta).
    by rewrite !mulr_ge0 ?ler0n // subr_ge0.
  have hb2 : 0 <= (2 * m%:R - 2) * kappa0 * (beta * real_power (N h) delta).
    by rewrite !mulr_ge0 // subr_ge0.
  move: hGx hZH hb1 hb2; clear.
  move: (NW (G (x + h) - G x)) (NW (Zs rho (x + h) - Zs rho x))
    (real_power (N h) delta) (1 + delta^-1) ((1 - delta)^-1) (2 * m%:R : R).
  move=> a b p t u w h1 h2 h3 h4; lra.
have [Dg hDg] := choice hDir.
exists g, Dg; split; first exact: hg.
split; first by move=> i x; exact: (hDg i).1 x.
split; first by move=> i x; exact: (hDg i).2.1 x.
split; first by move=> i x; exact: (hDg i).2.2.1 x.
by move=> i x h; exact: (hDg i).2.2.2 x h.
Qed.
End CriticalKernelDerivative.

Section CriticalKernelDerivativeOperator.
Variable R : realType.
Variables m q : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R q).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation NY := (inner_norm (@euclidean_inner_productP R q)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R q)).
Local Notation Z := (Hom Y Y).
Local Notation NZ := (hom_operator_norm (@euclidean_inner_productP R q)
  (@euclidean_inner_productP R q) (@coordinate_basisP R q)).
Local Notation hNZ := (hom_operator_norm_real_norm (@euclidean_inner_productP R q)
  (@euclidean_inner_productP R q) (@coordinate_basisP R q)).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R m)) (m-1)).
Local Notation S := ([set x : X | N x = 1]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation apply_operator := (fun (u : Y) (z : Z) => z u).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Zm := (real_norm_metric_space hNZ).
Local Notation cutoff L A := (fun w => if pselect (A w) then L w else 0).

(** Source for [federer_5_2_8_5]: Federer 5.2.8(5), p. 543, with the
    proof on p. 544, for chi : R^m -> R^(n-m) and
    K : R^m \ {0} -> Hom(R^(n-m), R^(n-m)) of class infinity with the
    operator norm and the pairing <y, z> = z(y); here q = n-m. If
    lambda = 1-m and i in {1,...,m}, then
      int_{S^(m-1)} D_i K dH^(m-1) = 0,
      D_i g(x) = int_{B(0,rho)} <chi(x-w) - chi(x), D_i K(w)> dL^m w
        - int_{S^(m-1)} <chi(x - rho u) - chi(x), u_i K(u)> dH^(m-1) u,
      |D_i g(x)| <= (kappa_1/delta + kappa_0) beta rho^delta and
      |D_i g(x+h) - D_i g(x)| <= 2m [kappa_1 (1 + 1/delta)
        + kappa_2 (1-delta)^(-1) + kappa_0] beta |h|^delta.
    The number kappa_0 is the H^(m-1) integral of ||K|| over S^(m-1);
    kappa_1 bounds the integrals of ||D_i K|| and kappa_2 the integrals
    of ||D_j D_i K|| over S^(m-1) for i, j = 1, ..., m. Federer's
    kappa_1 = int ||DK|| dH^(m-1) and kappa_2 = int ||D^2 K|| dH^(m-1)
    dominate these integrals, hence are such bounds. *)
Theorem federer_5_2_8_5 (K : X -> Z) (Ki : 'I_m -> X -> Z)
    (Kii : 'I_m -> 'I_m -> X -> Z) (f : X -> Y)
    (M beta delta rho kappa0 kappa1 kappa2 : R) :
  (0 < m)%N -> 0 < rho -> 0 < delta < 1 ->
  norm_class_all_orders hN hNZ (fun w : X => is_true (w != 0)) K ->
  kernel_positively_homogeneous (1 - m%:R) K ->
  (forall (i : 'I_m) w, w != 0 -> has_norm_partial_derivative NZ K w i (Ki i w)) ->
  (forall (i j : 'I_m) w, w != 0 ->
    has_norm_partial_derivative NZ (Ki i) w j (Kii i j w)) ->
  is_measure_subset_integral H S (real_total_integrand (fun u => NZ (K u))) kappa0%:E ->
  (forall (i : 'I_m) (c : R), is_measure_subset_integral H S
    (real_total_integrand (fun u => NZ (Ki i u))) c%:E -> c <= kappa1) ->
  (forall (i j : 'I_m) (c : R), is_measure_subset_integral H S
    (real_total_integrand (fun u => NZ (Kii i j u))) c%:E -> c <= kappa2) ->
  (forall z, NY (f z) <= M) ->
  0 <= beta ->
  (forall z z', NY (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  (forall i : 'I_m, is_measure_vector_integral H (partial_function_total
    (fun u : X => ((if pselect (S u) then Ki i u else 0) : Zm))) 0) /\
  exists (g : X -> Y) (Dg : 'I_m -> X -> Y),
    is_bilinear_kernel_convolution hNY apply_operator f (cutoff K (ball rho)) g /\
    (forall (i : 'I_m) (x : X), has_norm_partial_derivative NY g x i (Dg i x)) /\
    (forall (i : 'I_m) (x : X), exists A Zrho : Y,
      is_measure_vector_integral mu (partial_function_total (fun w =>
        (cutoff (Ki i) (ball rho) w (f (x-w) - f x) : YT))) A /\
      is_measure_vector_integral H (partial_function_total (fun u : X =>
        ((if pselect (S u) then u i *: K u (f (x - rho *: u) - f x) else 0 : Y)
          : YT))) Zrho /\
      Dg i x = A - Zrho) /\
    (forall (i : 'I_m) (x : X),
      NY (Dg i x) <= (kappa1 / delta + kappa0) * beta * real_power rho delta) /\
    (forall (i : 'I_m) (x h : X), NY (Dg i (x + h) - Dg i x) <=
      2 * m%:R * (kappa1 * (1 + delta^-1) + kappa2 * (1 - delta)^-1 + kappa0) *
        beta * real_power (N h) delta).
Proof.
move=> hm0 hRho hDelta hK hHom hKi hKii hk0 hk1 hk2 hM hBeta hHolder.
split.
  move=> i.
  exact: (federer_5_2_8_sphere_mean_zero hm0 hK (hKi i) hHom).
have [k [basis hBasis]] :=
  hom_space_finite_basis (@coordinate_basisP R q) (@coordinate_basisP R q).
have hSepY := @finite_norm_metric_separable R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hSepZ := @finite_norm_metric_separable R Z NZ hNZ k basis hBasis.
have hComplete := @finite_norm_metric_complete R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hPair (u : Y) (z : Z) : NY (z u) <= NY u * NZ z.
  by rewrite mulrC; exact: hom_operator_norm_bound.
exact: (@critical_singular_derivative R m Y Z Y NY NZ NY hNY hNZ hNY
  apply_operator (@euclidean_kernel_evaluation_bound R q).1 hPair K Ki Kii f
  M beta delta rho kappa0 kappa1 kappa2 hm0 hRho hDelta hK hHom hKi hKii
  hk0 hk1 hk2 hM hBeta hHolder hSepY hSepZ hSepY hComplete hComplete).
Qed.
End CriticalKernelDerivativeOperator.
