(** Federer (1969), 5.2.8(3), p. 543, with the proof on p. 544: for a
    kernel K positively homogeneous of degree -m with
    int_{S^(m-1)} K dH^(m-1) = 0, the singular integral
    g(x) = int_{B(0,rho)} <chi(x-w) - chi(x), K(w)> dL^m w
    exists, |g(x)| <= kappa_0 beta rho^delta / delta, and the truncated
    integrals g_eps converge uniformly to g:
    |g_eps(x) - g(x)| <= beta kappa_0 eps^delta / delta. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations TensorUP Bilinear
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses NormClassOneUP
  NormBoundedBilinearUP RealPower EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext MetricClosedBalls EuclideanNormClosedBalls
  TopologicalBorel MeasureUP MeasureAlmostBasic MeasureFiniteClosure
  HausdorffMeasure MeasurableFunctionUP MeasurableTotalCutoff
  MeasurableBoundedBilinearProduct MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP SummableRealArithmetic ContinuousRealFunctional
  MeasureVectorIntegralUP
  TotalVectorIntegralArithmetic TotalVectorIntegralDomination
  TotalVectorIntegralEstimate EssentialHomogeneityUP EssentialKernelConvolutionUP
  EssentialKernelMeasurability HomogeneousAnnulusPolar MeanZeroKernelAnnulus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [mean_zero_kernel_pselect_true]: Federer 5.2.8, p. 542,
    the kernel restricted to a set: its value at a point of the set. *)
Lemma mean_zero_kernel_pselect_true (A : Type) (P : Prop) (a b : A) :
  P -> (if pselect P then a else b) = a.
Proof. by move=> hP; case: pselect. Qed.

(** Source for [mean_zero_kernel_pselect_false]: Federer 5.2.8, p. 542,
    the kernel restricted to a set: its value 0 off the set. *)
Lemma mean_zero_kernel_pselect_false (A : Type) (P : Prop) (a b : A) :
  ~ P -> (if pselect P then a else b) = b.
Proof. by move=> hP; case: pselect. Qed.

Section MeanZeroKernelSingular.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation S := ([set x : X | N x = 1]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Variables (f : X -> U) (K : X -> V).
Local Notation Y := (real_norm_metric_space hNU).
Local Notation Vm := (real_norm_metric_space hNV).
Local Notation Wm := (real_norm_metric_space hNW).
Local Notation cut A := (fun w => if pselect (A w) then K w else 0).

(** Source for [mean_zero_kernel_ball_norm]: Federer 5.2.8, p. 542,
    the balls B(0,r) described through the Euclidean norm. *)
Local Lemma mean_zero_kernel_ball_norm r x : ball r x <-> N x <= r.
Proof.
change (@metric_closed_ball R T 0 r x <-> N x <= r).
rewrite (@euclidean_norm_closed_ballE R m 0 r).
change (N (x-0) <= r <-> N x <= r).
by rewrite subr0.
Qed.

(** Source for [mean_zero_kernel_weighted_ball_integral]: Federer
    5.2.8(3), p. 544, proof:
    int_{B(0,r)} beta |w|^delta ||K(w)|| dL^m w
      = int_0^r r^(m-1) beta s^delta kappa_0 s^(-m) ds
      = beta kappa_0 r^delta / delta,
    the integrand being cut off to the ball B(0,r). *)
Lemma mean_zero_kernel_weighted_ball_integral delta beta kappa0 r :
  (0 < m)%N -> 0 < r -> 0 < delta ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous (- m%:R) K ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa0%:E ->
  is_measure_integral mu (real_total_integrand (fun w =>
      beta * (if pselect (ball r w) then real_power (N w) delta * NV (K w) else 0)))
    (beta * kappa0 * real_power r delta / delta)%:E.
Proof.
move=> hDim hr hd hK hHom hKappa.
have hExp : m%:R + - m%:R + delta = delta :> R by rewrite addrN add0r.
have hs : 0 < m%:R + - m%:R + delta :> R by rewrite hExp.
have hBall := @homogeneous_ball_polar_integral R m V NV hNV K (- m%:R) delta kappa0 r
  hDim hr hs hK hHom hKappa.
rewrite hExp in hBall.
have hCut := (pselect_cutoff_subset_integral _ _ _ _).2 hBall.
have hScale := @real_total_integral_scale R X mu hm _ _ beta hCut.
have hv : beta * (kappa0 * (real_power r delta / delta)) =
    beta * kappa0 * real_power r delta / delta by rewrite !mulrA.
by rewrite hv in hScale.
Qed.

(** Source for [mean_zero_kernel_singular_integral]: Federer 5.2.8(3),
    p. 543: the integral
    g(x) = int_{B(0,rho)} <chi(x-w) - chi(x), K(w)> dL^m w
    exists and |g(x)| <= kappa_0 beta rho^delta / delta, because
    |chi(x-w) - chi(x)| <= beta |w|^delta and, by the polar computation
    of p. 544, int_{B(0,rho)} |w|^delta ||K(w)|| dL^m w = kappa_0 rho^delta / delta. *)
Theorem mean_zero_kernel_singular_integral delta beta kappa0 rho :
  (0 < m)%N -> 0 < rho -> 0 < delta -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous (- m%:R) K ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa0%:E ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space Wm ->
  exists g : X -> W, forall x,
    is_measure_vector_integral mu
      (partial_function_total (fun w =>
        (B (f (x-w) - f x) (cut (ball rho) w) : Wm))) (g x) /\
    NW (g x) <= kappa0 * beta * real_power rho delta / delta.
Proof.
move=> hDim hRho hDelta hBeta hHolder hK hHom hKappa hSU hSV hSW hComplete.
have hBallMeas : measure_measurable mu (ball rho).
  exact: (@euclidean_distribution_measure_borel R m (ball rho)
    (closed_borel_set (@metric_closed_ball_closed R T 0 rho))).
have hMeasK := @essential_kernel_measurable R m V NV hNV K hK.
have hMeasCut := @measurable_total_cutoff R X Vm mu hm (ball rho)
  (fun w => (K w : Vm)) 0 hBallMeas hMeasK.
have hBnd : norm_bounded_bilinear NU NV NW B.
  split; first exact hB.
  exists 1; split; first exact ler01.
  by move=> u v; rewrite mul1r.
have hMaj := mean_zero_kernel_weighted_ball_integral beta hDim hRho hDelta hK hHom hKappa.
have hAt x : exists y : W,
    is_measure_vector_integral mu
      (partial_function_total (fun w =>
        (B (f (x-w) - f x) (cut (ball rho) w) : Wm))) y /\
    NW y <= kappa0 * beta * real_power rho delta / delta.
  pose F := fun w : X => f (x-w) - f x.
  have hHolderF w w' : NU (F w - F w') <= beta * real_power (N (w-w')) delta.
    have hShift : (x-w) - (x-w') = w' - w by rewrite opprB addrC addrA subrK.
    have hFw : F w - F w' = f (x-w) - f (x-w') by rewrite /F opprB addrA subrK.
    rewrite hFw.
    apply: le_trans (hHolder (x-w) (x-w')) _.
    by rewrite hShift (real_seminorm_subtract hN.1) lexx.
  have hMeasF := @mean_zero_kernel_input_measurable R m U NU hNU F delta beta
    hDelta hBeta hHolderF.
  have hProd := @measurable_bounded_bilinear_product R X U V W NU NV NW
    hNU hNV hNW mu hm B hBnd F (cut (ball rho)) hSU hSV hMeasF hMeasCut.
  have hBound w : NW (B (F w) (cut (ball rho) w)) <=
      beta * (if pselect (ball rho w) then real_power (N w) delta * NV (K w) else 0).
    rewrite /=; case: pselect=> hw.
    + apply: le_trans (hPair _ _) _.
      rewrite mulrA; apply: ler_wpM2r; first exact: (real_seminorm_nonnegative hNV.1).
      have hFx : F w = f (x-w) - f (x-0) by rewrite /F subr0.
      rewrite hFx.
      apply: le_trans (hHolder (x-w) (x-0)) _.
      have hD : (x-w) - (x-0) = - w by rewrite subr0 addrAC subrr add0r.
      by rewrite hD (real_seminorm_negate hN.1) lexx.
    + by rewrite (bil0r hB) (real_seminorm_zero hNW.1) mulr0 lexx.
  have [y [hy hyB]] := @dominated_total_vector_integral_exists R X W NW hNW hComplete
    mu hm (fun w => B (F w) (cut (ball rho) w)) _ _ hSW hProd hMaj hBound.
  exists y; split; first exact hy.
  by apply: le_trans hyB _; rewrite [kappa0 * beta]mulrC lexx.
have [g hg] := choice hAt.
by exists g.
Qed.

(** Source for [mean_zero_kernel_uniform_convergence]: Federer
    5.2.8(3), p. 544, proof: for 0 < eps <= rho,
    |g_eps(x) - g(x)| <= int_{B(0,eps)} |<chi(x-w) - chi(x), K(w)>| dL^m w
      <= int_0^eps r^(m-1) beta r^delta kappa_0 r^(-m) dr
       = beta kappa_0 eps^delta / delta,
    using the identity of g_eps obtained from
    int_{B(0,rho)-B(0,eps)} K dL^m = 0. *)
Theorem mean_zero_kernel_uniform_convergence delta beta kappa0 rho
    (g : X -> W) (ge : R -> X -> W) :
  (0 < m)%N -> 0 < delta -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous (- m%:R) K ->
  (forall a : {linear V -> R^o}, is_continuous_real_functional hNV a ->
    is_measure_subset_integral H S (real_total_integrand (fun x => a (K x))) 0%:E) ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa0%:E ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space Wm ->
  (forall x, is_measure_vector_integral mu
    (partial_function_total (fun w =>
      (B (f (x-w) - f x) (cut (ball rho) w) : Wm))) (g x)) ->
  (forall e, 0 < e <= rho ->
    is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) (ge e)) ->
  forall e x, 0 < e <= rho ->
    NW (ge e x - g x) <= beta * kappa0 * real_power e delta / delta.
Proof.
move=> hDim hDelta hBeta hHolder hK hHom hSphere hKappa hSU hSV hSW hComplete
  hg hGe e x /andP [he her].
have hGeE := hGe e (introT andP (conj he her)).
have hD := @mean_zero_kernel_truncated_difference R m U V W NU NV NW hNU hNV hNW
  B hB hPair f K e rho (ge e) hDim he her hK hHom hSphere hSU hSV hSW hComplete hGeE x.
have hI := @total_vector_integral_subtract R X W NW hNW mu hm _ _ _ _ hD (hg x).
have hMaj := mean_zero_kernel_weighted_ball_integral beta hDim he hDelta hK hHom hKappa.
apply: (@total_vector_integral_dominated_norm R X W NW hNW mu hm _ _ _ _ hI hMaj).
move=> w.
have hFw : NU (f (x-w) - f x) <= beta * real_power (N w) delta.
  have hFx : f (x-w) - f x = f (x-w) - f (x-0) by rewrite subr0.
  rewrite hFx.
  apply: le_trans (hHolder (x-w) (x-0)) _.
  have hDw : (x-w) - (x-0) = - w by rewrite subr0 addrAC subrr add0r.
  by rewrite hDw (real_seminorm_negate hN.1) lexx.
have [hwe|hwe] := pselect (ball e w).
- have hwr : ball rho w.
    apply/mean_zero_kernel_ball_norm.
    exact: le_trans ((mean_zero_kernel_ball_norm e w).1 hwe) her.
  have hnA : ~ (ball rho `\` ball e) w by move=> [_ h]; exact: h hwe.
  rewrite (mean_zero_kernel_pselect_false _ _ hnA).
  rewrite (mean_zero_kernel_pselect_true _ _ hwr).
  rewrite (mean_zero_kernel_pselect_true _ _ hwe).
  rewrite (bil0r hB) sub0r (real_seminorm_negate hNW.1).
  apply: le_trans (hPair _ _) _.
  rewrite mulrA; apply: ler_wpM2r; first exact: (real_seminorm_nonnegative hNV.1).
  exact: hFw.
- rewrite (mean_zero_kernel_pselect_false _ _ hwe) mulr0.
  have [hr|hr] := pselect (ball rho w).
  + have hA : (ball rho `\` ball e) w by split.
    rewrite (mean_zero_kernel_pselect_true _ _ hA).
    rewrite (mean_zero_kernel_pselect_true _ _ hr).
    by rewrite subrr (real_seminorm_zero hNW.1).
  + have hnA : ~ (ball rho `\` ball e) w by move=> [h _]; exact: hr h.
    rewrite (mean_zero_kernel_pselect_false _ _ hnA).
    rewrite (mean_zero_kernel_pselect_false _ _ hr).
    by rewrite (bil0r hB) subrr (real_seminorm_zero hNW.1).
Qed.
End MeanZeroKernelSingular.
