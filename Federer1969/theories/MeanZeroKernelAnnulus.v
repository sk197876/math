(** Federer (1969), 5.2.8(3), p. 543, with the proof on p. 544: the
    truncated integrals g_eps for a kernel K positively homogeneous of
    degree -m with int_{S^(m-1)} K dH^(m-1) = 0. They exist for
    0 < eps <= rho, vanish for eps = rho, and, since
    int_{B(0,rho)-B(0,eps)} K dL^m = 0,
    g_eps(x) = int_{B(0,rho)-B(0,eps)} <chi(x-w) - chi(x), K(w)> dL^m w. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations TensorUP Bilinear Hom
  EuclideanInnerProduct FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses NormClassOneUP
  RealPower RealExponentialSealed EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MetricClosedBalls EuclideanNormClosedBalls TopologicalBorel MeasureUP MeasureAlmostBasic MeasureFiniteClosure
  HausdorffMeasure MeasurableFunctionUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  SummableRealFunctionUP HolderPowerCutoff ContinuousRealFunctional
  ContinuousRealFunctionalBound MeasureVectorIntegralUP MeasureVectorIntegralZero
  TotalVectorIntegralArithmetic TotalVectorNormIntegrability
  EssentialHomogeneityUP EssentialKernelConvolutionUP EssentialKernelMeasurability
  EssentialKernelUnitBounds BoundedKernelIntegral
  HomogeneousAnnulusPolarIntegrable HomogeneousAnnulusPolarVector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MeanZeroKernelAnnulus.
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

(** Source for [mean_zero_kernel_input_measurable]: Federer 5.2.8,
    p. 542. A function satisfying the Hölder condition with a positive
    exponent is continuous, hence Lebesgue measurable. *)
Lemma mean_zero_kernel_input_measurable (F : X -> U) delta beta :
  0 < delta -> 0 <= beta ->
  (forall x y, NU (F x - F y) <= beta * real_power (N (x-y)) delta) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (F x : Y))).
Proof.
move=> hDelta hBeta hHolder.
have hCont : continuous (fun x : T => (F x : Y)).
  move=> x O hO.
  have [eta hEta hInside] := proj1
    (metricType_numDomainType.nbhs_mdistP (F x : Y) O) hO.
  have hBudget : 0 < eta/2 by rewrite divr_gt0 // ltr0n.
  have hC : 0 < beta+1 by lra.
  have [d [hd hRadius]] :=
    @holder_positive_power_cutoff R (beta+1) delta (eta/2) hC hDelta hBudget.
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
  exists d=> // y hNear; apply: hInside.
  change (is_true (N (x-y) < d)) in hNear.
  change (is_true (NU (F x - F y) < eta)).
  have hPow := hRadius (N (x-y))
    (real_seminorm_nonnegative hN.1 _) (ltW hNear).
  have hBeta1 : beta <= beta+1 by lra.
  have hScale := ler_wpM2r (real_power_nonnegative (N (x-y)) delta) hBeta1.
  apply: le_lt_trans (le_trans (hHolder x y) (le_trans hScale hPow)) _.
  lra.
constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hm.
- move=> O hO; rewrite partial_function_total_preimage.
  apply: (@euclidean_distribution_measure_borel R m).
  apply: open_borel_set.
  apply: open_comp hO=> x _; exact: hCont x.
Qed.

(** Source for [mean_zero_kernel_annulus_measurable]: Federer 5.2.8,
    p. 542: the annulus B(0,rho) - B(0,eps) is a Borel set, hence
    Lebesgue measurable. *)
Lemma mean_zero_kernel_annulus_measurable e rho :
  measure_measurable mu (ball rho `\` ball e).
Proof.
have hBall r : measure_measurable mu (ball r).
  exact: (@euclidean_distribution_measure_borel R m (ball r)
    (closed_borel_set (@metric_closed_ball_closed R T 0 r))).
exact: (@measure_measurable_difference R X mu hm _ _ (hBall rho) (hBall e)).
Qed.

(** Source for [mean_zero_kernel_annulus_norm_integral]: Federer
    5.2.8, p. 544: on the annulus B(0,rho) - B(0,eps) with eps > 0
    the norm of a homogeneous kernel is bounded, hence summable. *)
Lemma mean_zero_kernel_annulus_norm_integral degree e rho :
  (0 < m)%N -> 0 < e -> e <= rho ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous degree K ->
  exists b : R, is_measure_integral mu
    (real_total_integrand (fun w => NV (cut (ball rho `\` ball e) w))) b%:E.
Proof.
move=> hDim he her hK hHom.
pose A := ball rho `\` ball e.
have hA : measure_measurable mu A := mean_zero_kernel_annulus_measurable e rho.
have hMeasK := @essential_kernel_measurable R m V NV hNV K hK.
have hMeasNorm := @total_vector_norm_integrand_measurable R X V NV hNV mu hm K hMeasK.
have hHomN : kernel_positively_homogeneous degree (fun w => (NV (K w) : R^o)).
  move=> x t hx ht; rewrite (hHom x t hx ht) (real_seminorm_scale hNV.1).
  by rewrite (ger0_norm (real_power_nonnegative _ _)).
have hP : kernel_logarithmic_polynomial degree (fun _ : X => (0 : V)) by left.
have hLog x : punctured x -> K x = RealExponential.logarithm (N x) *: (0 : V) + K x.
  by move=> _; rewrite scaler0 add0r.
have [A0 [Bd [_ [_ [_ hBd]]]]] :=
  @essentially_homogeneous_kernel_bounded_unit_profiles R m V NV hNV degree K
    (fun _ => 0) K hK hP hLog.
have hBN u : N u = 1 -> `|(NV (K u) : R^o)| <= Bd.
  by move=> hu; rewrite ger0_norm ?(real_seminorm_nonnegative hNV.1) // hBd.
have hAnn x : A x -> e < N x /\ N x <= rho.
  move=> [h1 h2]; split.
  - rewrite ltNge; apply/negP=> h; apply: h2.
    change (@metric_closed_ball R T 0 e x).
    rewrite (@euclidean_norm_closed_ballE R m 0 e).
    by change (N (x-0) <= e); rewrite subr0.
  - move: h1; change (@metric_closed_ball R T 0 rho x -> N x <= rho).
    rewrite (@euclidean_norm_closed_ballE R m 0 rho).
    by change (N (x-0) <= rho -> N x <= rho); rewrite subr0.
have [b hb] := @homogeneous_annulus_integrable R m (fun w => (NV (K w) : R^o)) A
  degree Bd e rho hDim he her hA hAnn hMeasNorm hHomN hBN.
exists b.
apply: (measure_integral_graph_equivalent _ hb)=> x y.
rewrite !real_total_integrand_graph.
case: (pselect (A x))=> hx //.
by rewrite (real_seminorm_zero hNV.1).
Qed.

(** Source for [mean_zero_kernel_truncated_exists]: Federer 5.2.8,
    p. 542, the definition
    g_eps(x) = int_{B(0,rho)-B(0,eps)} <chi(x-w), K(w)> dL^m w
    for 0 < eps <= rho, which exists for every degree of homogeneity
    since the kernel is bounded on the annulus and chi is bounded. *)
Theorem mean_zero_kernel_truncated_exists degree e rho M delta beta :
  (0 < m)%N -> 0 < e -> e <= rho ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous degree K ->
  0 <= M -> (forall x, NU (f x) <= M) ->
  0 < delta -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space Wm ->
  exists q : X -> W,
    is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) q.
Proof.
move=> hDim he her hK hHom hM hInput hDelta hBeta hHolder hSU hSV hSW hComplete.
have [b hb] := mean_zero_kernel_annulus_norm_integral hDim he her hK hHom.
have hMeasF := mean_zero_kernel_input_measurable hDelta hBeta hHolder.
have hMeasK := @essential_kernel_measurable R m V NV hNV K hK.
have [q [hq _]] := @bounded_kernel_convolution_exists R m U V W NU NV NW hNU hNV hNW
  B hB hPair f K (ball rho `\` ball e) (fun w => NV (cut (ball rho `\` ball e) w)) b M
  (fun w => lexx _) hb hM hInput (mean_zero_kernel_annulus_measurable e rho)
  hMeasF hMeasK hSU hSV hSW hComplete.
by exists q.
Qed.

(** Source for [mean_zero_kernel_truncated_empty]: Federer 5.2.8,
    p. 542, the case eps = rho of the definition of g_eps: the set
    B(0,rho) - B(0,rho) is empty, hence g_rho = 0. *)
Lemma mean_zero_kernel_truncated_empty rho (q : X -> W) :
  is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball rho)) q ->
  forall x, q x = 0.
Proof.
move=> hq x.
have hZero := @measure_vector_integral_zero R X W NW hNW mu hm.
have hEq : is_measure_vector_integral mu
    (partial_function_total (fun _ : X => (0 : Wm))) (q x).
  apply: (@measure_vector_integral_graph_equivalent R X W NW hNW mu hm _ _ _ _ (hq x)).
  move=> w z.
  change (B (f (x-w)) (cut (ball rho `\` ball rho) w) = z <-> 0 = z).
  have hc : (if pselect ((ball rho `\` ball rho) w) then K w else 0) = 0.
    by case: pselect=> // [[h1 h2]]; case: (h2 h1).
  by rewrite /= hc (bil0r hB).
exact: (@measure_vector_integral_unique R X W NW hNW mu _ _ _ hEq hZero).
Qed.

(** Source for [mean_zero_kernel_pairing_hom]: Federer 5.2.8, p. 542,
    the linear map [v |-> <u, v>] of the pairing with u fixed. *)
Definition mean_zero_kernel_pairing_hom (u : U) : Hom V W :=
  @HomMap _ V W (B u) (introT (asboolP _) (hB.2 u)).

(** Source for [mean_zero_kernel_pairing_functional]: Federer 2.4.12,
    p. 87, supporting 5.2.8(3), p. 544: for a continuous linear
    functional a of W and u in U, the functional [v |-> a <u, v>] of V
    is continuous. *)
Lemma mean_zero_kernel_pairing_functional (u : U) (a : {linear W -> R^o}) :
  is_continuous_real_functional hNW a ->
  is_continuous_real_functional hNV (a \o mean_zero_kernel_pairing_hom u).
Proof.
move=> ha.
have [C [hC hCa]] := @continuous_real_functional_bound R W NW hNW a ha.
have hu := real_seminorm_nonnegative hNU.1 u.
apply: (@bounded_real_functional_continuous R V NV hNV _ (C * NU u)).
  by rewrite mulr_ge0 // ltW.
move=> v.
change (`|a (B u v)| <= C * NU u * NV v).
apply: le_trans (hCa (B u v)) _.
rewrite -mulrA; exact: (ler_wpM2l (ltW hC) (hPair u v)).
Qed.

(** Source for [mean_zero_kernel_constant_integral]: Federer 5.2.8(3),
    p. 544: for every u in U,
    int_{B(0,rho)-B(0,eps)} <u, K(w)> dL^m w = 0,
    since int_{B(0,rho)-B(0,eps)} K dL^m = int_eps^rho r^(-1) 0 dr = 0. *)
Theorem mean_zero_kernel_constant_integral (u : U) e rho :
  (0 < m)%N -> 0 < e -> e <= rho ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous (- m%:R) K ->
  (forall a : {linear V -> R^o}, is_continuous_real_functional hNV a ->
    is_measure_subset_integral H S (real_total_integrand (fun x => a (K x))) 0%:E) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space Wm ->
  is_measure_vector_integral mu
    (partial_function_total (fun w => (B u (cut (ball rho `\` ball e) w) : Wm))) 0.
Proof.
move=> hDim he her hK hHom hSphere hSU hSV hSW hComplete.
pose A := ball rho `\` ball e.
have [b hb] := mean_zero_kernel_annulus_norm_integral hDim he her hK hHom.
have hConst x y : NU ((fun _ : X => u) x - (fun _ : X => u) y) <=
    0 * real_power (N (x-y)) 1.
  by rewrite subrr (real_seminorm_zero hNU.1) mul0r.
have hMeasU := mean_zero_kernel_input_measurable ltr01 (lexx 0) hConst.
have hMeasK := @essential_kernel_measurable R m V NV hNV K hK.
have [q [hq _]] := @bounded_kernel_convolution_exists R m U V W NU NV NW hNU hNV hNW
  B hB hPair (fun _ => u) K A (fun w => NV (cut A w)) b (NU u)
  (fun w => lexx _) hb (real_seminorm_nonnegative hNU.1 u) (fun x => lexx _)
  (mean_zero_kernel_annulus_measurable e rho) hMeasU hMeasK hSU hSV hSW hComplete.
have hq0 : is_measure_vector_integral mu
    (partial_function_total (fun w => (B u (cut A w) : Wm))) (q 0) := hq 0.
suff hZ : q 0 = 0 by rewrite -hZ.
have hKZero := homogeneous_annulus_vector_integral_zero hDim he her hSV hK hHom hSphere.
apply: (@continuous_real_functionals_separate R W NW hNW)=> a ha.
rewrite linear0.
pose a' : {linear V -> R^o} := a \o mean_zero_kernel_pairing_hom u.
have ha' : is_continuous_real_functional hNV a' :=
  mean_zero_kernel_pairing_functional (u:=u) ha.
have h1 := hq0.2 a ha.
have h2 := hKZero.2 a' ha'.
have h3 : is_measure_integral mu
    (partial_functional_evaluation
      (partial_function_total (fun w => (B u (cut A w) : Wm))) a) (a' 0)%:E.
  apply: (measure_integral_graph_equivalent _ h2)=> w t.
  split.
  - move=> [v [hv <-]]; exists (B u v); split; last by [].
    by rewrite -hv.
  - move=> [v [hv <-]]; exists (cut A w); split; first by [].
    by rewrite -hv.
have [hE] := measure_integral_unique h1 h3.
rewrite hE.
change (a (B u 0) = 0).
by rewrite (bil0r hB) linear0.
Qed.

(** Source for [mean_zero_kernel_truncated_difference]: Federer
    5.2.8(3), p. 544: if 0 < eps <= rho, then
    g_eps(x) = int_{B(0,rho)-B(0,eps)} <chi(x-w) - chi(x), K(w)> dL^m w,
    because int_{B(0,rho)-B(0,eps)} K dL^m = 0. *)
Theorem mean_zero_kernel_truncated_difference e rho (ge : X -> W) :
  (0 < m)%N -> 0 < e -> e <= rho ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous (- m%:R) K ->
  (forall a : {linear V -> R^o}, is_continuous_real_functional hNV a ->
    is_measure_subset_integral H S (real_total_integrand (fun x => a (K x))) 0%:E) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space Wm ->
  is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) ge ->
  forall x, is_measure_vector_integral mu
    (partial_function_total (fun w =>
      (B (f (x-w) - f x) (cut (ball rho `\` ball e) w) : Wm))) (ge x).
Proof.
move=> hDim he her hK hHom hSphere hSU hSV hSW hComplete hGe x.
have hC := mean_zero_kernel_constant_integral (f x) hDim he her hK hHom hSphere
  hSU hSV hSW hComplete.
have hD := @total_vector_integral_subtract R X W NW hNW mu hm _ _ _ _ (hGe x) hC.
rewrite subr0 in hD.
apply: (@measure_vector_integral_graph_equivalent R X W NW hNW mu hm _ _ _ _ hD).
move=> w z.
change (B (f (x-w)) (cut (ball rho `\` ball e) w) -
    B (f x) (cut (ball rho `\` ball e) w) = z <->
  B (f (x-w) - f x) (cut (ball rho `\` ball e) w) = z).
by rewrite (bilBl hB).
Qed.
End MeanZeroKernelAnnulus.
