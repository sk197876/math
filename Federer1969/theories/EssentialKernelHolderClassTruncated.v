(** Federer (1969), 5.2.8, p. 544, closing remark: the partial
    derivatives of the truncated singular integral
      g(x) = int_{B(0,rho)} <chi(x-w), K(w)> dL^m w
    are continuous, if K is of class infinity on R^m \ {0} and
    essentially homogeneous of degree 1-m, and chi is bounded and
    satisfies a Hölder condition with exponent 0 < delta < 1.
    The proof follows that of 5.2.8(5). By 5.2.8(1) with y = chi(x),
      D_i g_eps(x) = A_eps(x) - S_rho(x) + S_eps(x),
    where A_eps(x) = int_{B(0,rho) - B(0,eps)} <chi(x-w)-chi(x), D_i K(w)>
    and S_r(x) = int_{|w| = r} <chi(x-w)-chi(x), |w|^(-1) w_i K(w)> dH^(m-1).
    Since D_i K is positively homogeneous of degree -m and its sphere
    integral vanishes, A_eps converges uniformly to a Hölder continuous
    function by 5.2.8(3). Moreover |S_eps(x)| <= C eps^delta (|log eps| + 1),
    S_rho is Hölder continuous, and g_eps converges uniformly to g by
    5.2.8(2). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses
  NormDifferentialUP NormClassOneUP NormRegularity NormedCurveDerivativeUP
  NormPartialDerivative RealPower RealPowerSuccessor RealPowerNaturalHausdorff
  RealExponentialSealed RealExponentialLaws HolderPowerCutoff
  EuclideanLebesgueDimensions MetricClosedBalls TopologicalBorel
  EuclideanDistributionMeasureContext PartialFunctionBasic MeasureUP
  MeasureFiniteClosure MeasurableFunctionUP MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralUniqueness SummableRealFunctionUP
  HausdorffMeasure
  MeasureVectorIntegralUP MeasureVectorIntegralZero ContinuousRealFunctional
  LocallyIntegrableVectorFieldUP ContinuousCompactFieldIntegral
  EssentialHomogeneityUP EssentialKernelConvolutionUP EssentialKernelLocalIntegral
  EssentialKernelMeasurability EssentialKernelDirectionalDerivative
  EssentialKernelRadialBounds EssentialKernelSphereProfileIntegral
  EssentialKernelSphereIntegralBound KernelSphereDilation KernelSphereVectorIntegral
  BoundedKernelIntegral KernelAnnularConvergence TruncatedKernelPartialLemmas
  TruncatedKernelPartial MeanZeroKernelFinal PartialDerivativeUniformLimit
  EssentialKernelHolderClassMeanZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [essential_holder_rearrange_difference]: Federer 5.2.8,
    p. 544, supporting the comparison of the formulae for D_i g at two
    points. *)
Lemma essential_holder_rearrange_difference (Z : zmodType) (a b c d : Z) :
  (a - b) - (c - d) = (a - c) - (b - d).
Proof. by rewrite !opprD !opprK addrACA. Qed.

(** Source for [essential_holder_rearrange_limit]: Federer 5.2.8,
    p. 544, supporting the comparison of D_i g_eps with its limit. *)
Lemma essential_holder_rearrange_limit (Z : zmodType) (a b c d : Z) :
  a - b + c - (d - b) = a - d + c.
Proof. by rewrite addrAC opprB addrA subrK. Qed.

(** Source for [essential_holder_log_power_cutoff]: Federer 5.2.8,
    p. 544. Since |log eps| <= 2 (eps^(-delta/2) + eps^(delta/2)) / delta,
    the quantity eps^delta (|log eps| + 1) tends to 0 as eps approaches
    0, for every positive delta. *)
Lemma essential_holder_log_power_cutoff (R : realType) (C delta tol : R) :
  0 <= C -> 0 < delta -> 0 < tol -> exists d, 0 < d /\
    forall e, 0 < e <= d ->
      C * (real_power e delta * (`|RealExponential.logarithm e| + 1)) < tol.
Proof.
move=> hC hDelta hTol.
pose q := delta / 2.
have hq : 0 < q by rewrite /q divr_gt0 // ltr0n.
pose C' := (C + 1) * (1 + q^-1).
have hq1 : 0 < 1 + q^-1 by rewrite addr_gt0 // ?ltr01 // invr_gt0.
have hC' : 0 < C' by rewrite /C' mulr_gt0 // ltr_wpDl // ltr01.
have hT4 : 0 < tol / 4 by rewrite divr_gt0 // ltr0n.
have [d1 [hd1 h1]] := holder_positive_power_cutoff hC' hDelta hT4.
have [d2 [hd2 h2]] := holder_positive_power_cutoff hC' hq hT4.
have hdq : 0 < delta + q by rewrite addr_gt0.
have [d3 [hd3 h3]] := holder_positive_power_cutoff hC' hdq hT4.
exists (Num.min d1 (Num.min d2 d3)); split.
  by rewrite !lt_min hd1 hd2 hd3.
move=> e /andP [he hed].
have hed1 : e <= d1 by move: hed; rewrite !le_min=> /andP [].
have hed2 : e <= d2 by move: hed; rewrite !le_min=> /andP [_ /andP []].
have hed3 : e <= d3 by move: hed; rewrite !le_min=> /andP [_ /andP []].
have hA := h1 e (ltW he) hed1.
have hB := h2 e (ltW he) hed2.
have hD := h3 e (ltW he) hed3.
have hLog := kernel_logarithm_two_powers_bound he hq.
have hP1 : real_power e delta * real_power e (- q) = real_power e q.
  rewrite -real_power_add_exponents_positive //; congr real_power.
  by rewrite /q; field.
have hP2 : real_power e delta * real_power e q = real_power e (delta + q).
  by rewrite -real_power_add_exponents_positive.
have hPa := real_power_nonnegative e delta.
have hPq := real_power_nonnegative e q.
have hPd := real_power_nonnegative e (delta + q).
have hPm := real_power_nonnegative e (- q).
have hLog0 := normr_ge0 (RealExponential.logarithm e).
have hStep : real_power e delta * (`|RealExponential.logarithm e| + 1) <=
    real_power e delta + q^-1 * (real_power e q + real_power e (delta + q)).
  rewrite mulrDr mulr1 addrC lerD2l -hP1 -hP2 -mulrDr mulrCA.
  apply: ler_wpM2l=> //.
  by rewrite mulrC.
have hCC : C <= C' /\ C * q^-1 <= C'.
  have hqi : 0 < q^-1 by rewrite invr_gt0.
  have hCq : 0 <= C * q^-1 by rewrite mulr_ge0 // ltW.
  have hC1q : 0 <= (C + 1) * q^-1 by rewrite mulr_ge0 // ltW // ltr_wpDl // ltr01.
  rewrite /C' mulrDr mulr1; split.
  - move: hC1q; move: ((C + 1) * q^-1)=> t ht; lra.
  - rewrite mulrDl mul1r.
    move: hCq hqi; move: (C * q^-1) (q^-1)=> t s ht hs; lra.
have [hC1 hC2] := hCC.
apply: (le_lt_trans (ler_wpM2l hC hStep)).
rewrite mulrDr mulrA mulrDr.
have hX : C * real_power e delta <= C' * real_power e delta.
  exact: (ler_wpM2r hPa hC1).
have hY : C * q^-1 * real_power e q <= C' * real_power e q.
  exact: (ler_wpM2r hPq hC2).
have hZ : C * q^-1 * real_power e (delta + q) <= C' * real_power e (delta + q).
  exact: (ler_wpM2r hPd hC2).
move: hX hY hZ hA hB hD hTol.
move: (C * real_power e delta) (C' * real_power e delta)
  (C * q^-1 * real_power e q) (C' * real_power e q)
  (C * q^-1 * real_power e (delta + q)) (C' * real_power e (delta + q))=> ? ? ? ? ? ?.
move=> *; lra.
Qed.

(** Source for [essential_holder_coefficient_bound]: Federer 5.2.8,
    p. 544, supporting the estimate |log r| beta + gamma of the sphere
    integrals of |K| by (|log r| + 1)(|beta| + |gamma|). *)
Lemma essential_holder_coefficient_bound (R : realType) (b c l : R) :
  0 <= l -> l * b + c <= (l + 1) * (`|b| + `|c|).
Proof.
move=> hl.
have h1 : l * b <= l * `|b| := ler_wpM2l hl (ler_norm b).
have h2 : 0 <= l * `|c| := mulr_ge0 hl (normr_ge0 c).
have h3 := ler_norm c.
have h4 := normr_ge0 b.
rewrite mulrDl mul1r mulrDr.
move: h1 h2 h3 h4; move: (l * b) (l * `|b|) (l * `|c|) (`|b|) (`|c|)=> ? ? ? ? ?.
move=> *; lra.
Qed.

(** Source for [essential_holder_kappa_bound]: Federer 5.2.8(3),
    p. 543, supporting the comparison of the bound
    beta kappa_0 eps^delta / delta with eps^delta (|log eps| + 1). *)
Lemma essential_holder_kappa_bound (R : realType) (k beta p l delta : R) :
  0 <= beta -> 0 <= p -> 0 <= l -> 0 < delta ->
  beta * k * p / delta <= beta * `|k| / delta * (p * (l + 1)).
Proof.
move=> hbeta hp hl hdelta.
have hdi : 0 <= delta^-1 by rewrite invr_ge0 ltW.
have h1 : beta * k * p / delta <= beta * `|k| * p / delta.
  apply: (ler_wpM2r hdi); apply: (ler_wpM2r hp); apply: (ler_wpM2l hbeta).
  exact: ler_norm.
apply: le_trans h1 _.
have ht : 0 <= beta * `|k| / delta by rewrite divr_ge0 ?mulr_ge0 // ltW.
rewrite mulrAC; apply: (ler_wpM2l ht).
rewrite mulrDr mulr1 lerDr; exact: mulr_ge0.
Qed.

Section EssentialKernelHolderClassTruncated.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation sphere := (fun r : R => [set w : X | N w = r]).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation E i := (@coordinate_basis R m i).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Local Notation WT := (real_norm_metric_space hNW).
Local Notation cutoff L A := (fun w => if pselect (A w) then L w else 0).
Variable L : X -> V.

(** Source for [essential_sphere_term_difference]: Federer 5.2.8(1),
    p. 544. If u_1 and u_2 differ by at most eps on the sphere of radius
    r, then the integrals over that sphere of
    <u_k(w), |w|^(-1) w_i K(w)> dH^(m-1) w differ by at most eps times
    the integral of |K| over the sphere. *)
Lemma essential_sphere_term_difference (i : 'I_m) (u1 u2 : X -> U)
    (r eps kappa : R) (Z1 Z2 : W) :
  0 <= eps ->
  is_measure_subset_integral H (sphere r)
    (real_total_integrand (fun w => NV (L w))) kappa%:E ->
  (forall w, N w = r -> NU (u1 w - u2 w) <= eps) ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (u1 w) (L w)
      else 0 : W) : WT))) Z1 ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (u2 w) (L w)
      else 0 : W) : WT))) Z2 ->
  NW (Z1 - Z2) <= eps * kappa.
Proof.
move=> hEps hKappa hBound hZ1 hZ2.
pose g1 (z : X) := if pselect (N z = r) then u1 (- z) else 0.
pose g2 (z : X) := if pselect (N z = r) then u2 (- z) else 0.
have hg z : NU (g1 z - g2 z) <= eps.
  rewrite /g1 /g2; case: (pselect (N z = r))=> hz.
  - apply: hBound; by rewrite (real_seminorm_negate hN.1).
  - by rewrite subrr (real_seminorm_zero hNU.1).
have hShape (u : X -> U) (g : X -> U) :
    (forall w, N w = r -> g (0 - w) = u w) ->
    (fun w => ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (g (0 - w) - 0) (L w)
      else 0 : W) : WT)) =
    (fun w => ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (u w) (L w)
      else 0 : W) : WT)).
  move=> hgu; apply: funext=> w.
  case: (pselect (sphere r w))=> hw //.
  by rewrite subr0 (hgu w hw).
have hg1 w : N w = r -> g1 (0 - w) = u1 w.
  move=> hw; rewrite /g1 sub0r (real_seminorm_negate hN.1).
  case: (pselect (N w = r))=> [hy|hn]; first by rewrite opprK.
  by exfalso; exact: hn hw.
have hg2 w : N w = r -> g2 (0 - w) = u2 w.
  move=> hw; rewrite /g2 sub0r (real_seminorm_negate hN.1).
  case: (pselect (N w = r))=> [hy|hn]; first by rewrite opprK.
  by exfalso; exact: hn hw.
rewrite -(hShape _ _ hg1) in hZ1.
rewrite -(hShape _ _ hg2) in hZ2.
exact: (truncated_sphere_difference hNV hB hPair hKappa hg hZ1 hZ2).
Qed.

(** Source for [essential_sphere_term_bound]: Federer 5.2.8(1),
    p. 544, the estimate of the term with eps^(m-1+lambda). If chi
    satisfies h_delta(chi) <= beta, then the integral over the sphere of
    radius r of <chi(x-w)-chi(x), |w|^(-1) w_i K(w)> dH^(m-1) w has norm
    at most beta r^delta times the integral of |K| over that sphere. *)
Lemma essential_sphere_term_bound (i : 'I_m) (f : X -> U) (x : X)
    (r beta delta kappa : R) (Z : W) :
  0 < delta -> 0 <= beta ->
  (forall z z', NU (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  is_measure_subset_integral H (sphere r)
    (real_total_integrand (fun w => NV (L w))) kappa%:E ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (f (x-w) - f x) (L w)
      else 0 : W) : WT))) Z ->
  NW Z <= beta * real_power r delta * kappa.
Proof.
move=> hDelta hBeta hHolder hKappa hZ.
have hZero : (fun w => ((if pselect (sphere r w) then ((N w)^-1 * w i) *:
      B ((fun _ : X => (0 : U)) w) (L w) else 0 : W) : WT)) =
    (fun _ : X => (0 : WT)).
  apply: funext=> w; case: (pselect (sphere r w))=> _ //=.
  by rewrite (bil0l hB) scaler0.
have hZ0 := measure_vector_integral_zero hNW
  (@hausdorff_measure_is_measure R (inner_metric_space ip) (m-1)).
rewrite -hZero in hZ0.
have hEps : 0 <= beta * real_power r delta.
  exact: mulr_ge0 hBeta (real_power_nonnegative _ _).
have hBound w : N w = r -> NU ((f (x - w) - f x) - 0) <= beta * real_power r delta.
  move=> hw; rewrite subr0.
  have h := hHolder (x - w) x.
  have hxw : x - w - x = - w by rewrite addrAC subrr add0r.
  by rewrite hxw (real_seminorm_negate hN.1) hw in h.
have h := essential_sphere_term_difference (u1 := fun w => f (x - w) - f x)
  (u2 := fun _ => 0) hEps hKappa hBound hZ hZ0.
by rewrite subr0 in h.
Qed.

(** Source for [essential_sphere_kernel_integral_bound]: Federer 5.2.7,
    p. 542, and 5.2.8(1), p. 544. If K is essentially homogeneous of
    degree 1-m, then the integral of |K| over the sphere of radius r is
    at most |log r| beta + gamma, where beta and gamma are the integrals
    of |P| and |Q| over the unit sphere. The factors r^(m-1) of H^(m-1)
    and r^(1-m) of K cancel. *)
Lemma essential_sphere_kernel_integral_bound (P Q : X -> V) (r b c kappa : R) :
  (0 < m)%N -> 0 < r ->
  kernel_logarithmic_polynomial (1 - m%:R) P ->
  kernel_positively_homogeneous (1 - m%:R) Q ->
  (forall x, x != 0 -> L x = RealExponential.logarithm (N x) *: P x + Q x) ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (P x))) b%:E ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (Q x))) c%:E ->
  is_measure_subset_integral H (sphere r)
    (real_total_integrand (fun w => NV (L w))) kappa%:E ->
  kappa <= `|RealExponential.logarithm r| * b + c.
Proof.
move=> hm0 hr hP hQ hRep hb hc hKappa.
have hCon := kernel_sphere_contraction_integral hr hKappa.
have hBound := essential_kernel_sphere_integral_bound hNV hr hP hQ hRep hb hc hCon.
have hk : 0 < r ^+ (m-1) := exprn_gt0 _ hr.
have hPow : r ^+ (m-1) * real_power r (1 - m%:R) = 1.
  rewrite -(real_power_natural_exponent (m-1) (ltW hr)).
  rewrite -real_power_add_exponents_positive // natrB //.
  have -> : m%:R - 1%:R + (1 - m%:R) = 0 :> R by ring.
  exact: real_power_zero_exponent.
rewrite mulrC ler_pdivrMr // in hBound.
by rewrite mulrC mulrA hPow mul1r in hBound.
Qed.

(** Source for [essential_truncated_partial_continuous]: Federer 5.2.8,
    p. 544, closing remark, in the case of the degree 1-m. Let K be of
    class infinity on R^m \ {0} and essentially homogeneous of degree
    1-m, let chi be bounded with h_delta(chi) <= beta, 0 < delta < 1, and
    let g(x) = int_{B(0,rho)} <chi(x-w), K(w)> dL^m w. Then for each
    i in {1, ..., m} the partial derivative D_i g exists everywhere and
    is continuous. *)
Theorem essential_truncated_partial_continuous (i : 'I_m) (f : X -> U)
    (g : X -> W) (M beta delta rho : R) :
  (0 < m)%N -> 0 < rho -> 0 < delta < 1 ->
  norm_class_all_orders hN hNV punctured L ->
  is_essentially_homogeneous_kernel N (1 - m%:R) L ->
  (forall z, NU (f z) <= M) -> 0 <= beta ->
  (forall z z', NU (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNU) ->
  is_complete_metric_space WT ->
  is_bilinear_kernel_convolution hNW B f (cutoff L (ball rho)) g ->
  exists P : X -> W, norm_class_zero N NW setT P /\
    forall x, has_norm_partial_derivative NW g x i (P x).
Proof.
move=> hm0 hRho hDelta01 hK hHom hM hBeta hHolder hSU hSV hSW hCU hCW hg.
have [hDelta hDelta1] := andP hDelta01.
have hM0 : 0 <= M := le_trans (real_seminorm_nonnegative hNU.1 (f 0)) (hM 0).
have hf0 : norm_class_zero N NU (fun _ => True) f :=
  kernel_sphere_holder_class_zero hDelta hBeta hHolder.
have hMeasF := (continuous_euclidean_field_measurable_normed hNU hf0).1.
have hK0 : norm_class_zero N NV punctured L :=
  (norm_class_zeroP hN hNV punctured L).1 (hK 0%N).
have hDeg : 0 < m%:R + (1 - m%:R) :> R by rewrite addrCA subrr addr0 ltr01.
have hLocal := essential_kernel_compact_norm_integral hNV hm0 hDeg hK0 hHom.
have hMeasL := essential_kernel_measurable hNV hK0.
(* the convolutions g_eps with the annular cutoffs *)
have [alpha hAlpha] := truncated_ball_norm_integral rho hLocal.
pose F w := if pselect (N (w - 0) <= rho) then NV (L w) else 0.
have hCutNorm (A : set X) (hSub : A `<=` ball rho) w : NV (cutoff L A w) <= F w.
  rewrite /F; case: (pselect (A w))=> hw.
  - have hBall : N (0 - w) <= rho := hSub w hw.
    rewrite sub0r (real_seminorm_negate hN.1) in hBall.
    case: (pselect (N (w - 0) <= rho))=> hin; first exact: lexx.
    by exfalso; apply: hin; rewrite subr0.
  - rewrite (real_seminorm_zero hNV.1).
    case: (pselect (N (w - 0) <= rho))=> hin //.
    exact: real_seminorm_nonnegative hNV.1 _.
have hBalls r := @euclidean_distribution_measure_borel R m (ball r)
  (closed_borel_set (@metric_closed_ball_closed R T 0 r)).
have hAnn (e : R) :
    exists q, is_bilinear_kernel_convolution hNW B f (cutoff L (ball rho `\` ball e)) q.
  have [q [hq _]] := bounded_kernel_convolution_exists hB hPair
    (hCutNorm (ball rho `\` ball e) (fun _ h => h.1)) hAlpha hM0 hM
    (measure_measurable_difference hm (hBalls rho) (hBalls e))
    hMeasF hMeasL hSU hSV hSW hCW.
  by exists q.
have [ge hGe] := choice hAnn.
(* the partial derivative D_i K and its partial derivatives *)
have [D hD] := (norm_class_firstP hN hNV punctured L).1 (hK 1%N).
have hDAt x (hx : punctured x) := norm_class_one_differential hD hx.
pose Ki := fun x => D x (E i).
have [hKiC hKiHom hKiP] := essential_kernel_unit_degree_partial i hm0 hK hHom hDAt.
have [D2 hD2] := (norm_class_firstP hN hNV punctured Ki).1 (hKiC 1%N).
pose Kd (j : 'I_m) := fun w => D2 w (E j).
have hKd j w : w != 0 -> has_norm_partial_derivative NV Ki w j (Kd j w).
  by move=> hw; exact: (norm_differential_partial hN hNV
    (norm_class_one_differential hD2 hw) j).
have hSub : S `<=` punctured.
  move=> u hu; rewrite -(@real_norm_positive R X N hN.1 hN.2).
  by rewrite (_ : N u = 1) ?ltr01.
have hKd0 j : norm_class_zero N NV punctured (Kd j).
  apply: (norm_class_zeroP hN hNV punctured (Kd j)).1.
  exact: (actual_directional_derivative_class (k := 0%N) (E j) (hKiC 1%N)
    (fun x hx => norm_class_one_differential hD2 hx)).
have hCd j : exists c : R, is_measure_subset_integral H S
    (real_total_integrand (fun u => NV (Kd j u))) c%:E.
  exact: (kernel_sphere_profile_integral hNV hm0 hSub (hKd0 j)).
have [cf hcf] := choice hCd.
pose kappa1 := \sum_(j < m) `|cf j|.
have hKappa1 j c : is_measure_subset_integral H S
    (real_total_integrand (fun u => NV (Kd j u))) c%:E -> c <= kappa1.
  move=> hc.
  have [hcj] := measure_integral_unique hc (hcf j).
  rewrite hcj /kappa1 (bigD1 j) //=.
  apply: le_trans (ler_norm (cf j)) _.
  rewrite lerDl; exact: sumr_ge0.
have hKiC0 : norm_class_zero N NV punctured Ki :=
  (norm_class_zeroP hN hNV punctured Ki).1 (hKiC 0%N).
have [kappa0 hKappa0] := kernel_sphere_profile_integral hNV hm0 hSub hKiC0.
have hMean (a : {linear V -> R^o}) : is_continuous_real_functional hNV a ->
    is_measure_subset_integral H S (real_total_integrand (fun u => a (Ki u))) 0%:E.
  by move=> ha; exact: (essential_kernel_derivative_functional_mean_zero hm0 hK hHom hKiP ha).
(* 5.2.8(3) with K replaced by D_i K *)
have [G [Ae [_ [hAe [_ [_ [hAeG hGH]]]]]]] :=
  mean_zero_smooth_kernel_convolution (f := f) (K := Ki) (Kd := Kd) hB hPair
    hm0 hRho hDelta01 hKiC hKiHom hMean hKd hKappa0 hKappa1 hM0 hM hBeta hHolder
    hSU hSV hSW hCU hCW.
(* the sphere integrals with y = chi(x) *)
have hSph (p : R * X) : exists Z : W, 0 < p.1 ->
    is_measure_vector_integral H (partial_function_total (fun w =>
      ((if pselect (sphere p.1 w) then ((N w)^-1 * w i) *:
        B (f (p.2 - w) - f p.2) (L w) else 0 : W) : WT))) Z.
  case: (ltrP 0 p.1)=> hr.
  - have [Z hZ] := truncated_sphere_vector_integral_exists hNU hNV hB hPair
      i p.2 (f p.2) hm0 hr hK0 hf0 hM hSW hCW.
    by exists Z.
  - by exists 0.
have [Zf hZf] := choice hSph.
pose Ss (r : R) (x : X) := Zf (r, x).
have hSs r x : 0 < r -> is_measure_vector_integral H (partial_function_total (fun w =>
      ((if pselect (sphere r w) then ((N w)^-1 * w i) *:
        B (f (x - w) - f x) (L w) else 0 : W) : WT))) (Ss r x).
  by move=> hr; exact: (hZf (r, x) hr).
(* the formula of 5.2.8(1) for D_i g_eps *)
pose qe (e : R) (x : X) := Ae e x - Ss rho x + Ss e x.
pose q (x : X) := G x - Ss rho x.
have hd : 0 < rho / 2 by rewrite divr_gt0 // ltr0n.
have hDer : forall e, 0 < e <= rho / 2 -> forall x,
    has_norm_partial_derivative NW (ge e) x i (qe e x).
  move=> e /andP [he heh] x.
  have heR : e < rho by lra.
  have heR' : 0 < e <= rho by apply/andP; split; lra.
  have [A' [Sr' [Se' [hA' [hSr' [hSe' hD']]]]]] :=
    truncated_kernel_partial_unscaled hB hPair (Ki := Ki) x (f x) hm0 he heR hK
      hKiP hM hDelta hBeta hHolder hSU hSV hSW hCU hCW (hGe e).
  have hAE : A' = Ae e x := measure_vector_integral_unique hA' (hAe e heR' x).
  have hSrE : Sr' = Ss rho x := measure_vector_integral_unique hSr' (hSs rho x hRho).
  have hSeE : Se' = Ss e x := measure_vector_integral_unique hSe' (hSs e x he).
  by rewrite /qe -hAE -hSrE -hSeE.
have hPoint : forall x tolerance, 0 < tolerance -> exists d, 0 < d /\
    forall e, 0 < e <= d -> NW (ge e x - g x) < tolerance.
  move=> x tolerance hTol.
  have [d [hd0 [_ hb]]] := kernel_annular_convergence hNU hm0 hRho hB hPair hM0 hM
    hLocal hg (fun e _ => hGe e) hTol.
  by exists d; split=> // e he; exact: hb e he x.
(* the uniform estimate of D_i g_eps - D_i g *)
have [P [Q [hP [hQ hRep]]]] := hHom.
have [b [c [hb hc]]] :=
  essential_kernel_sphere_profile_coefficients hNV hm0 hK0 hP hRep.
pose C := beta * `|kappa0| / delta + beta * (`|b| + `|c|).
have hC : 0 <= C.
  apply: addr_ge0; first by rewrite divr_ge0 // ?mulr_ge0 // ltW.
  by rewrite mulr_ge0 // addr_ge0.
have hUnif : forall tolerance, 0 < tolerance -> exists d, 0 < d /\
    forall e, 0 < e <= d -> forall x, NW (qe e x - q x) < tolerance.
  move=> tolerance hTol.
  have [d0 [hd0 hb0]] := essential_holder_log_power_cutoff hC hDelta hTol.
  exists (Num.min d0 rho); split; first by rewrite lt_min hd0 hRho.
  move=> e /andP [he hed] x.
  have hed0 : e <= d0 by move: hed; rewrite le_min=> /andP [].
  have hedR : e <= rho by move: hed; rewrite le_min=> /andP [].
  have heR' : 0 < e <= rho by apply/andP.
  have hLess := hb0 e (introT andP (conj he hed0)).
  apply: le_lt_trans _ hLess.
  rewrite /qe /q essential_holder_rearrange_limit.
  apply: le_trans (real_seminorm_triangle hNW.1 _ _) _.
  have hA := hAeG e x heR'.
  have [ke hke] := truncated_sphere_kernel_norm_integral hNV hm0 he hK0.
  have hSe := essential_sphere_term_bound hDelta hBeta hHolder hke (hSs e x he).
  have hke' := essential_sphere_kernel_integral_bound hm0 he hP hQ hRep hb hc hke.
  set l := `|RealExponential.logarithm e|.
  set pe := real_power e delta.
  have hl : 0 <= l := normr_ge0 _.
  have hpe : 0 <= pe := real_power_nonnegative _ _.
  have hke2 : ke <= (l + 1) * (`|b| + `|c|).
    apply: le_trans hke' _.
    exact: (essential_holder_coefficient_bound b c hl).
  have hS2 : NW (Ss e x) <= beta * pe * ((l + 1) * (`|b| + `|c|)).
    apply: le_trans hSe _; apply: ler_wpM2l=> //.
    exact: mulr_ge0.
  have hA2 : NW (Ae e x - G x) <= beta * `|kappa0| / delta * (pe * (l + 1)).
    apply: le_trans hA _.
    exact: (essential_holder_kappa_bound kappa0 hBeta hpe hl hDelta).
  rewrite /C.
  move: hA2 hS2; move: (NW (Ae e x - G x)) (NW (Ss e x))=> a s ha hs.
  have hE : (beta * `|kappa0| / delta + beta * (`|b| + `|c|)) * (pe * (l + 1)) =
      beta * `|kappa0| / delta * (pe * (l + 1)) +
      beta * pe * ((l + 1) * (`|b| + `|c|)) by ring.
  rewrite hE; exact: lerD.
have hLim := partial_derivative_parametric_uniform_limit hNW hd hDer hPoint hUnif.
(* continuity of D_i g *)
exists q; split; last by move=> x; exact: hLim x.
move=> a _; split; first by exists 1; split.
move=> tolerance hTol.
have [kr hkr] := truncated_sphere_kernel_norm_integral hNV hm0 hRho hK0.
pose CG :=
  2 * m%:R * (kappa0 * (1 + delta^-1) + kappa1 * (1 - delta)^-1) * beta.
pose C1 := `|CG| + 2 * beta * `|kr| + 1.
have hC1 : 0 < C1.
  have h1 := normr_ge0 CG.
  have h2 : 0 <= 2 * beta * `|kr| by rewrite !mulr_ge0.
  rewrite /C1; move: h1 h2; move: (`|CG|) (2 * beta * `|kr|)=> u v.
  move=> *; lra.
have hT2 : 0 < tolerance / 2 by rewrite divr_gt0 // ltr0n.
have [d [hd0 hdb]] := holder_positive_power_cutoff hC1 hDelta hT2.
exists d; split=> // h _ hh.
have hPh := hdb (N h) (real_seminorm_nonnegative hN.1 h) (ltW hh).
set ph := real_power (N h) delta in hPh.
have hph : 0 <= ph := real_power_nonnegative _ _.
rewrite /q essential_holder_rearrange_difference.
apply: le_lt_trans (real_seminorm_triangle hNW.1 _ _) _.
rewrite (real_seminorm_negate hNW.1).
have hG1 : NW (G (a + h) - G a) <= `|CG| * ph.
  apply: le_trans (hGH a h) _; apply: ler_wpM2r=> //; exact: ler_norm.
have hEps : 0 <= 2 * beta * ph by rewrite !mulr_ge0 // ler0n.
have hDiffS w : N w = rho -> NU ((f (a + h - w) - f (a + h)) - (f (a - w) - f a))
    <= 2 * beta * ph.
  move=> _.
  rewrite essential_holder_rearrange_difference.
  apply: le_trans (real_seminorm_triangle hNU.1 _ _) _.
  rewrite (real_seminorm_negate hNU.1).
  have h1 := hHolder (a + h - w) (a - w).
  have h2 := hHolder (a + h) a.
  have hw1 : a + h - w - (a - w) = h.
    by rewrite opprB addrA subrK addrAC subrr add0r.
  have hw2 : a + h - a = h by rewrite addrAC subrr add0r.
  rewrite hw1 -/ph in h1; rewrite hw2 -/ph in h2.
  have h3 := lerD h1 h2.
  by rewrite -mulrDl -mulr2n -mulr_natl in h3.
have hS1 := essential_sphere_term_difference
  (u1 := fun w => f (a + h - w) - f (a + h)) (u2 := fun w => f (a - w) - f a)
  hEps hkr hDiffS (hSs rho (a + h) hRho) (hSs rho a hRho).
have hS2 : NW (Ss rho (a + h) - Ss rho a) <= 2 * beta * `|kr| * ph.
  apply: le_trans hS1 _.
  have hk : 2 * beta * ph * kr <= 2 * beta * ph * `|kr| :=
    ler_wpM2l hEps (ler_norm kr).
  apply: le_trans hk _.
  by rewrite -!mulrA [ph * _]mulrC.
have hSum := lerD hG1 hS2.
apply: le_lt_trans hSum _.
have hC1ph : (`|CG| + 2 * beta * `|kr|) * ph <= C1 * ph.
  by apply: ler_wpM2r=> //; rewrite /C1 lerDl ler01.
move: hC1ph hPh hT2; rewrite mulrDl.
move: (`|CG| * ph) (2 * beta * `|kr| * ph) (C1 * ph)=> u v w.
move=> *; lra.
Qed.
End EssentialKernelHolderClassTruncated.
