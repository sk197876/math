(** Federer (1969), 5.2.8(3), p. 543, with the proof on p. 544: if
    lambda = -m and int_{S^(m-1)} K dH^(m-1) = 0, then
    g(x) = int_{B(0,rho)} <chi(x-w) - chi(x), K(w)> dL^m w,
    |g(x)| <= kappa_0 beta rho^delta / delta and
    h_delta(g) <= 2m [kappa_0 (1 + delta^(-1)) + kappa_1 (1-delta)^(-1)] beta.
    The estimate of the partial derivatives of g_eps is supplied by
    5.2.8(1) with m + lambda + delta - 1 = delta - 1 <> 0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations TensorUP EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  CompleteMetricUP VectorDaniellHypotheses NormClassOneUP NormRegularity
  NormPartialDerivative RealPower EuclideanLebesgueDimensions MetricClosedBalls
  HausdorffMeasure MeasureIntegralUP MeasureSubsetIntegral PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension SummableRealFunctionUP
  ContinuousRealFunctional MeasureVectorIntegralUP EssentialHomogeneityUP
  EssentialKernelConvolutionUP EssentialKernelSphereProfileIntegral
  HomogeneousAnnulusPolar Hom FiniteCoordinates FiniteNormMetricPolish
  HomSpaceTopology HomSpaceNormTopology EssentialKernelOperatorConvolution
  KernelDerivativeMeanZeroHomogeneity TruncatedKernelPartialScaled
  MeanZeroKernelHolder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MeanZeroKernelFinal.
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
Local Notation punctured := (fun x : X => is_true (x != 0)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Variables (f : X -> U) (K : X -> V) (Kd : 'I_m -> X -> V).
Local Notation Um := (real_norm_metric_space hNU).
Local Notation Wm := (real_norm_metric_space hNW).
Local Notation cut A := (fun w => if pselect (A w) then K w else 0).

(** Source for [mean_zero_final_sphere_punctured]: Federer 5.2.8,
    p. 542. The unit sphere S^(m-1) lies in R^m - {0}. *)
Local Lemma mean_zero_final_sphere_punctured : S `<=` punctured.
Proof.
move=> u hu; apply/negP=> /eqP hu0; move: hu.
by rewrite /= hu0 (real_seminorm_zero hN.1) => /esym/eqP; rewrite oner_eq0.
Qed.

(** Source for [mean_zero_kernel_final_derivative_bound]: Federer
    5.2.8(1), p. 543, in the case lambda = -m of 5.2.8(3): for
    0 < eps < rho the truncated convolution g_eps has partial
    derivatives, and
    |D_i g_eps(x)| <= [kappa_0 + kappa_1 |delta - 1|^(-1)] beta
      (rho^(delta-1) + eps^(delta-1)),
    written with m + lambda + delta - 1 in place of delta - 1. Here
    kappa_1 bounds the H^(m-1) integral of |D_j K| over the unit
    sphere for every j. *)
Lemma mean_zero_kernel_final_derivative_bound delta beta M kappa0 kappa1 rho :
  (0 < m)%N -> 0 < delta < 1 ->
  norm_class_all_orders hN hNV punctured K ->
  kernel_positively_homogeneous (- m%:R) K ->
  (forall j w, w != 0 -> has_norm_partial_derivative NV K w j (Kd j w)) ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa0%:E ->
  (forall j c, is_measure_subset_integral H S
    (real_total_integrand (fun u => NV (Kd j u))) c%:E -> c <= kappa1) ->
  (forall x, NU (f x) <= M) -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space Um ->
  is_complete_metric_space Wm ->
  forall e, 0 < e < rho -> forall q : X -> W,
    is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) q ->
    forall x i, exists v : W, has_norm_partial_derivative NW q x i v /\
      NW v <= (kappa0 + kappa1 * `|m%:R + - m%:R + delta - 1|^-1) * beta *
        (real_power rho (m%:R + - m%:R + delta - 1) +
          real_power e (m%:R + - m%:R + delta - 1)).
Proof.
move=> hDim /andP [hd0 hd1] hK hHom hKd hk0 hk1 hM hBeta hHolder.
move=> hSU hSV hSW hCU hCW e /andP [he heR] q hq x i.
have [A [Zr [Ze [_ [_ [_ hv]]]]]] := truncated_kernel_partial_scaled hB hPair
  x (f x) hDim he heR hK hHom (hKd i) hM hd0 hBeta hHolder hSU hSV hSW hCU hCW hq.
eexists; split; first exact hv.
have hs : m%:R + - m%:R + delta - 1 != 0.
  rewrite addrN add0r subr_eq0; apply/eqP=> h; move: hd1; rewrite h ltxx.
  by [].
exact: (truncated_kernel_partial_bound hB hPair hDim he heR hK hHom (hKd i)
  hM hd0 hBeta hHolder hSU hSV hSW hCU hCW hq hk0 (hk1 i) hs hv).
Qed.

(** Source for [mean_zero_smooth_kernel_convolution]: Federer
    5.2.8(3), p. 543, with the proof on p. 544. Let K be of class
    infinity on R^m - {0}, positively homogeneous of degree -m, with
    int_{S^(m-1)} K dH^(m-1) = 0 (each continuous linear functional of
    K has integral 0 over the sphere), with partial derivatives
    D_j K = Kd j, and let kappa_0 be the H^(m-1) integral of |K| over
    the unit sphere and kappa_1 a bound of the H^(m-1) integrals of
    |D_j K| over the unit sphere; Federer's kappa_1, the integral of
    ||DK||, is such a bound. Then g_eps exists for 0 < eps <= rho,
    g_eps(x) = int_{B(0,rho)-B(0,eps)} <chi(x-w) - chi(x), K(w)> dL^m w,
    g(x) = int_{B(0,rho)} <chi(x-w) - chi(x), K(w)> dL^m w,
    |g(x)| <= kappa_0 beta rho^delta / delta,
    |g_eps(x) - g(x)| <= beta kappa_0 eps^delta / delta and
    h_delta(g) <= 2m [kappa_0 (1 + delta^(-1)) + kappa_1 (1-delta)^(-1)] beta. *)
Theorem mean_zero_smooth_kernel_convolution delta beta M kappa0 kappa1 rho :
  (0 < m)%N -> 0 < rho -> 0 < delta < 1 ->
  norm_class_all_orders hN hNV punctured K ->
  kernel_positively_homogeneous (- m%:R) K ->
  (forall a : {linear V -> R^o}, is_continuous_real_functional hNV a ->
    is_measure_subset_integral H S (real_total_integrand (fun x => a (K x))) 0%:E) ->
  (forall j w, w != 0 -> has_norm_partial_derivative NV K w j (Kd j w)) ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa0%:E ->
  (forall j c, is_measure_subset_integral H S
    (real_total_integrand (fun u => NV (Kd j u))) c%:E -> c <= kappa1) ->
  0 <= M -> (forall x, NU (f x) <= M) ->
  0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space Um ->
  is_complete_metric_space Wm ->
  exists g : X -> W, exists ge : R -> X -> W,
    (forall e, 0 < e <= rho ->
      is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) (ge e)) /\
    (forall e, 0 < e <= rho -> forall x,
      is_measure_vector_integral mu
        (partial_function_total (fun w =>
          (B (f (x-w) - f x) (cut (ball rho `\` ball e) w) : Wm))) (ge e x)) /\
    (forall x, is_measure_vector_integral mu
      (partial_function_total (fun w =>
        (B (f (x-w) - f x) (cut (ball rho) w) : Wm))) (g x)) /\
    (forall x, NW (g x) <= kappa0 * beta * real_power rho delta / delta) /\
    (forall e x, 0 < e <= rho ->
      NW (ge e x - g x) <= beta * kappa0 * real_power e delta / delta) /\
    (forall x h, NW (g (x + h) - g x) <=
      2 * m%:R * (kappa0 * (1 + delta^-1) + kappa1 * (1 - delta)^-1) * beta *
        real_power (N h) delta).
Proof.
move=> hDim hRho hDelta hK hHom hSphere hKd hk0 hk1 hM hInput hBeta hHolder.
move=> hSU hSV hSW hCU hCW.
have hK0 : norm_class_zero N NV punctured K :=
  (norm_class_zeroP hN hNV punctured K).1 (hK 0%N).
have hKd0 := kernel_partial_derivative_smooth_class_zero hK (hKd (Ordinal hDim)).
have [c hc] := kernel_sphere_profile_integral hNV hDim
  mean_zero_final_sphere_punctured hKd0.
have hk1N : 0 <= kappa1 :=
  le_trans (sphere_norm_integral_nonnegative hNV hc) (hk1 _ _ hc).
exact: (mean_zero_kernel_convolution hB hPair hDim hRho hDelta hK0 hHom hSphere
  hk0 hM hInput hBeta hHolder hk1N hSU hSV hSW hCW
  (mean_zero_kernel_final_derivative_bound hDim hDelta hK hHom hKd hk0 hk1 hInput
    hBeta hHolder hSU hSV hSW hCU hCW)).
Qed.
End MeanZeroKernelFinal.

Section MeanZeroFinalOperator.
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
Variables (f : X -> Y) (K : X -> Z) (Kd : 'I_m -> X -> Z).
Local Notation cut A := (fun w => if pselect (A w) then K w else 0).

(** Source for [federer_5_2_8_3]: Federer 5.2.8(3), p. 543, with the
    proof on p. 544, for chi : R^m -> R^(n-m) and
    K : R^m - {0} -> Hom(R^(n-m), R^(n-m)) of class infinity with the
    operator norm and the pairing <y, z> = z(y); here q = n-m. The
    number kappa_0 is the H^(m-1) integral of ||K|| over S^(m-1), and
    kappa_1 bounds the integrals of ||D_j K|| over S^(m-1) for
    j = 1, ..., m; Federer's kappa_1 = int ||DK|| dH^(m-1) is such a
    bound. The conclusions: g_eps(x) and
    g(x) = int_{B(0,rho)} <chi(x-w) - chi(x), K(w)> dL^m w,
    |g(x)| <= kappa_0 beta rho^delta / delta, the convergence of g_eps
    to g, and
    h_delta(g) <= 2m [kappa_0 (1 + delta^(-1)) + kappa_1 (1-delta)^(-1)] beta. *)
Theorem federer_5_2_8_3 delta beta M kappa0 kappa1 rho :
  (0 < m)%N -> 0 < rho -> 0 < delta < 1 ->
  norm_class_all_orders hN hNZ (fun x : X => is_true (x != 0)) K ->
  kernel_positively_homogeneous (- m%:R) K ->
  (forall a : {linear Z -> R^o}, is_continuous_real_functional hNZ a ->
    is_measure_subset_integral H S (real_total_integrand (fun x => a (K x))) 0%:E) ->
  (forall j w, w != 0 -> has_norm_partial_derivative NZ K w j (Kd j w)) ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NZ (K x))) kappa0%:E ->
  (forall j c, is_measure_subset_integral H S
    (real_total_integrand (fun u => NZ (Kd j u))) c%:E -> c <= kappa1) ->
  0 <= M -> (forall x, NY (f x) <= M) ->
  0 <= beta ->
  (forall x y, NY (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  exists g : X -> Y, exists ge : R -> X -> Y,
    (forall e, 0 < e <= rho ->
      is_bilinear_kernel_convolution hNY apply_operator f
        (cut (ball rho `\` ball e)) (ge e)) /\
    (forall e, 0 < e <= rho -> forall x,
      is_measure_vector_integral mu
        (partial_function_total (fun w =>
          ((cut (ball rho `\` ball e) w) (f (x-w) - f x) :
            real_norm_metric_space hNY))) (ge e x)) /\
    (forall x, is_measure_vector_integral mu
      (partial_function_total (fun w =>
        ((cut (ball rho) w) (f (x-w) - f x) : real_norm_metric_space hNY))) (g x)) /\
    (forall x, NY (g x) <= kappa0 * beta * real_power rho delta / delta) /\
    (forall e x, 0 < e <= rho ->
      NY (ge e x - g x) <= beta * kappa0 * real_power e delta / delta) /\
    (forall x h, NY (g (x + h) - g x) <=
      2 * m%:R * (kappa0 * (1 + delta^-1) + kappa1 * (1 - delta)^-1) * beta *
        real_power (N h) delta).
Proof.
move=> hDim hRho hDelta hK hHom hSphere hKd hKappa hk1 hM hBound hBeta hHolder.
have [k [basis hBasis]] :=
  hom_space_finite_basis (@coordinate_basisP R q) (@coordinate_basisP R q).
have hSepY := @finite_norm_metric_separable R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hSepZ := @finite_norm_metric_separable R Z NZ hNZ k basis hBasis.
have hComplete := @finite_norm_metric_complete R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hPair (u : Y) (z : Z) : NY (z u) <= NY u * NZ z.
  by rewrite mulrC; exact: hom_operator_norm_bound.
exact: (@mean_zero_smooth_kernel_convolution R m Y Z Y NY NZ NY hNY hNZ hNY
  apply_operator (@euclidean_kernel_evaluation_bound R q).1 hPair f K Kd
  delta beta M kappa0 kappa1 rho hDim hRho hDelta hK hHom hSphere hKd hKappa hk1
  hM hBound hBeta hHolder hSepY hSepZ hSepY hComplete hComplete).
Qed.
End MeanZeroFinalOperator.
