(** Federer (1969), 5.2.8(3), p. 543, with the proof on p. 544: if
    lambda = -m and int_{S^(m-1)} K dH^(m-1) = 0, then
    g(x) = int_{B(0,rho)} <chi(x-w) - chi(x), K(w)> dL^m w,
    |g(x)| <= kappa_0 beta rho^delta / delta and
    h_delta(g) <= 2m [kappa_0 (1 + delta^(-1)) + kappa_1 (1-delta)^(-1)] beta.
    The estimate of the partial derivatives of g_eps from 5.2.8(1) is a
    hypothesis, stated for every truncated convolution. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations TensorUP EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  CompleteMetricUP VectorDaniellHypotheses NormClassOneUP NormPartialDerivative
  RealPower EuclideanLebesgueDimensions MetricClosedBalls HausdorffMeasure
  MeasureIntegralUP MeasureSubsetIntegral PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension SummableRealFunctionUP ContinuousRealFunctional
  MeasureVectorIntegralUP EssentialHomogeneityUP EssentialKernelConvolutionUP
  HomogeneousAnnulusPolar HomogeneousAnnulusPolarVector
  MeanZeroKernelHolderStep MeanZeroKernelAnnulus MeanZeroKernelSingular
  Hom FiniteCoordinates FiniteNormMetricPolish HomSpaceTopology HomSpaceNormTopology
  EssentialKernelOperatorConvolution.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MeanZeroKernelHolder.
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
Variables (f : X -> U) (K : X -> V).
Local Notation Vm := (real_norm_metric_space hNV).
Local Notation Wm := (real_norm_metric_space hNW).
Local Notation cut A := (fun w => if pselect (A w) then K w else 0).

(** Source for [mean_zero_kernel_convolution]: Federer 5.2.8(3),
    p. 543, with the proof on p. 544. For lambda = -m and
    int_{S^(m-1)} K dH^(m-1) = 0 (each continuous linear functional of
    K has integral 0 over the sphere): g_eps exists for 0 < eps <= rho,
    g_eps(x) = int_{B(0,rho)-B(0,eps)} <chi(x-w) - chi(x), K(w)> dL^m w,
    g(x) = int_{B(0,rho)} <chi(x-w) - chi(x), K(w)> dL^m w,
    |g(x)| <= kappa_0 beta rho^delta / delta,
    |g_eps(x) - g(x)| <= beta kappa_0 eps^delta / delta, and, if the
    partial derivatives of every g_eps with 0 < eps < rho satisfy the
    estimate of 5.2.8(1),
    h_delta(g) <= 2m [kappa_0 (1 + delta^(-1)) + kappa_1 (1-delta)^(-1)] beta. *)
Theorem mean_zero_kernel_convolution delta beta M kappa0 kappa1 rho :
  (0 < m)%N -> 0 < rho -> 0 < delta < 1 ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous (- m%:R) K ->
  (forall a : {linear V -> R^o}, is_continuous_real_functional hNV a ->
    is_measure_subset_integral H S (real_total_integrand (fun x => a (K x))) 0%:E) ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa0%:E ->
  0 <= M -> (forall x, NU (f x) <= M) ->
  0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  0 <= kappa1 ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space Wm ->
  (forall e, 0 < e < rho -> forall q : X -> W,
    is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) q ->
    forall x i, exists v : W, has_norm_partial_derivative NW q x i v /\
      NW v <= (kappa0 + kappa1 * `|m%:R + - m%:R + delta - 1|^-1) * beta *
        (real_power rho (m%:R + - m%:R + delta - 1) +
          real_power e (m%:R + - m%:R + delta - 1))) ->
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
move=> hDim hRho hDelta hK hHom hSphere hKappa hM hInput hBeta hHolder hk1.
move=> hSU hSV hSW hComplete hDer.
have /andP [hd0 _] := hDelta.
have hk0 := sphere_norm_integral_nonnegative hNV hKappa.
have hAnn e : exists q : X -> W, 0 < e <= rho ->
    is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) q.
  case: (boolP (0 < e <= rho))=> [/andP [he her]|hn].
  - have [q hq] := mean_zero_kernel_truncated_exists hB hPair hDim he her hK hHom
      hM hInput hd0 hBeta hHolder hSU hSV hSW hComplete.
    by exists q.
  - by exists (fun _ => 0)=> h; case/negP: hn.
have [ge hGe] := choice hAnn.
have [g hg] := mean_zero_kernel_singular_integral hB hPair hDim hRho hd0 hBeta
  hHolder hK hHom hKappa hSU hSV hSW hComplete.
have hgI x := (hg x).1.
have hUnif := mean_zero_kernel_uniform_convergence hB hPair hDim hd0 hBeta hHolder
  hK hHom hSphere hKappa hSU hSV hSW hComplete hgI hGe.
have hZero x : ge rho x = 0.
  have hrr : 0 < rho <= rho by rewrite hRho lexx.
  exact: (mean_zero_kernel_truncated_empty hB (hGe rho hrr) x).
have hDerGe e : 0 < e < rho -> forall x i, exists v : W,
    has_norm_partial_derivative NW (ge e) x i v /\
    NW v <= (kappa0 + kappa1 * `|m%:R + - m%:R + delta - 1|^-1) * beta *
      (real_power rho (m%:R + - m%:R + delta - 1) +
        real_power e (m%:R + - m%:R + delta - 1)).
  move=> /andP [he her].
  have hee : 0 < e <= rho by rewrite he ltW.
  exact: (hDer e (introT andP (conj he her)) (ge e) (hGe e hee)).
exists g, ge.
split; first exact hGe.
split.
  move=> e /andP [he her] x.
  exact: (mean_zero_kernel_truncated_difference hB hPair hDim he her hK hHom
    hSphere hSU hSV hSW hComplete (hGe e (introT andP (conj he her))) x).
split; first exact hgI.
split; first by move=> x; exact: (hg x).2.
split; first exact hUnif.
exact: (mean_zero_kernel_holder_estimate hNW hDim hDelta hBeta hk0 hk1 hRho
  hUnif hZero hDerGe).
Qed.

(** Source for [mean_zero_kernel_convolution_vector]: Federer
    5.2.8(3), p. 543, with the hypothesis int_{S^(m-1)} K dH^(m-1) = 0
    stated as a vector integral in the sense of 2.4.12, p. 87. *)
Corollary mean_zero_kernel_convolution_vector delta beta M kappa0 kappa1 rho :
  (0 < m)%N -> 0 < rho -> 0 < delta < 1 ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous (- m%:R) K ->
  is_measure_vector_integral H
    (partial_function_zero_extension (0 : Vm) S
      (partial_function_total (fun x => (K x : Vm)))) 0 ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NV (K x))) kappa0%:E ->
  0 <= M -> (forall x, NU (f x) <= M) ->
  0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  0 <= kappa1 ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space Wm ->
  (forall e, 0 < e < rho -> forall q : X -> W,
    is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) q ->
    forall x i, exists v : W, has_norm_partial_derivative NW q x i v /\
      NW v <= (kappa0 + kappa1 * `|m%:R + - m%:R + delta - 1|^-1) * beta *
        (real_power rho (m%:R + - m%:R + delta - 1) +
          real_power e (m%:R + - m%:R + delta - 1))) ->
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
move=> hDim hRho hDelta hK hHom hSphere.
exact: (mean_zero_kernel_convolution hDim hRho hDelta hK hHom
  (sphere_vector_integral_functionals hSphere)).
Qed.
End MeanZeroKernelHolder.

Section MeanZeroOperatorConvolution.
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
Variables (f : X -> Y) (K : X -> Z).
Local Notation cut A := (fun w => if pselect (A w) then K w else 0).

(** Source for [federer_5_2_8_mean_zero]: Federer 5.2.8(3), p. 543,
    with the proof on p. 544, for chi : R^m -> R^(n-m) and
    K : R^m - {0} -> Hom(R^(n-m), R^(n-m)) with the operator norm and the
    pairing <y, z> = z(y); here q = n-m. *)
Theorem federer_5_2_8_mean_zero delta beta M kappa0 kappa1 rho :
  (0 < m)%N -> 0 < rho -> 0 < delta < 1 ->
  norm_class_zero N NZ (fun x : X => is_true (x != 0)) K ->
  kernel_positively_homogeneous (- m%:R) K ->
  (forall a : {linear Z -> R^o}, is_continuous_real_functional hNZ a ->
    is_measure_subset_integral H S (real_total_integrand (fun x => a (K x))) 0%:E) ->
  is_measure_subset_integral H S (real_total_integrand (fun x => NZ (K x))) kappa0%:E ->
  0 <= M -> (forall x, NY (f x) <= M) ->
  0 <= beta ->
  (forall x y, NY (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  0 <= kappa1 ->
  (forall e, 0 < e < rho -> forall g : X -> Y,
    is_bilinear_kernel_convolution hNY apply_operator f
      (cut (ball rho `\` ball e)) g ->
    forall x i, exists v : Y, has_norm_partial_derivative NY g x i v /\
      NY v <= (kappa0 + kappa1 * `|m%:R + - m%:R + delta - 1|^-1) * beta *
        (real_power rho (m%:R + - m%:R + delta - 1) +
          real_power e (m%:R + - m%:R + delta - 1))) ->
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
move=> hDim hRho hDelta hK hHom hSphere hKappa hM hBound hBeta hHolder hk1 hDer.
have [k [basis hBasis]] :=
  hom_space_finite_basis (@coordinate_basisP R q) (@coordinate_basisP R q).
have hSepY := @finite_norm_metric_separable R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hSepZ := @finite_norm_metric_separable R Z NZ hNZ k basis hBasis.
have hComplete := @finite_norm_metric_complete R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hPair (u : Y) (z : Z) : NY (z u) <= NY u * NZ z.
  by rewrite mulrC; exact: hom_operator_norm_bound.
exact: (@mean_zero_kernel_convolution R m Y Z Y NY NZ NY hNY hNZ hNY
  apply_operator (@euclidean_kernel_evaluation_bound R q).1 hPair f K
  delta beta M kappa0 kappa1 rho hDim hRho hDelta hK hHom hSphere hKappa
  hM hBound hBeta hHolder hk1 hSepY hSepZ hSepY hComplete hDer).
Qed.
End MeanZeroOperatorConvolution.
