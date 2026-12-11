(** Federer (1969), 5.2.8(4), p. 543, with the proof on p. 544: if
    lambda > 1-m, i in {1,...,m} and x in R^m, then
      D_i g(x) = int_{B(0,rho)} <chi(x-w), D_i K(w)> dL^m w
        - rho^(m-1+lambda) int_{S^(m-1)} <chi(x-rho u), u_i K(u)> dH^(m-1) u.
    The first display of 5.2.8(1) with y = 0 expresses D_i g_eps(x);
    5.2.8(2) with K, lambda, kappa_0 replaced by D_i K, lambda-1,
    kappa_1 gives the uniform convergence of the annular integrals, the
    term with eps^(m-1+lambda) tends to 0 uniformly, and D_i g_eps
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
  MeasureIntegralUP MeasureSubsetIntegral HausdorffMeasure
  MeasureVectorIntegralUP ContinuousRealFunctional
  EssentialHomogeneityUP EssentialKernelConvolutionUP
  EssentialKernelOperatorConvolution
  KernelSphereVectorIntegral KernelDerivativeMeanZeroHomogeneity
  HomogeneousTruncatedConvolution TruncatedKernelPartialScaled
  PartialDerivativeUniformLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HomogeneousSingularDerivative.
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

(** Source for [homogeneous_singular_derivative]: Federer 5.2.8(4),
    p. 543, with the proof on p. 544. Let K be of class infinity on
    R^m \ {0}, positively homogeneous of degree lambda > 1-m, with
    partial derivatives D_i K, and let chi be bounded and Hölder
    continuous with exponent 0 < delta < 1. Then the singular integral
    g, the integral over B(0,rho) of <chi(x-w), K(w)> as in 5.2.8(2),
    satisfies, for i in {1,...,m} and x in R^m,
      D_i g(x) = int_{B(0,rho)} <chi(x-w), D_i K(w)> dL^m w
        - rho^(m-1+lambda) int_{S^(m-1)} <chi(x-rho u), u_i K(u)> dH^(m-1) u. *)
Theorem homogeneous_singular_derivative (K : X -> V) (Ki : 'I_m -> X -> V)
    (f : X -> U) (lambda M beta delta rho : R) :
  (0 < m)%N -> 1 - m%:R < lambda -> 0 < rho -> 0 < delta < 1 ->
  norm_class_all_orders hN hNV punctured K ->
  kernel_positively_homogeneous lambda K ->
  (forall (i : 'I_m) w, w != 0 -> has_norm_partial_derivative NV K w i (Ki i w)) ->
  (forall z, NU (f z) <= M) ->
  0 <= beta ->
  (forall z z', NU (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNU) ->
  is_complete_metric_space WT ->
  exists g : X -> W,
    is_bilinear_kernel_convolution hNW B f (cutoff K (ball rho)) g /\
    forall (i : 'I_m) (x : X), exists A Zrho : W,
      is_measure_vector_integral mu (partial_function_total (fun w =>
        (B (f (x-w)) (cutoff (Ki i) (ball rho) w) : WT))) A /\
      is_measure_vector_integral H (partial_function_total (fun u : X =>
        ((if pselect (S u) then u i *: B (f (x - rho *: u)) (K u) else 0 : W)
          : WT))) Zrho /\
      has_norm_partial_derivative NW g x i
        (A - real_power rho ((m-1)%N%:R + lambda) *: Zrho).
Proof.
move=> hm0 hLambda hRho hDelta01 hK hHom hKi hM hBeta hHolder.
move=> hSU hSV hSW hCU hCW.
have hM0 : 0 <= M := le_trans (real_seminorm_nonnegative hNU.1 (f 0)) (hM 0).
have hDelta : 0 < delta by case/andP: hDelta01.
have hK0 : norm_class_zero N NV punctured K :=
  (norm_class_zeroP hN hNV punctured K).1 (hK 0%N).
have hDeg : 0 < m%:R + lambda by lra.
have [gamma [g [ge [hGamma [hg [hge [_ [_ hgConv]]]]]]]] :=
  @homogeneous_truncated_kernel_convolution R m U V W NU NV NW hNU hNV hNW
    B hB hPair f K lambda rho delta M beta hm0 hDeg hRho hDelta01 hK0 hHom
    hM0 hM hBeta hHolder hSU hSV hSW hCW.
exists g; split; first exact hg.
move=> i.
pose s := (m-1)%N%:R + lambda.
have hs : 0 < s by rewrite /s natrB //; lra.
(* 5.2.8(2) with K, lambda, kappa_0 replaced by D_i K, lambda-1, kappa_1 *)
have hKi0 := kernel_partial_derivative_smooth_class_zero hK (hKi i).
have hKiHom := kernel_partial_derivative_homogeneous hNV hHom (hKi i).
have hDeg1 : 0 < m%:R + (lambda - 1) by lra.
have [_ [Ab [Ae [_ [hAb [hAe [_ [_ hAConv]]]]]]]] :=
  @homogeneous_truncated_kernel_convolution R m U V W NU NV NW hNU hNV hNW
    B hB hPair f (Ki i) (lambda - 1) rho delta M beta hm0 hDeg1 hRho hDelta01
    hKi0 hKiHom hM0 hM hBeta hHolder hSU hSV hSW hCW.
(* the unit-sphere integrals of <chi(x - r u), u_i K(u)> *)
have hf0 : norm_class_zero N NU (fun _ => True) f :=
  kernel_sphere_holder_class_zero hDelta hBeta hHolder.
pose C0 := (M + NU 0) * gamma.
have hZex : forall p : R * X, exists z : W,
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: B (f (p.2 - p.1 *: u) - 0) (K u) else 0 : W)
        : WT))) z /\ NW z <= C0.
  move=> [r x].
  have [z [hz [hzB _]]] := @kernel_sphere_vector_integral_bounded R m (m-1)
    U V W NU NV NW hNU hNV hNW B hB hPair f K x 0 r M gamma i hf0 hK0 hM
    hGamma hSW hCW.
  by exists z.
have [Zf hZf] := choice hZex.
pose Zs (r : R) (x : X) := Zf (r, x).
have hZs (r : R) (x : X) :
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: B (f (x - r *: u) - 0) (K u) else 0 : W)
        : WT))) (Zs r x) /\ NW (Zs r x) <= C0 := hZf (r, x).
have hC0 : 0 <= C0.
  exact: le_trans (real_seminorm_nonnegative hNW.1 (Zs 0 0)) (hZs 0 0).2.
(* D_i g_eps by 5.2.8(1) with y = 0 *)
pose qe (e : R) (x : X) :=
  Ae e x - real_power rho s *: Zs rho x + real_power e s *: Zs e x.
pose q (x : X) := Ab x - real_power rho s *: Zs rho x.
have hd : 0 < rho / 2 by rewrite divr_gt0.
have hDer : forall e, 0 < e <= rho / 2 -> forall x,
    has_norm_partial_derivative NW (ge e) x i (qe e x).
  move=> e /andP [he heh] x.
  have heR : e < rho by lra.
  have heR' : 0 <= e <= rho by apply/andP; split; lra.
  have [A' [Zr' [Ze' [hA' [hZr' [hZe' hD]]]]]] :=
    @truncated_kernel_partial_scaled R m U V W NU NV NW hNU hNV hNW B hB hPair
      i K (Ki i) f (ge e) lambda M beta delta e rho x 0 hm0 he heR hK hHom
      (hKi i) hM hDelta hBeta hHolder hSU hSV hSW hCU hCW (hge e heR').
  have hEq : (fun w : X => (B (f (x-w) - 0)
        (cutoff (Ki i) (ball rho `\` ball e) w) : WT)) =
      (fun w : X => (B (f (x-w)) (cutoff (Ki i) (ball rho `\` ball e) w) : WT)).
    by apply: funext=> w; rewrite subr0.
  rewrite hEq in hA'.
  have hAE : A' = Ae e x := measure_vector_integral_unique hA' (hAe e heR' x).
  have hZrE : Zr' = Zs rho x := measure_vector_integral_unique hZr' (hZs rho x).1.
  have hZeE : Ze' = Zs e x := measure_vector_integral_unique hZe' (hZs e x).1.
  by rewrite /qe -hAE -hZrE -hZeE.
have hPoint : forall x tolerance, 0 < tolerance -> exists d, 0 < d /\
    forall e, 0 < e <= d -> NW (ge e x - g x) < tolerance.
  move=> x tolerance hTol; have [d [hd0 [_ hb]]] := hgConv tolerance hTol.
  by exists d; split=> // e he; exact: hb e he x.
have hUnif : forall tolerance, 0 < tolerance -> exists d, 0 < d /\
    forall e, 0 < e <= d -> forall x, NW (qe e x - q x) < tolerance.
  move=> tolerance hTol.
  have hTol2 : 0 < tolerance / 2 by rewrite divr_gt0.
  have [d1 [hd1 [_ hb1]]] := hAConv (tolerance / 2) hTol2.
  have hC1 : 0 < C0 + 1 by lra.
  have [d2 [hd2 hb2]] :=
    @holder_positive_power_cutoff R (C0 + 1) s (tolerance / 2) hC1 hs hTol2.
  exists (Num.min d1 d2); split; first by rewrite lt_min hd1 hd2.
  move=> e /andP [he hed] x.
  have hed1 : e <= d1 by move: hed; rewrite le_min=> /andP [].
  have hed2 : e <= d2 by move: hed; rewrite le_min=> /andP [].
  have hA := hb1 e (introT andP (conj he hed1)) x.
  have hP := hb2 e (ltW he) hed2.
  have hDiff : qe e x - q x = (Ae e x - Ab x) + real_power e s *: Zs e x.
    by rewrite /qe /q addrAC opprB addrA subrK.
  rewrite hDiff.
  apply: le_lt_trans (real_seminorm_triangle hNW.1 _ _) _.
  rewrite (real_seminorm_scale hNW.1).
  have hp0 := real_power_nonnegative e s.
  rewrite (ger0_norm hp0).
  have hZ := (hZs e x).2.
  have hZ0 := real_seminorm_nonnegative hNW.1 (Zs e x).
  have hT : real_power e s * NW (Zs e x) <= tolerance / 2.
    apply: le_trans _ hP.
    rewrite mulrC; apply: ler_pM=> //; lra.
  have hT2 : tolerance / 2 + tolerance / 2 = tolerance by rewrite -splitr.
  move: hA hT hT2; clear.
  move: (NW (Ae e x - Ab x)) (real_power e s * NW (Zs e x))=> a b.
  move=> h1 h2 h3; lra.
have hLim := @partial_derivative_parametric_uniform_limit R m W NW hNW
  (rho / 2) ge qe g q i hd hDer hPoint hUnif.
move=> x.
exists (Ab x), (Zs rho x); split; first exact: hAb x.
split; last exact: hLim x.
have hEq : (fun u : X =>
      ((if pselect (S u) then u i *: B (f (x - rho *: u) - 0) (K u) else 0 : W)
        : WT)) =
    (fun u : X =>
      ((if pselect (S u) then u i *: B (f (x - rho *: u)) (K u) else 0 : W)
        : WT)).
  by apply: funext=> u; rewrite subr0.
have hZ := (hZs rho x).1.
by rewrite hEq in hZ.
Qed.
End HomogeneousSingularDerivative.

Section HomogeneousSingularDerivativeOperator.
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
Local Notation cutoff L A := (fun w => if pselect (A w) then L w else 0).

(** Source for [federer_5_2_8_4]: Federer 5.2.8(4), p. 543, with
    K : R^m \ {0} -> Hom(R^q, R^q) for the Euclidean operator norm,
    chi : R^m -> R^q and the pairing <u, z> = z(u). If lambda > 1-m,
    i in {1,...,m} and x in R^m, then
      D_i g(x) = int_{B(0,rho)} <chi(x-w), D_i K(w)> dL^m w
        - rho^(m-1+lambda) int_{S^(m-1)} <chi(x-rho u), u_i K(u)> dH^(m-1) u.
    The proof is on p. 544. *)
Theorem federer_5_2_8_4 (K : X -> Z) (Ki : 'I_m -> X -> Z) (f : X -> Y)
    (lambda M beta delta rho : R) :
  (0 < m)%N -> 1 - m%:R < lambda -> 0 < rho -> 0 < delta < 1 ->
  norm_class_all_orders hN hNZ (fun w : X => is_true (w != 0)) K ->
  kernel_positively_homogeneous lambda K ->
  (forall (i : 'I_m) w, w != 0 -> has_norm_partial_derivative NZ K w i (Ki i w)) ->
  (forall z, NY (f z) <= M) ->
  0 <= beta ->
  (forall z z', NY (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  exists g : X -> Y,
    is_bilinear_kernel_convolution hNY apply_operator f (cutoff K (ball rho)) g /\
    forall (i : 'I_m) (x : X), exists A Zrho : Y,
      is_measure_vector_integral mu (partial_function_total (fun w =>
        (cutoff (Ki i) (ball rho) w (f (x-w)) : YT))) A /\
      is_measure_vector_integral H (partial_function_total (fun u : X =>
        ((if pselect (S u) then u i *: K u (f (x - rho *: u)) else 0 : Y)
          : YT))) Zrho /\
      has_norm_partial_derivative NY g x i
        (A - real_power rho ((m-1)%N%:R + lambda) *: Zrho).
Proof.
move=> hm0 hLambda hRho hDelta hK hHom hKi hM hBeta hHolder.
have [k [basis hBasis]] :=
  hom_space_finite_basis (@coordinate_basisP R q) (@coordinate_basisP R q).
have hSepY := @finite_norm_metric_separable R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hSepZ := @finite_norm_metric_separable R Z NZ hNZ k basis hBasis.
have hComplete := @finite_norm_metric_complete R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hPair (u : Y) (z : Z) : NY (z u) <= NY u * NZ z.
  by rewrite mulrC; exact: hom_operator_norm_bound.
exact: (@homogeneous_singular_derivative R m Y Z Y NY NZ NY hNY hNZ hNY
  apply_operator (@euclidean_kernel_evaluation_bound R q).1 hPair K Ki f
  lambda M beta delta rho hm0 hLambda hRho hDelta hK hHom hKi hM hBeta hHolder
  hSepY hSepZ hSepY hComplete hComplete).
Qed.
End HomogeneousSingularDerivativeOperator.
