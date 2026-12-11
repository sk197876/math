(** Federer (1969), 5.2.10, p. 546, the critical case of the
    convolution Laplacian. Let K be a real kernel of class infinity on
    R^m \ {0}, essentially homogeneous of degree 2 - m, with Lap K = 0 on
    R^m \ {0}, whose partial derivatives D_i K are positively homogeneous
    of degree 1 - m and satisfy sum_i u_i D_i K(u) = c for |u| = 1. If
    chi is Hölder continuous with exponent 0 < delta < 1 and vanishes
    outside B(0,r), then chi * K is of class 2,
      D_i (chi * K) = chi * D_i K   and
      Lap (chi * K) = c H^(m-1)(S^(m-1)) chi.
    The proof follows Federer: 5.2.8(5) gives, for rho > r + |x|,
      D_i D_i (chi * K)(x) = int_{B(0,rho)} (chi(x-w) - chi(x)) D_i D_i K(w)
          dL^m w - int_{S^(m-1)} (chi(x - rho u) - chi(x)) u_i D_i K(u)
          dH^(m-1) u;
    the sum over i of the first integrands vanishes on R^m \ {0}, and
    chi(x - rho u) = 0 for |u| = 1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates RealNormUP NormMetric CompleteMetricUP
  VectorDaniellHypotheses NormDifferentialUP NormClassOneUP NormRegularity
  NormBoundedBilinearUP NormPartialDerivative NormIteratedDirectionalUP
  NormIteratedDirectionalLaws NormCompactFunctionBound RealPower
  EuclideanLebesgueDimensions EuclideanLinearGroupCovariance
  EuclideanNormClosedBalls MetricClosedBalls MeasureUP MeasureAlmostUP
  MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  MeasurableFunctionUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralUniqueness SummableRealFunctionUP HausdorffMeasure
  EuclideanBallVolume HausdorffUnitSphereMass EuclideanSphereMeasurable
  CharacteristicFunctionUP MeasureVectorIntegralUP MeasureVectorIntegralZero
  MeasureVectorIntegralAlmostEquality MeasureVectorCharacteristicIntegral
  TotalVectorIntegralFiniteSum ContinuousCompactFieldIntegral
  EssentialHomogeneityUP EssentialKernelConvolutionUP
  EssentialKernelDirectionalDerivative EssentialKernelFirstDifferentiation
  EssentialKernelSphereProfileIntegral KernelSphereVectorIntegral
  EssentialKernelHolderClassOne EssentialKernelHolderClass
  CriticalKernelDerivative LocalUniquenessExample LaplacianOperator
  LaplacianRadialProfile
  LaplacianConvolutionStep.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [sphere_mass]: Federer 5.2.10, p. 546, the number
    H^(m-1)(S^(m-1)) = m alpha(m); see [sphere_massE]. *)
Definition sphere_mass (R : realType) (m : nat) : R :=
  m%:R * euclidean_unit_ball_volume R m.

(** Source for [sphere_massE]: Federer 5.2.10, p. 546, with 3.2.13,
    p. 251: H^(m-1)(S^(m-1)) = m alpha(m). *)
Lemma sphere_massE (R : realType) (m : nat) : (0 < m)%N ->
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R m))
    (m - 1) [set x | inner_norm (@euclidean_inner_productP R m) x = 1] =
  (sphere_mass R m)%:E.
Proof. exact: hausdorff_unit_sphere_mass. Qed.

Section ConvolutionCritical.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ipP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ipP).
Local Notation hN := (inner_norm_real_norm ipP).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation S := ([set u : X | N u = 1]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hmu := (euclidean_lebesgue_is_measure R m).
Local Notation H := (@hausdorff_measure R (inner_metric_space ipP) (m - 1)).
Local Notation hH := (hausdorff_measure_is_measure (inner_metric_space ipP)
  (m - 1)).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation e := (@coordinate_basis R m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation cutoff L A := (fun w => if pselect (A w) then L w else 0).
Variable U : lmodType R.
Variable NU : U -> R.
Hypothesis hNU : is_real_norm NU.
Hypothesis hSepU : is_separable_normed_space hNU.
Hypothesis hCU : is_complete_metric_space (real_norm_metric_space hNU).
Local Notation UT := (real_norm_metric_space hNU).
Local Notation scal := (fun (u : U) (a : R^o) => a *: u).

(** Source for [punctured_integral_agreement]: Federer 2.7.16, p. 135,
    L^m{0} = 0, used in 5.2.10, p. 546: integrands that agree on
    R^m \ {0} have the same integral. *)
Lemma punctured_integral_agreement (h1 h2 : X -> U) (y : U) :
  (0 < m)%N -> (forall w, w != 0 -> h1 w = h2 w) ->
  is_measure_vector_integral mu (partial_function_total (h1 : X -> UT)) y ->
  is_measure_vector_integral mu (partial_function_total (h2 : X -> UT)) y.
Proof.
move=> hm hh hi; apply: (measure_vector_integral_almost_equal hmu hi).
rewrite /measure_almost_equal /measure_almost_everywhere.
rewrite partial_function_total_agreement.
have h0 : mu [set 0 : X] = 0 by exact: euclidean_lebesgue_origin_null hm.
apply: (measure_null_subset hmu _ h0).
move=> w hw; apply: contrapT=> hw0; apply: hw.
by rewrite /= hh //; apply/eqP.
Qed.

(** Source for [holder_compact_bounded]: Federer 5.2.10, p. 546: a
    Hölder continuous function with compact support is bounded and
    L^m measurable. *)
Lemma holder_compact_bounded (f : X -> U) (r beta delta : R) :
  0 < delta -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  (exists M, 0 <= M /\ forall x, NU (f x) <= M) /\
  is_measure_measurable_function mu
    (partial_function_total (fun x => (f x : UT))).
Proof.
move=> hDelta hBeta hHol hOff.
have hf0 : norm_class_zero N NU (fun _ => True) f :=
  kernel_sphere_holder_class_zero hDelta hBeta hHol.
split; last exact: (continuous_euclidean_field_measurable_normed hNU hf0).1.
pose B0 := @metric_closed_ball R T 0 r.
have hCompact := @euclidean_norm_closed_ball_compact R m 0 r.
have [M [hM hNear]] := @norm_class_zero_compact_bounded R X U N NU hN hNU
  setT B0 f hCompact (fun _ _ => Logic.I) hf0.
exists M; split; first exact: ltW.
move=> x; case: (pselect (B0 x))=> [hx|hx]; first exact: hNear x hx.
have hFar : r < N x.
  rewrite ltNge; apply/negP=> hSmall; apply: hx.
  change (is_true (N (0 - x) <= r)).
  by rewrite sub0r (real_seminorm_negate hN.1).
by rewrite (hOff x hFar) (real_seminorm_zero hNU.1); exact: ltW hM.
Qed.

Section AtPoint.
Variables (f : X -> U) (K : X -> R^o) (D : X -> Hom X R^o)
  (Lg : X -> Hom X U) (c r beta delta M : R).
Hypotheses (hm : (0 < m)%N) (hr : 0 <= r) (hDelta : 0 < delta < 1)
  (hBeta : 0 <= beta) (hBound : forall z, NU (f z) <= M).
Hypothesis hHol :
  forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta.
Hypothesis hOff : forall x, r < N x -> f x = 0.
Hypothesis hK : norm_class_all_orders hN hR punctured K.
Hypothesis hHom : is_essentially_homogeneous_kernel N (2 - m%:R) K.
Hypothesis hD :
  forall w, punctured w -> has_norm_differential N abs punctured K w (D w).
Hypothesis hLapK : forall w, w != 0 -> exists p : 'I_m -> R^o,
  (forall i, has_norm_iterated_directional abs punctured K [:: e i; e i] w
    (p i)) /\ 0 = \sum_i p i.
Hypothesis hKdHom :
  forall i, kernel_positively_homogeneous (1 - m%:R) (fun w => D w (e i)).
Hypothesis hSph : forall u, N u = 1 -> \sum_i u i * D u (e i) = c.
Hypothesis hConvL : forall v,
  is_bilinear_kernel_convolution hNU scal f (fun w => D w v)
    (fun x => Lg x v).

(** Source for [sphere_punctured]: S^(m-1) lies in R^m \ {0}. *)
Let sphere_punctured : S `<=` punctured.
Proof. by move=> u hu; rewrite -(inner_norm_gt0 ipP) (_ : N u = 1) ?ltr01. Qed.

(** Source for [critical_second_partial]: Federer 5.2.8(5), p. 543,
    applied in 5.2.10, p. 546, to D_i K with rho = r + |x| + 1:
    D_i (chi * D_i K)(x) = A - Z with A the integral over B(0,rho) of
    D_i D_i K(w) (chi(x-w) - chi(x)) and Z the integral over S^(m-1) of
    u_i D_i K(u) (chi(x - rho u) - chi(x)). *)
Let critical_second_partial (x : X) (i : 'I_m) :
  exists kq : (X -> R^o) * (U * U * U),
    (forall w, w != 0 -> has_norm_iterated_directional abs punctured K
      [:: e i; e i] w (kq.1 w)) /\
    has_norm_partial_derivative NU (fun y => Lg y (e i)) x i kq.2.1.1 /\
    is_measure_vector_integral mu (partial_function_total (fun w =>
      (scal (f (x - w) - f x) (cutoff kq.1 (ball (r + (N x + 1))) w)
        : UT))) kq.2.1.2 /\
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then
        u i *: scal (f (x - (r + (N x + 1)) *: u) - f x) (D u (e i))
        else 0 : U) : UT))) kq.2.2 /\
    kq.2.1.1 = kq.2.1.2 - kq.2.2.
Proof.
have [hDelta0 _] := andP hDelta.
pose rho := r + (N x + 1).
have hrho : 0 < rho.
  have hx := inner_norm_nonnegative ipP x; have hr' := hr; rewrite /rho.
  by move: hx hr'; move: (N x)=> a ha hb; lra.
pose Kd := fun w => D w (e i).
have [hKdC _] := essential_kernel_first_directional_derivative (e i) hK hHom
  hD.
have [D2 hD2] := (norm_class_firstP hN hR punctured Kd).1 (hKdC 1%N).
pose Kdd (j : 'I_m) := fun w => D2 w (e j).
have hKdd j w : w != 0 -> has_norm_partial_derivative abs Kd w j (Kdd j w).
  by move=> hw; exact: (norm_differential_partial hN hR
    (norm_class_one_differential hD2 hw) j).
have hKddC j k : norm_class hN hR punctured (Kdd j) k.
  exact: (actual_directional_derivative_class (k := k) (e j) (hKdC k.+1)
    (fun w hw => norm_class_one_differential hD2 hw)).
have hD3ex j : exists D3, is_norm_class_one_field N abs punctured (Kdd j) D3.
  exact: (norm_class_firstP hN hR punctured (Kdd j)).1 (hKddC j 1%N).
have [D3 hD3] := choice hD3ex.
pose Kddd (j k : 'I_m) := fun w => D3 j w (e k).
have hKddd j k w : w != 0 ->
    has_norm_partial_derivative abs (Kdd j) w k (Kddd j k w).
  by move=> hw; exact: (norm_differential_partial hN hR
    (norm_class_one_differential (hD3 j) hw) k).
(* the kappa bounds of 5.2.8 *)
have hKd0 : norm_class_zero N abs punctured Kd :=
  (norm_class_zeroP hN hR punctured Kd).1 (hKdC 0%N).
have [kappa0 hk0] := kernel_sphere_profile_integral hR hm sphere_punctured hKd0.
have hKdd0 j : norm_class_zero N abs punctured (Kdd j) :=
  (norm_class_zeroP hN hR punctured (Kdd j)).1 (hKddC j 0%N).
have [cf hcf] := choice (fun j =>
  kernel_sphere_profile_integral hR hm sphere_punctured (hKdd0 j)).
pose kappa1 := \sum_(j < m) `|cf j|.
have hk1 j a : is_measure_subset_integral H S
    (real_total_integrand (fun u => `|Kdd j u|)) a%:E -> a <= kappa1.
  move=> ha.
  have [haj] := measure_integral_unique ha (hcf j).
  rewrite haj /kappa1 (bigD1 j) //=.
  apply: le_trans (ler_norm (cf j)) _.
  by rewrite lerDl; exact: sumr_ge0.
have hKddd0 (p : 'I_m * 'I_m) : norm_class_zero N abs punctured
    (Kddd p.1 p.2).
  apply: (norm_class_zeroP hN hR punctured _).1.
  exact: (actual_directional_derivative_class (k := 0%N) (e p.2)
    (hKddC p.1 1%N) (fun w hw => norm_class_one_differential (hD3 p.1) hw)).
have [cf2 hcf2] := choice (fun p =>
  kernel_sphere_profile_integral hR hm sphere_punctured (hKddd0 p)).
pose kappa2 := \sum_(p : 'I_m * 'I_m) `|cf2 p|.
have hk2 j k a : is_measure_subset_integral H S
    (real_total_integrand (fun u => `|Kddd j k u|)) a%:E -> a <= kappa2.
  move=> ha.
  have [haj] := measure_integral_unique ha (hcf2 (j, k)).
  rewrite haj /kappa2 (bigD1 (j, k)) //=.
  apply: le_trans (ler_norm (cf2 (j, k))) _.
  by rewrite lerDl; exact: sumr_ge0.
(* 5.2.8(5) for D_i K *)
have [gr [Dg [hgr [hDg [hForm _]]]]] := critical_singular_derivative
  (scalar_pairing_bilinear U) (scalar_pairing_norm hNU) (K := Kd)
  (Ki := Kdd) (Kii := Kddd) (f := f) (M := M) (rho := rho)
  hm hrho hDelta hKdC (hKdHom i) hKdd hKddd hk0 hk1 hk2 hBound hBeta hHol
  hSepU (scalar_norm_separable R) hSepU hCU hCU.
have [A [Z [hA [hZ hAZ]]]] := hForm i x.
(* the convolution chi * D_i K agrees with gr near x *)
have hLocal y : N (y - x) < 1 -> Lg y (e i) = gr y.
  move=> hy.
  have hTri := real_seminorm_triangle hN.1 (y - x) x.
  rewrite subrK in hTri.
  have hyt : N y < N x + 1.
    by move: hy hTri; move: (N y) (N (y - x)) (N x)=> a b d h1 h2; lra.
  exact: (essential_convolution_ball_local (scalar_pairing_bilinear U)
    (f := f) (L := Kd) (q := fun z => Lg z (e i)) (g := gr) hOff hyt
    (hConvL (e i)) hgr).
have hPart : has_norm_partial_derivative NU (fun y => Lg y (e i)) x i
    (Dg i x).
  exact: (essential_partial_derivative_local (d := 1) ltr01 hLocal (hDg i x)).
exists (Kdd i, (Dg i x, A, Z)); split.
  move=> w hw.
  have h0 y : punctured y ->
      has_norm_iterated_directional abs punctured K [::] y (K y).
    by move=> hy; split.
  have h1 y : punctured y ->
      has_norm_iterated_directional abs punctured K [:: e i] y (Kd y).
    move=> hy.
    exact: (iterated_directional_partial_step hR h0
      (punctured_interior hy) (norm_differential_partial hN hR (hD hy) i)).
  exact: (iterated_directional_partial_step hR h1 (punctured_interior hw)
    (hKdd i w hw)).
by split.
Qed.

(** Source for [critical_laplacian_at]: Federer 5.2.10, p. 546:
    sum_i D_i (chi * D_i K)(x) = c H^(m-1)(S^(m-1)) chi(x). *)
Lemma critical_laplacian_at (x : X) : exists q : 'I_m -> U,
  (forall i, has_norm_partial_derivative NU (fun y => Lg y (e i)) x i (q i))
  /\ \sum_i q i = (c * sphere_mass R m) *: f x.
Proof.
pose rho := r + (N x + 1).
have [kq hkq] := choice (critical_second_partial x).
exists (fun i => (kq i).2.1.1); split.
  by move=> i; have [_ [hq _]] := hkq i.
(* the sum of the ball integrals vanishes *)
have hAsum := total_vector_integral_finite_sum (hN := hNU)
  (f := fun i w => scal (f (x - w) - f x) (cutoff (kq i).1 (ball rho) w))
  (y := fun i => (kq i).2.1.2) hmu (fun i => (hkq i).2.2.1).
have hA0 : \sum_i (kq i).2.1.2 = 0.
  have hZero := measure_vector_integral_zero hNU hmu.
  have hAgree w : w != 0 -> (0 : U) =
      \sum_i scal (f (x - w) - f x) (cutoff (kq i).1 (ball rho) w).
    move=> hw; have [p [hp hp0]] := hLapK hw.
    have hpk i : p i = (kq i).1 w.
      exact (norm_iterated_directional_unique hR (hp i) ((hkq i).1 w hw)).
    rewrite /= -scaler_suml; have [hin|hout] := pselect (ball rho w).
      rewrite (eq_bigr (fun i => p i)); first by rewrite -hp0 scale0r.
      by move=> i _; rewrite hpk; case: pselect.
    by rewrite big1 ?scale0r // => i _; case: pselect.
  have h0 := punctured_integral_agreement hm hAgree hZero.
  exact: (measure_vector_integral_unique hAsum h0).
(* the sphere integrals: chi(x - rho u) = 0 for |u| = 1 *)
have hZsum := total_vector_integral_finite_sum (hN := hNU) (f := fun i u =>
    (if pselect (S u) then u i *: scal (f (x - rho *: u) - f x) (D u (e i))
     else 0 : U)) (y := fun i => (kq i).2.2) hH (fun i => (hkq i).2.2.2.1).
pose chi := fun u : X => if pselect (S u) then (1 : R) else 0.
have hChi : is_characteristic_function S chi.
  by split=> u hu; rewrite /chi; case: pselect.
have hSmeas := euclidean_norm_sphere_hausdorff_measurable (R := R) (m := m)
  (m - 1) 1.
have hChar := measure_vector_characteristic_integral hNU hH (c *: - f x) hChi
  hSmeas (sphere_massE R hm).
have hZfun : (fun u : X => ((\sum_i (if pselect (S u) then
      u i *: scal (f (x - rho *: u) - f x) (D u (e i)) else 0 : U)) : UT)) =
    (fun u : X => (chi u *: (c *: - f x) : UT)).
  apply: funext=> u; rewrite /chi; case: pselect=> hu; last first.
    by rewrite big1 ?scale0r.
  have hu1 : N u = 1 := hu.
  have hFar : r < N (x - rho *: u).
    have hTri := real_seminorm_triangle hN.1 (rho *: u - x) x.
    rewrite subrK (real_seminorm_scale hN.1) hu1 mulr1 in hTri.
    rewrite (real_seminorm_subtract hN.1) .
    have hrho : 0 <= rho.
      have hx := inner_norm_nonnegative ipP x; have hr' := hr; rewrite /rho.
  by move: hx hr'; move: (N x)=> a ha hb; lra.
    rewrite ger0_norm // /rho in hTri; lra.
  rewrite (hOff hFar) sub0r scale1r.
  transitivity (\sum_i (u i * D u (e i)) *: - f x).
    by apply: eq_bigr=> i _; rewrite scalerA.
  by rewrite -scaler_suml hSph.
rewrite hZfun in hZsum.
have hZ := measure_vector_integral_unique hZsum hChar.
transitivity (\sum_i ((kq i).2.1.2 - (kq i).2.2)).
  by apply: eq_bigr=> i _; case: (hkq i)=> _ [_ [_ [_ ->]]].
by rewrite sumrB hA0 hZ sub0r scalerA scalerN opprK mulrC.
Qed.
End AtPoint.

(** Source for [critical_convolution_laplacian]: Federer 5.2.10,
    p. 546. Let K be of class infinity on R^m \ {0}, essentially
    homogeneous of degree 2 - m, with Lap K = 0 on R^m \ {0}; let its
    partial derivatives D_i K = Kp i be positively homogeneous of
    degree 1 - m with sum_i u_i Kp i (u) = c for |u| = 1. If chi is
    Hölder continuous with exponent 0 < delta < 1, vanishes outside
    B(0,r), and g = chi * K, then chi * Kp i exists, equals D_i g, and
      Lap g = c H^(m-1)(S^(m-1)) chi. *)
Theorem critical_convolution_laplacian (f : X -> U) (K : X -> R^o)
    (Kp : 'I_m -> X -> R^o) (g : X -> U) (c r beta delta : R) :
  (0 < m)%N -> 0 <= r -> 0 < delta < 1 -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  norm_class_all_orders hN hR punctured K ->
  is_essentially_homogeneous_kernel N (2 - m%:R) K ->
  (forall i w, w != 0 -> has_norm_partial_derivative abs K w i (Kp i w)) ->
  (forall i, kernel_positively_homogeneous (1 - m%:R) (Kp i)) ->
  is_laplacian hR punctured K (fun _ => 0) ->
  (forall u, N u = 1 -> \sum_i u i * Kp i u = c) ->
  is_bilinear_kernel_convolution hNU scal f K g ->
  exists G : 'I_m -> X -> U,
    (forall i, is_bilinear_kernel_convolution hNU scal f (Kp i) (G i)) /\
    (forall i x, has_norm_partial_derivative NU g x i (G i x)) /\
    is_laplacian hNU setT g (fun x => (c * sphere_mass R m) *: f x).
Proof.
move=> hm hr hDelta hBeta hHol hOff hK hHom hKp hKpHom [_ hLapK] hSph hConv.
have [hDelta0 _] := andP hDelta.
have [[M [hM hBound]] hMeas] := holder_compact_bounded hDelta0 hBeta hHol hOff.
have hB := scalar_pairing_bounded hNU.
have hSepR := scalar_norm_separable R.
have hg2 : norm_class hN hNU setT g 2.
  exact: (essential_kernel_convolution_holder_class
    (scalar_pairing_bilinear U) (scalar_pairing_norm hNU) hSepU hSepR hSepU
    hCU hCU (p := 2) hm isT hr hDelta hBeta hHol hOff hK hHom hConv).
have hdeg1 : 1 < m%:R + (2 - m%:R) :> R by rewrite addrCA subrr addr0 ltr1n.
have [D [Lg [hD [hLg hConvL]]]] :=
  essential_kernel_convolution_first_differentiation hm hdeg1 hr hM hB hBound
    hOff hSepU hSepR hSepU hCU hMeas hK hHom hConv.
have hKpD i w : w != 0 -> Kp i w = D w (e i).
  move=> hw; apply: (norm_partial_derivative_unique hR (hKp i w hw)).
  exact: (norm_differential_partial hN hR (hD w hw) i).
have hKdHom i : kernel_positively_homogeneous (1 - m%:R) (fun w => D w (e i)).
  move=> w t hw ht.
  have htw := kernel_positive_dilation_nonzero hN hw ht.
  by rewrite -!hKpD // hKpHom.
have hSph' u : N u = 1 -> \sum_i u i * D u (e i) = c.
  move=> hu; have hu0 : u != 0 by rewrite -(inner_norm_gt0 ipP) hu ltr01.
  by rewrite -(hSph u hu); apply: eq_bigr=> i _; rewrite hKpD.
exists (fun i x => Lg x (e i)); split.
  move=> i; apply: (kernel_punctured_agreement hm _ (hConvL (e i))).
  by move=> w hw; rewrite hKpD.
have hPartial i x : has_norm_partial_derivative NU g x i (Lg x (e i)).
  exact: (norm_differential_partial hN hNU
    (norm_class_one_differential hLg (a := x) Logic.I) i).
split=> //.
have [q hq] := choice (critical_laplacian_at hm hr hDelta hBeta hBound
  hHol hOff hK hHom hD hLapK hKdHom hSph' hConvL).
apply: (laplacian_of_partials (Df := fun i x => Lg x (e i))
  (p := fun i x => q x i) hg2 (fun i x _ => hPartial i x)).
  by move=> i x _; case: (hq x)=> hqi _; exact: hqi i.
by move=> x _; case: (hq x)=> _ ->.
Qed.
End ConvolutionCritical.
