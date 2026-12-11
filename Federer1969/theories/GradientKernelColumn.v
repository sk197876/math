(** Federer (1969), 5.2.8(5), p. 543, the closing remark of 5.2.8,
    p. 544, and 5.2.11, pp. 549–550, as used in 5.2.13, p. 551: the
    convolution chi * K of a bounded Hölder continuous scalar function
    chi vanishing outside B(0,r) with a kernel K : R^m ~ {0} -> R^k of
    class infinity, positively homogeneous of degree 1-m, whose values
    and first and second partial derivatives are bounded by kappa on
    S^(m-1). Then chi * K exists, is of class 1, its partial derivatives
    satisfy the Hölder estimate of 5.2.8(5) with
      kappa_0, kappa_1, kappa_2 <= kappa H^(m-1)(S^(m-1)),
    and |(chi * K)(x)| <= C |x|^(1-m) for |x| >= 2(r+1) (Federer
    5.2.11, p. 549, last display). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import EuclideanBallVolume Hom TensorUP Bilinear
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness
  FiniteCoordinates FiniteNormMetricPolish RealNormUP NormMetric
  CompleteMetricUP VectorDaniellHypotheses NormDifferentialUP NormClassOneUP
  NormRegularity NormBoundedBilinearUP NormPartialDerivative RealPower
  EuclideanLebesgueDimensions MetricClosedBalls PartialFunctionUP
  PartialFunctionBasic MeasureUP MeasurableFunctionUP MeasureIntegralUP
  MeasureSubsetIntegral SummableRealFunctionUP HausdorffMeasure
  MeasureVectorIntegralUP EssentialHomogeneityUP EssentialKernelConvolutionUP
  EssentialKernelLocalIntegral EssentialKernelConvolutionExistence
  ContinuousCompactFieldIntegral KernelSphereVectorIntegral
  EssentialKernelSphereProfileIntegral EuclideanSphereMeasurable
  HausdorffUnitSphereMass SubsetIntegralUpperConstant LocalUniquenessExample
  ScalarNormMetricCompleteness EssentialKernelHolderClassOne
  CriticalConvolutionPartialHolder HomogeneousAnnulusPolar
  EssentialKernelMeasurability BoundedKernelIntegral MeasureFiniteClosure
  MeasureFiniteCharacteristicIntegral CharacteristicFunctionUP
  CharacteristicFunctionSealed ClassOneWeakHarmonic RealPowerContinuity
  EuclideanDistributionMeasureContext TopologicalBorel CoveringFamilyUP
  PowerCantorUniformGapScalar.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [gradient_column_constant]: the constant
      2m [kappa_1 (1 + 1/delta) + kappa_2 (1-delta)^(-1) + kappa_0]
    of Federer 5.2.8(5), p. 543, with kappa_0, kappa_1, kappa_2
    replaced by their common bound kappa H^(m-1)(S^(m-1)), where
    H^(m-1)(S^(m-1)) = m alpha(m) (3.2.13, p. 251). *)
Definition gradient_column_constant (R : realType) (m : nat)
    (kappa delta : R) : R :=
  let s := kappa * (m%:R * euclidean_unit_ball_volume R m) in
  2 * m%:R * (s * (1 + delta^-1) + s * (1 - delta)^-1 + s).

Section GradientKernelColumn.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (scalar_absolute_value_norm R).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation T := (inner_metric_space hX).
Local Notation Hs := (@hausdorff_measure R T (m-1)).
Local Notation hHs := (@hausdorff_measure_is_measure R T (m-1)).
Local Notation scale := (fun (a : R^o) (y : Y) => a *: y).
Local Notation sm := (m%:R * euclidean_unit_ball_volume R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).

Let scale_bilinear : bilinear scale.
Proof.
split=> [y|a] c u v /=; first by rewrite scalerDl scalerA.
by rewrite scalerDr scalerA mulrC -scalerA.
Qed.

Let scale_pair (a : R^o) (y : Y) : NY (a *: y) <= `|a| * NY y.
Proof. by rewrite inner_normZ. Qed.

Let hSY := @finite_norm_metric_separable R Y NY GY k
  (@coordinate_basis R k) (@coordinate_basisP R k).
Let hCY := @finite_norm_metric_complete R Y NY GY k
  (@coordinate_basis R k) (@coordinate_basisP R k).

Variables (K : X -> Y) (Ki : 'I_m -> X -> Y) (Kii : 'I_m -> 'I_m -> X -> Y).
Variable kappa : R.
Hypotheses (hm0 : (0 < m)%N) (hkappa : 0 < kappa).
Hypothesis hK : norm_class_all_orders GX GY punctured K.
Hypothesis hHom : kernel_positively_homogeneous (1 - m%:R) K.
Hypothesis hKi : forall (i : 'I_m) w, w != 0 ->
  has_norm_partial_derivative NY K w i (Ki i w).
Hypothesis hKii : forall (i j : 'I_m) w, w != 0 ->
  has_norm_partial_derivative NY (Ki i) w j (Kii i j w).
Hypothesis hB0 : forall u, N u = 1 -> NY (K u) <= kappa.
Hypothesis hB1 : forall (i : 'I_m) u, N u = 1 -> NY (Ki i u) <= kappa.
Hypothesis hB2 : forall (i j : 'I_m) u, N u = 1 -> NY (Kii i j u) <= kappa.

Let hSP : S `<=` punctured.
Proof.
move=> u hu; rewrite -(@real_norm_positive R X N GX.1 GX.2).
by rewrite (_ : N u = 1) ?ltr01.
Qed.

Let hK0 : norm_class_zero N NY punctured K :=
  (norm_class_zeroP GX GY punctured K).1 (hK 0%N).

Let hEss : is_essentially_homogeneous_kernel N (1 - m%:R) K.
Proof.
exists (fun _ => 0), K; split; first by left.
by split=> // x _; rewrite scaler0 add0r.
Qed.

Let sphere_bound (g : X -> Y) (c : R) :
  (forall u, N u = 1 -> NY (g u) <= kappa) ->
  is_measure_subset_integral Hs S (real_total_integrand (fun u => NY (g u)))
    c%:E -> c <= kappa * sm.
Proof.
move=> hg hc.
have hS := @euclidean_norm_sphere_hausdorff_measurable R m (m-1) 1.
have h := subset_integral_positive_constant_upper_bound hHs hS hkappa _ hc.
rewrite (@hausdorff_unit_sphere_mass R m hm0) -EFinM lee_fin in h; apply: h.
move=> u j hu; rewrite real_total_integrand_graph=> <-.
by rewrite lee_fin; exact: hg.
Qed.

Let hKappa0 : exists kappa0 : R,
  is_measure_subset_integral Hs S
    (real_total_integrand (fun u => NY (K u))) kappa0%:E /\
  0 <= kappa0 /\ kappa0 <= kappa * sm.
Proof.
have [q hq] := kernel_sphere_profile_integral GY hm0 hSP hK0.
exists q; split; first exact: hq.
split; last exact: sphere_bound hB0 hq.
exact: (@sphere_norm_integral_nonnegative R m Y NY GY K q hq).
Qed.

(** Source for [gradient_kernel_column]: Federer 5.2.8(5), p. 543,
    the closing remark of 5.2.8, p. 544, and 5.2.11, p. 549, for a
    scalar input chi with |chi| <= Mf, chi = 0 outside B(0,r) and
    |chi(z) - chi(z')| <= beta |z - z'|^delta. The convolution chi * K
    exists and is of class 1, every partial derivative P of chi * K
    satisfies |P(x+h) - P(x)| <= C beta |h|^delta with the constant C
    of [gradient_column_constant], and
      |(chi * K)(x)| <= Mf kappa (|x|/2)^(1-m) alpha(m) (r+1)^m
    whenever |x| >= 2(r+1). *)
Theorem gradient_kernel_column (f : X -> R^o) (beta r delta Mf : R) :
  0 < delta < 1 -> 0 <= beta -> 0 <= r -> 0 <= Mf ->
  (forall z, `|f z| <= Mf) -> (forall z, r < N z -> f z = 0) ->
  (forall z z', `|f z - f z'| <= beta * real_power (N (z - z')) delta) ->
  exists q : X -> Y,
    is_bilinear_kernel_convolution GY scale f K q /\
    norm_class GX GY setT q 1%N /\
    (forall (i : 'I_m) (P : X -> Y),
      (forall x, has_norm_partial_derivative NY q x i (P x)) ->
      forall x h, NY (P (x + h) - P x) <=
        gradient_column_constant m kappa delta * beta *
          real_power (N h) delta) /\
    (forall x, 2 * (r + 1) <= N x ->
      NY (q x) <= Mf * (kappa * real_power (N x / 2) (1 - m%:R)) *
        (euclidean_unit_ball_volume R m * (r + 1) ^+ m)).
Proof.
move=> hDelta hBeta hr hMf0 hBound hOff hHolder.
have [hd0 hd1] := andP hDelta.
have hf0 : norm_class_zero N (fun a : R^o => `|a|) (fun _ => True) f :=
  @kernel_sphere_holder_class_zero R m R^o (fun a : R^o => `|a|) f
    delta beta hd0 hBeta hHolder.
have hMeasF := (continuous_euclidean_field_measurable_normed GS hf0).1.
have hDeg : 0 < m%:R + (1 - m%:R) :> R by rewrite addrCA subrr addr0 ltr01.
have hLocal := essential_kernel_compact_norm_integral GY hm0 hDeg hK0 hEss.
have hBB : norm_bounded_bilinear (fun a : R^o => `|a|) NY NY scale.
  split; first exact: scale_bilinear.
  exists 1; split; first exact: ler01.
  by move=> a y; rewrite mul1r.
have hSS := scalar_norm_separable R.
have hCS := @scalar_norm_metric_complete R.
have [q hq] := bilinear_kernel_convolution_exists hBB hMf0 hBound hOff
  hSS hSY hSY hCY hMeasF hLocal.
exists q; split; first exact: hq.
split.
  exact: (essential_kernel_holder_class_one scale_bilinear scale_pair hm0 hr
    hDelta hK hEss hBound hOff hBeta hHolder hSS hSY hSY hCS hCY hq).
have [kappa0 [hk0 [hk00 hk0b]]] := hKappa0.
have hks : 0 <= kappa * sm.
  apply: mulr_ge0; first exact: ltW.
  apply: mulr_ge0; first exact: ler0n.
  exact: ltW (euclidean_unit_ball_volumeE R m).2.
split.
  move=> i P hP x h.
  have h1 (j : 'I_m) (c : R) : is_measure_subset_integral Hs S
      (real_total_integrand (fun u => NY (Ki j u))) c%:E -> c <= kappa * sm.
    by move=> hc; exact: sphere_bound (hB1 j) hc.
  have h2 (j j' : 'I_m) (c : R) : is_measure_subset_integral Hs S
      (real_total_integrand (fun u => NY (Kii j j' u))) c%:E ->
      c <= kappa * sm.
    by move=> hc; exact: sphere_bound (hB2 j j') hc.
  have hH := critical_convolution_partial_holder scale_bilinear scale_pair
    hSS hSY hSY hCS hCY hm0 hr hDelta hK hHom hKi hKii hk0 h1 h2 hBound hOff
    hBeta hHolder hq hP x h.
  apply: le_trans hH _.
  rewrite /gradient_column_constant.
  apply: ler_wpM2r; first exact: real_power_nonnegative.
  apply: ler_wpM2r=> //.
  apply: ler_wpM2l; first by rewrite mulr_ge0 ?ler0n.
  exact: lerD.
move=> x hx.
pose t := N x / 2.
have hrt : r + 1 <= t by rewrite /t ler_pdivlMr // mulrC.
have ht : 0 < t by move: hr hrt; lra.
pose bx := @metric_open_ball R T x (r + 1).
pose A := bx `\` @metric_open_ball R T 0 t.
have hA : measure_measurable mu A.
  exact: (@measure_measurable_difference R X mu
    (euclidean_lebesgue_is_measure R m) bx (@metric_open_ball R T 0 t)
    (elliptic_open_ball_measurable x (r + 1))
    (elliptic_open_ball_measurable 0 t)).
pose chi := @CharacteristicFunction.value R X bx.
have hChi := @CharacteristicFunction.laws R X bx.
pose C := kappa * real_power t (1 - m%:R).
have hC : 0 < C := mulr_gt0 hkappa (real_power_strictly_positive _ ht).
have hNorm (w : X) : t <= N w -> NY (K w) <= C.
  move=> hw.
  have hw0 : 0 < N w := lt_le_trans ht hw.
  have hwn : w != 0.
    by apply/eqP=> hw'; move: hw0; rewrite hw' inner_norm0 ltxx.
  pose u := (N w)^-1 *: w.
  have hu : N u = 1 by rewrite /u inner_normZ ger0_norm ?invr_ge0 ?ltW //
    mulVf // gt_eqF.
  have hu0 : u != 0.
    by apply/eqP=> hu'; move: hu; rewrite hu' inner_norm0 => /eqP;
      rewrite eq_sym oner_eq0.
  have hwu : w = N w *: u by rewrite /u scalerA divff ?gt_eqF // scale1r.
  rewrite hwu (hHom hu0 hw0) inner_normZ.
  rewrite ger0_norm ?real_power_nonnegative // mulrC /C.
  apply: ler_pM; [exact: inner_norm_nonnegative|
    exact: real_power_nonnegative|exact: hB0|].
  apply: real_power_negative_base_order=> //.
  by rewrite subr_le0 ler1n.
have hF (w : X) : NY (if pselect (A w) then K w else 0) <= C * chi w.
  case: (pselect (A w))=> hw.
    have [hwb hwt] := hw.
    rewrite /chi (characteristic_on_set hChi hwb) mulr1; apply: hNorm.
    rewrite leNgt; apply/negP=> hlt; apply: hwt.
    by rewrite /metric_open_ball /= inner_metric_distanceE sub0r inner_normN.
  rewrite inner_norm0; apply: mulr_ge0; first exact: ltW.
  case: (pselect (bx w))=> hwb.
    by rewrite /chi (characteristic_on_set hChi hwb).
  by rewrite /chi (characteristic_off_set hChi hwb).
have hI := @measure_positive_characteristic_integral R X mu
  (euclidean_lebesgue_is_measure R m) bx chi C hChi
  (elliptic_open_ball_measurable x (r + 1)) hC.
have hr1 : 0 < r + 1 by move: hr; lra.
rewrite (elliptic_open_ball_measure x hr1) -EFinM in hI.
have hMeasK := essential_kernel_measurable GY hK0.
have [g [hg hgb]] := bounded_kernel_convolution_exists scale_bilinear
  scale_pair hF hI hMf0 hBound hA hMeasF hMeasK hSS hSY hSY hCY.
have hqg : q x = g x.
  apply: (measure_vector_integral_unique _ (hg x)).
  suff -> : (fun w => (scale (f (x - w))
      (if pselect (A w) then K w else 0) : real_norm_metric_space GY)) =
    (fun w => (scale (f (x - w)) (K w) : real_norm_metric_space GY)).
    exact: hq x.
  apply: funext=> w /=.
  case: (pselect (A w))=> hw //.
  suff -> : f (x - w) = 0 by rewrite !scale0r.
  apply: hOff.
  case: (pselect (bx w))=> hwb.
    have hwt : N w < t.
      rewrite ltNge; apply/negP=> hle; apply: hw; split=> // hlt.
      move: hlt; rewrite /metric_open_ball /= inner_metric_distanceE sub0r
        inner_normN; rewrite ltNge hle.
      by [].
    have hT := real_seminorm_triangle GX.1 (x - w) w.
    rewrite subrK in hT.
    have h2t : N x = 2 * t by rewrite /t mulrC divfK ?pnatr_eq0.
    by move: hT hwt hrt h2t; lra.
  have hwb' : ~ (N (x - w) < r + 1) := hwb.
  by move: hwb'; rewrite ltNge=> /negP; rewrite negbK; lra.
rewrite hqg; apply: le_trans (hgb x) _.
by rewrite /C -mulrA.
Qed.

End GradientKernelColumn.
