(** Federer (1969), 5.2.10, p. 546, the step "proceeding in the above
    manner": if the scalar kernel K is of class infinity on R^m \ {0},
    essentially homogeneous of degree lambda with lambda - 2 > -m, and
    Lap K = L on R^m \ {0}, then for every bounded measurable chi with
    compact support the convolution chi * K is of class 2 and
      Lap (chi * K) = chi * L.
    By 5.2.7, p. 542, D_i (chi * K) = chi * D_i K and
    D_i D_i (chi * K) = chi * D_i D_i K; the sum over i is the
    convolution with the sum of the kernels, which equals L except at 0.
    The input chi takes values in a separable Banach space U; the kernel
    is real valued and the pairing is <u, a> = a u. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness FiniteCoordinates
  RealNormUP NormMetric CompleteMetricUP NormDifferentialUP NormClassOneUP
  NormRegularity NormBoundedBilinearUP NormIteratedDirectionalUP
  NormIteratedDirectionalLaws VectorDaniellHypotheses
  EuclideanLebesgueDimensions EuclideanLinearGroupCovariance MeasureUP
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  MeasurableFunctionUP MeasureVectorIntegralUP
  MeasureVectorIntegralAlmostEquality TotalVectorIntegralFiniteSum
  EssentialHomogeneityUP EssentialKernelConvolutionUP
  EssentialKernelDirectionalDerivative EssentialKernelFirstDifferentiation
  EssentialKernelIteratedDifferentiation EssentialKernelDifferentiation
  LocalUniquenessExample LaplacianOperator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConvolutionStep.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ipP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ipP).
Local Notation hN := (inner_norm_real_norm ipP).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation e := (@coordinate_basis R m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hR := (@scalar_absolute_value_norm R).
Variable U : lmodType R.
Variable NU : U -> R.
Hypothesis hNU : is_real_norm NU.
Hypothesis hSepU : is_separable_normed_space hNU.
Hypothesis hCU : is_complete_metric_space (real_norm_metric_space hNU).
Local Notation scal := (fun (u : U) (a : R^o) => a *: u).

(** Source for [scalar_pairing_bilinear]: Federer 5.2.10, p. 546, the
    product of a vector chi(x - w) and the real kernel value K(w) in the
    convolution integral. *)
Lemma scalar_pairing_bilinear : bilinear scal.
Proof.
split.
  move=> a c u v.
  by change (a *: (c *: u + v) = c *: (a *: u) + a *: v);
    rewrite scalerDr !scalerA mulrC.
move=> u c a b.
by change ((c * a + b) *: u = c *: (a *: u) + b *: u);
  rewrite scalerDl scalerA.
Qed.

(** Source for [scalar_pairing_norm]: Federer 5.2.10, p. 546:
    |a u| = |a| |u|. *)
Lemma scalar_pairing_norm (u : U) (a : R^o) : NU (scal u a) <= NU u * `|a|.
Proof. by rewrite (real_seminorm_scale hNU.1) mulrC. Qed.

(** Source for [scalar_pairing_bounded]: Federer 5.2.10, p. 546; the
    pairing is a bounded bilinear map as required in 5.2.7, p. 542. *)
Lemma scalar_pairing_bounded : norm_bounded_bilinear NU abs NU scal.
Proof.
split; first exact: scalar_pairing_bilinear.
exists 1; split; first exact: ler01.
by move=> u a; rewrite mul1r; exact: scalar_pairing_norm.
Qed.

(** Source for [kernel_punctured_agreement]: Federer 5.2.7, p. 542.
    The origin is a Lebesgue null set, so kernels that agree on
    R^m \ {0} have the same convolution with chi. *)
Lemma kernel_punctured_agreement (f : X -> U) (K1 K2 : X -> R^o)
    (g : X -> U) :
  (0 < m)%N -> (forall w, w != 0 -> K1 w = K2 w) ->
  is_bilinear_kernel_convolution hNU scal f K1 g ->
  is_bilinear_kernel_convolution hNU scal f K2 g.
Proof.
move=> hm hK hc x.
apply: (measure_vector_integral_almost_equal
  (euclidean_lebesgue_is_measure R m) (hc x)).
rewrite /measure_almost_equal /measure_almost_everywhere.
rewrite partial_function_total_agreement.
have h0 : mu [set 0 : X] = 0 by exact: euclidean_lebesgue_origin_null hm.
apply: (measure_null_subset (euclidean_lebesgue_is_measure R m) _ h0).
move=> w hw; apply: contrapT=> hw0; apply: hw.
by rewrite /= hK //; apply/eqP.
Qed.

(** Source for [convolution_laplacian_step]: Federer 5.2.10, p. 546.
    If K is of class infinity on R^m \ {0}, essentially homogeneous of
    degree lambda with 2 < m + lambda, Lap K = L on R^m \ {0}, and chi is
    bounded, measurable and vanishes outside B(0,r), then chi * K is of
    class 2, the convolution chi * L exists and Lap (chi * K) = chi * L. *)
Theorem convolution_laplacian_step (f : X -> U) (K L : X -> R^o) (g : X -> U)
    (lambda r M : R) :
  (0 < m)%N -> 2 < m%:R + lambda -> 0 <= r -> 0 <= M ->
  (forall x, NU (f x) <= M) -> (forall x, r < N x -> f x = 0) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (f x : real_norm_metric_space hNU))) ->
  norm_class_all_orders hN hR punctured K ->
  is_essentially_homogeneous_kernel N lambda K ->
  is_laplacian hR punctured K L ->
  is_bilinear_kernel_convolution hNU scal f K g ->
  exists h : X -> U,
    is_bilinear_kernel_convolution hNU scal f L h /\ is_laplacian hNU setT g h.
Proof.
move=> hm hdeg hr hM hBound hOff hMeas hK hHom [_ hLap] hConv.
have hB := scalar_pairing_bounded.
have hSepR := scalar_norm_separable R.
have hdeg2 : (2%:R : R) < m%:R + lambda by [].
have [hg2 _] := essential_kernel_convolution_kernel_derivatives hB hm hSepU
  hSepR hSepU hCU hOff hConv hdeg2 hr hM hBound hMeas hK hHom.
have hdeg1 : 1 < m%:R + lambda by lra.
have [D [Lg [hD [hLg hConvL]]]] :=
  essential_kernel_convolution_first_differentiation hm hdeg1 hr hM hB hBound
    hOff hSepU hSepR hSepU hCU hMeas hK hHom hConv.
have hStep (i : 'I_m) : exists DL : (X -> Hom X R^o) * (X -> Hom X U),
    (forall x, punctured x ->
      has_norm_differential N abs punctured (fun w => D w (e i)) x (DL.1 x)) /\
    is_norm_class_one_field N NU setT (fun x => Lg x (e i)) DL.2 /\
    forall v, is_bilinear_kernel_convolution hNU scal f
      (fun w => DL.1 w v) (fun x => DL.2 x v).
  have [hKi hKiHom] := essential_kernel_first_directional_derivative (e i) hK
    hHom hD.
  have hdeg1' : 1 < m%:R + (lambda - 1) by lra.
  have [D2 [L2 [hD2 [hL2 hConv2]]]] :=
    essential_kernel_convolution_first_differentiation hm hdeg1' hr hM hB
      hBound hOff hSepU hSepR hSepU hCU hMeas hKi hKiHom (hConvL (e i)).
  by exists (D2, L2).
have [DL hDL] := choice hStep.
pose D2 i := (DL i).1.
pose L2 i := (DL i).2.
(* the iterated directional derivatives D_ii of chi * K and of K *)
have hgIt (i : 'I_m) x :
    has_norm_iterated_directional NU setT g [:: e i; e i] x (L2 i x (e i)).
  have h0 y : setT y -> has_norm_iterated_directional NU setT g [::] y (g y).
    by move=> _; split.
  have hLd y : setT y -> has_norm_differential N NU setT g y (Lg y).
    by move=> _; exact: norm_class_one_differential hLg y Logic.I.
  have h1 := kernel_iterated_direction_step hN hNU (e i) h0 hLd.
  have hL2d y : setT y ->
      has_norm_differential N NU setT (fun z => Lg z (e i)) y (L2 i y).
    by move=> _; exact: norm_class_one_differential (hDL i).2.1 y Logic.I.
  by apply: (kernel_iterated_direction_step (F := fun z => Lg z (e i)) hN hNU
    (e i) h1 hL2d).
have hKIt (i : 'I_m) w : w != 0 ->
    has_norm_iterated_directional abs punctured K [:: e i; e i] w
      (D2 i w (e i)).
  move=> hw.
  have h0 y : punctured y ->
      has_norm_iterated_directional abs punctured K [::] y (K y).
    by move=> hy; split.
  have h1 := kernel_iterated_direction_step hN hR (e i) h0 hD.
  by apply: (kernel_iterated_direction_step (F := fun z => D z (e i)) hN hR
    (e i) h1 (hDL i).1).
have hLsum w : w != 0 -> L w = \sum_i D2 i w (e i).
  move=> hw; have [p [hp ->]] := hLap w hw.
  apply: eq_bigr=> i _.
  exact (norm_iterated_directional_unique hR (hp i) (hKIt i w hw)).
exists (fun x => \sum_i L2 i x (e i)); split.
  apply: (kernel_punctured_agreement hm
    (fun w hw => Logic.eq_sym (hLsum w hw))).
  move=> x.
  have hSum := total_vector_integral_finite_sum (hN := hNU)
    (f := fun i w => scal (f (x - w)) (D2 i w (e i)))
    (y := fun i => L2 i x (e i)) (euclidean_lebesgue_is_measure R m)
    (fun i => (hDL i).2.2 (e i) x).
  have hE : (fun w => (\sum_i scal (f (x - w)) (D2 i w (e i))
      : real_norm_metric_space hNU)) =
    (fun w => (scal (f (x - w)) (\sum_i D2 i w (e i))
      : real_norm_metric_space hNU)).
    by apply: funext=> w; rewrite /= scaler_suml.
  by rewrite hE in hSum.
by split=> // x _; exists (fun i => L2 i x (e i)).
Qed.
End ConvolutionStep.
