(** Federer (1969), 5.2.8(1), p. 544, the first line of the proof:
    differentiation under the integral sign for the convolution of
    a class-one input with a compactly supported kernel. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates FiniteNormEquivalence
  RealNormUP NormMetric CompleteMetricUP NormBoundedBilinearUP NormDifferentialUP
  NormClassOneUP NormRegularity NormClassOneDirectionalField NormCompactFunctionBound
  NormClassZeroTotalMeasurable NormFirstTaylorCompactRemainder NormedCurveDerivativeUP
  NormPartialDerivative EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanReflectionTranslation SmoothCompactSet VectorDaniellHypotheses
  PartialFunctionBasic MeasureUP MeasurableFunctionUP MeasurableGraphEquivalence
  PushforwardMeasurabilityTransfer MeasurableBoundedBilinearProduct
  LocallyIntegrableVectorFieldUP LocallyBoundedMeasurableFieldIntegrability
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  MeasureVectorIntegralUP TotalVectorIntegralDomination TotalVectorIntegralArithmetic
  TotalVectorIntegralEstimate EssentialKernelConvolutionUP
  MetricClosedBalls EuclideanNormClosedBalls TopologicalBorel MeasureFiniteClosure
  MeasurableTotalCutoff EssentialKernelMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactKernelSmoothInput.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variables (f : X -> U) (K : X -> V).

(** Source for [compact_kernel_support_set]: Federer 5.2.8, p. 542.
    The closed ball of radius r about the origin, as a compact set
    on which the kernel norm has a finite integral. *)
Local Definition compact_kernel_support_set (r : R) :=
  @Build_smooth_compact_set R X N hN setT [set w | N (w-0) <= r]
    (fun _ _ => Logic.I)
    (@finite_norm_closed_ball_compact R X m (@coordinate_basis R m)
      (@coordinate_basisP R m) N hN 0 r).

(** Source for [compact_kernel_convolution_at_exists]: Federer 5.2.7,
    p. 542, existence of the paired integral, with the roles of
    input and kernel exchanged. The kernel vanishes off a ball. On
    that ball the continuous input is bounded, which gives a summable
    majorant for the paired integrand. *)
Lemma compact_kernel_convolution_at_exists x r :
  norm_bounded_bilinear NU NV NW B ->
  (forall w, r < N w -> K w = 0) ->
  norm_class_zero N NU setT f ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNW) ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  exists y, is_measure_vector_integral mu
    (partial_function_total (fun w =>
      (B (f (x-w)) (K w) : real_norm_metric_space hNW))) y.
Proof.
move=> hB hOff hf hSepU hSepV hSepW hComplete hLocal.
have hMeas := @norm_class_zero_total_measurable R X U N NU hN hNU mu hm
  (@euclidean_distribution_measure_open R m) f hf.
have hCan := @euclidean_reflection_translation_involutive R m x.
have hPull := @measurable_function_pushforward_precompose R X X
  (real_norm_metric_space hNU) (fun w => x-w) mu
  (partial_function_total (fun z => (f z : real_norm_metric_space hNU)))
  (can_inj hCan).
rewrite (@euclidean_reflection_translation_measure R m x) in hPull.
have hInput : is_measure_measurable_function mu
    (partial_function_total (fun w => (f (x-w) : real_norm_metric_space hNU))).
  apply: (measurable_function_graph_equivalent _ (hPull hMeas)) => w y.
  reflexivity.
have hPaired := @measurable_bounded_bilinear_product R X U V W NU NV NW
  hNU hNV hNW mu hm B hB (fun w => f (x-w)) K hSepU hSepV hInput
  (locally_integrable_vector_measurable hLocal).
pose S := compact_kernel_support_set r.
have [a ha] := locally_integrable_vector_compact_norm hLocal S.
have hCompact := @finite_norm_closed_ball_compact R X m (@coordinate_basis R m)
  (@coordinate_basisP R m) N hN x r.
have [M [hM hBound]] := @norm_class_zero_compact_bounded R X U N NU hN hNU
  setT [set z | N (z-x) <= r] f hCompact (fun _ _ => Logic.I) hf.
have [hLinear [C [hC hc]]] := hB.
have hDominates w : NW (B (f (x-w)) (K w)) <=
    (C*M) * (if pselect (smooth_compact_carrier S w) then NV (K w) else 0).
  case: (pselect (smooth_compact_carrier S w)) => hw.
  - have hIn : N ((x-w)-x) <= r.
      change (is_true (N (w-0) <= r)) in hw.
      rewrite subr0 in hw.
      by rewrite addrAC subrr add0r (real_seminorm_negate hN.1).
    have hProduct : NU (f (x-w)) * NV (K w) <= M * NV (K w) :=
      ler_wpM2r (real_seminorm_nonnegative hNV.1 (K w)) (hBound _ hIn).
    have hEstimate : NW (B (f (x-w)) (K w)) <= C * (M * NV (K w)) :=
      le_trans (hc (f (x-w)) (K w)) (ler_wpM2l hC hProduct).
    by rewrite mulrA in hEstimate.
  - have hFar : r < N w.
      rewrite ltNge; apply/negP => hClose; apply: hw.
      by change (is_true (N (w-0) <= r)); rewrite subr0.
    rewrite mulr0; apply: le_trans (hc _ _) _.
    by rewrite (hOff _ hFar) (real_seminorm_zero hNV.1) !mulr0.
have hScalar := @real_total_integral_scale R X mu hm _ a (C*M) ha.
have [y [hy _]] := @dominated_total_vector_integral_exists R X W NW hNW
  hComplete mu hm (fun w => B (f (x-w)) (K w)) _ _ hSepW hPaired hScalar
  hDominates.
by exists y.
Qed.

(** Source for [compact_kernel_convolution_exists]: Federer 5.2.7,
    p. 542, and 5.2.8, p. 542. A continuous input and a locally
    summable kernel vanishing off a ball have a convolution defined
    at every point. *)
Theorem compact_kernel_convolution_exists r :
  norm_bounded_bilinear NU NV NW B ->
  (forall w, r < N w -> K w = 0) ->
  norm_class_zero N NU setT f ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNW) ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  exists g, is_bilinear_kernel_convolution hNW B f K g.
Proof.
move=> hB hOff hf hSepU hSepV hSepW hComplete hLocal.
have hAt (x : X) : exists y : W, is_measure_vector_integral mu
    (partial_function_total (fun w =>
      (B (f (x-w)) (K w) : real_norm_metric_space hNW))) y.
  exact: (@compact_kernel_convolution_at_exists x r hB hOff hf
    hSepU hSepV hSepW hComplete hLocal).
have [g hG] := choice hAt.
by exists g => x; exact: hG x.
Qed.

(** Source for [compact_kernel_convolution_directional_limit]: Federer
    5.2.8(1), p. 544, the first formula of the proof. The difference
    quotient of the convolution is the integral of the difference
    quotients of the input against the kernel. On the ball carrying
    the kernel, the first Taylor remainder of the input is uniformly
    small on a compact set, and the norm integral of the kernel
    bounds the error. *)
Theorem compact_kernel_convolution_directional_limit r
    (D : X -> Hom X U) (v : X) (g q : X -> W) :
  norm_bounded_bilinear NU NV NW B ->
  (forall w, r < N w -> K w = 0) ->
  norm_class hN hNU setT f 1%N ->
  (forall z, has_norm_differential N NU setT f z (D z)) ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  is_bilinear_kernel_convolution hNW B f K g ->
  is_bilinear_kernel_convolution hNW B (fun z => D z v) K q ->
  forall x, punctured_norm_limit NW
    (fun t => t^-1 *: (g (x + t *: v) - g x)) (q x).
Proof.
move=> [hLinear [C [hC hBound]]] hOff hClass hD hLocal hConv hq x e he.
pose S := compact_kernel_support_set r.
have [b hb] := locally_integrable_vector_compact_norm hLocal S.
have hNv := real_seminorm_nonnegative hN.1 v.
have hb0 := normr_ge0 b.
pose p := (C+1) * (`|b|+1) * (N v+1).
have hp : 0 < p by rewrite /p !mulr_gt0 //; lra.
pose c := (e/2) / p.
have hc : 0 < c by rewrite /c !divr_gt0.
have hcP : c * p = e/2 by rewrite /c divfK ?gt_eqF.
clearbody c.
pose L := [set z : X | N (z-x) <= r].
have hL := @finite_norm_closed_ball_compact R X m (@coordinate_basis R m)
  (@coordinate_basisP R m) N hN x r.
have [d [hd hRem]] := @norm_first_taylor_compact_remainder R X U N NU hN hNU
  setT L f hClass hL (fun _ _ => Logic.I) c hc.
have hNv1 : 0 < N v + 1 by lra.
exists (d / (N v + 1)); split; first by rewrite divr_gt0.
move=> t /andP [ht0 htd].
have ht : t != 0 by rewrite -normr_gt0.
have htv : N (t *: v) < d.
  rewrite (real_seminorm_scale hN.1).
  rewrite ltr_pdivlMr // in htd.
  apply: le_lt_trans htd.
  by apply: ler_wpM2l; [exact: normr_ge0 | lra].
pose delta w := t^-1 *: (f (x + t *: v - w) - f (x-w)) - D (x-w) v.
pose F w := B (delta w) (K w).
have hDiff := @total_vector_integral_subtract R X W NW hNW mu hm
  (fun w => B (f (x + t *: v - w)) (K w)) (fun w => B (f (x-w)) (K w))
  (g (x + t *: v)) (g x) (hConv (x + t *: v)) (hConv x).
have hScaled := @total_vector_integral_scale R X W NW hNW mu hm _ _ t^-1 hDiff.
have hErr := @total_vector_integral_subtract R X W NW hNW mu hm _
  (fun w => B (D (x-w) v) (K w)) _ (q x) hScaled (hq x).
have hErrF : is_measure_vector_integral mu
    (partial_function_total (fun w => (F w : real_norm_metric_space hNW)))
    (t^-1 *: (g (x + t *: v) - g x) - q x).
  have hEq : (fun w : X => t^-1 *: (B (f (x + t *: v - w)) (K w) -
      B (f (x-w)) (K w)) - B (D (x-w) v) (K w)) = F.
    apply: funext => w.
    pose P := @HomMap R U W (B^~ (K w)) (introT (asboolP _) (hLinear.1 (K w))).
    change (t^-1 *: (P (f (x + t *: v - w)) - P (f (x-w))) - P (D (x-w) v) =
      P (delta w)).
    by symmetry; rewrite /delta linearB linearZ linearB.
  by rewrite hEq in hErr.
pose a := (C*c) * N v.
have hScalar := @real_total_integral_scale R X mu hm _ b a hb.
have hIntegral : NW (t^-1 *: (g (x + t *: v) - g x) - q x) <= a * b.
  apply: (@total_vector_integral_dominated_norm R X W NW hNW mu hm F _ _ _
    hErrF hScalar) => w.
  case: (pselect (smooth_compact_carrier S w)) => hw.
  - have hBase : L (x-w).
      change (is_true (N (w-0) <= r)) in hw.
      rewrite subr0 in hw.
      change (is_true (N (x-w-x) <= r)).
      by rewrite addrAC subrr add0r (real_seminorm_negate hN.1).
    have hXY : x + t *: v - w = x - w + t *: v by rewrite addrAC.
    have hT := hRem (x-w) (t *: v) hBase htv (D (x-w)) (hD (x-w)).
    have hDelta : delta w =
        t^-1 *: (f (x - w + t *: v) - f (x-w) - D (x-w) (t *: v)).
      rewrite /delta hXY linearZ /= [RHS]scalerBr scalerA mulVf // scale1r.
      by [].
    have hEst : NU (delta w) <= c * N v.
      rewrite hDelta (real_seminorm_scale hNU.1).
      rewrite (real_seminorm_scale hN.1) in hT.
      have ht1 : 0 < `|t^-1| by rewrite normr_gt0 invr_eq0.
      have hT1 := ler_wpM2l (ltW ht1) hT.
      apply: le_trans hT1 _.
      rewrite normfV [c * _]mulrC !mulrA mulVf ?normr_eq0 // mul1r mulrC.
      exact: lexx.
    apply: le_trans (hBound (delta w) (K w)) _.
    have hP := ler_wpM2r (real_seminorm_nonnegative hNV.1 (K w)) hEst.
    have hCP := ler_wpM2l hC hP.
    have hEq : C * ((c * N v) * NV (K w)) = a * NV (K w)
      by rewrite /a !mulrA.
    by rewrite hEq in hCP.
  - have hFar : r < N w.
      rewrite ltNge; apply/negP => hClose; apply: hw.
      by change (is_true (N (w-0) <= r)); rewrite subr0.
    apply: le_trans (hBound (delta w) (K w)) _.
    by rewrite (hOff _ hFar) (real_seminorm_zero hNV.1) !mulr0.
apply: le_lt_trans hIntegral _.
have hRest : (C * N v) * b <= p.
  have hB1 : b <= `|b| := ler_norm b.
  have hCN : 0 <= C * N v := mulr_ge0 hC hNv.
  have h1 : (C * N v) * b <= (C * N v) * `|b| := ler_wpM2l hCN hB1.
  apply: le_trans h1 _.
  rewrite /p; nra.
have hScaledRest := ler_wpM2l (ltW hc) hRest.
rewrite hcP in hScaledRest.
have hEq : a * b = c * ((C * N v) * b) by rewrite /a; ring.
rewrite hEq.
apply: le_lt_trans hScaledRest _.
lra.
Qed.

(** Source for [compact_kernel_convolution_partial]: Federer 5.2.8(1),
    p. 544, the first formula of the proof:
    D_i g(x) = int <D_i chi(x-w), K(w)> dL^m w. The given partial
    derivatives of the input are values of its differential. *)
Theorem compact_kernel_convolution_partial r (i : 'I_m) (fi : X -> U)
    (g q : X -> W) :
  norm_bounded_bilinear NU NV NW B ->
  (forall w, r < N w -> K w = 0) ->
  norm_class hN hNU setT f 1%N ->
  (forall z, has_norm_partial_derivative NU f z i (fi z)) ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  is_bilinear_kernel_convolution hNW B f K g ->
  is_bilinear_kernel_convolution hNW B fi K q ->
  forall x, has_norm_partial_derivative NW g x i (q x).
Proof.
move=> hB hOff hClass hPartial hLocal hConv hq x.
have [D hD] := (norm_class_firstP hN hNU setT f).1 hClass.
have hDAt z : has_norm_differential N NU setT f z (D z) :=
  norm_class_one_differential hD Logic.I.
have hfi : fi = (fun z => D z (@coordinate_basis R m i)).
  apply: funext => z.
  exact: (norm_partial_derivative_unique hNU (hPartial z)
    (@norm_differential_partial R m U N NU hN hNU setT f z (D z) (hDAt z) i)).
rewrite hfi in hq.
exact: (@compact_kernel_convolution_directional_limit r D
  (@coordinate_basis R m i) g q hB hOff hClass hDAt hLocal hConv hq x).
Qed.
End CompactKernelSmoothInput.

Section BoundedCompactKernel.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variables (f : X -> U) (K : X -> V).

(** Source for [bounded_kernel_locally_integrable]: Federer 5.2.8,
    p. 542. A bounded Lebesgue measurable kernel is locally summable,
    since every compact set has finite Lebesgue measure. *)
Lemma bounded_kernel_locally_integrable (C : R) :
  is_measure_measurable_function mu
    (partial_function_total (fun w => (K w : real_norm_metric_space hNV))) ->
  (forall w, NV (K w) <= C) ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K.
Proof.
move=> hMeas hC.
apply: (@locally_bounded_measurable_field_locally_integrable R m V NV hNV K
  hMeas) => S.
exists C; split; last by move=> w _; exact: hC w.
exact: le_trans (real_seminorm_nonnegative hNV.1 (K 0)) (hC 0).
Qed.

(** Source for [class_one_partial_continuous]: Federer 3.1.1, p. 210,
    and 5.2.8, p. 544. A partial derivative of a class-one input is
    the differential applied to a standard vector, hence continuous. *)
Lemma class_one_partial_continuous (i : 'I_m) (fi : X -> U) :
  norm_class hN hNU setT f 1%N ->
  (forall z, has_norm_partial_derivative NU f z i (fi z)) ->
  norm_class_zero N NU setT fi.
Proof.
move=> hClass hPartial.
have [D hD] := (norm_class_firstP hN hNU setT f).1 hClass.
have hfi : fi = (fun z => D z (@coordinate_basis R m i)).
  apply: funext => z.
  exact: (norm_partial_derivative_unique hNU (hPartial z)
    (@norm_differential_partial R m U N NU hN hNU setT f z (D z)
      (norm_class_one_differential hD Logic.I) i)).
rewrite hfi.
exact: (@norm_class_one_directional_continuous R X U N NU hN hNU setT f D
  (@coordinate_basis R m i) hD).
Qed.

(** Source for [bounded_compact_kernel_smooth_input_partial]: Federer
    5.2.8(1), p. 544, the first formula of the proof, for a bounded
    measurable kernel vanishing off the ball of radius r. *)
Theorem bounded_compact_kernel_smooth_input_partial r (C : R) (i : 'I_m)
    (fi : X -> U) (g q : X -> W) :
  norm_bounded_bilinear NU NV NW B ->
  is_measure_measurable_function mu
    (partial_function_total (fun w => (K w : real_norm_metric_space hNV))) ->
  (forall w, NV (K w) <= C) ->
  (forall w, r < N w -> K w = 0) ->
  norm_class hN hNU setT f 1%N ->
  (forall z, has_norm_partial_derivative NU f z i (fi z)) ->
  is_bilinear_kernel_convolution hNW B f K g ->
  is_bilinear_kernel_convolution hNW B fi K q ->
  forall x, has_norm_partial_derivative NW g x i (q x).
Proof.
move=> hB hMeas hC hOff hClass hPartial hConv hq.
exact: (@compact_kernel_convolution_partial R m U V W NU NV NW hNU hNV hNW
  B f K r i fi g q hB hOff hClass hPartial
  (bounded_kernel_locally_integrable hMeas hC) hConv hq).
Qed.

(** Source for [bounded_compact_kernel_smooth_input_exists]: Federer
    5.2.8(1), p. 544. Both convolutions exist, and the partial
    derivative of the first is the second. *)
Theorem bounded_compact_kernel_smooth_input_exists r (C : R) (i : 'I_m)
    (fi : X -> U) :
  norm_bounded_bilinear NU NV NW B ->
  is_measure_measurable_function mu
    (partial_function_total (fun w => (K w : real_norm_metric_space hNV))) ->
  (forall w, NV (K w) <= C) ->
  (forall w, r < N w -> K w = 0) ->
  norm_class hN hNU setT f 1%N ->
  (forall z, has_norm_partial_derivative NU f z i (fi z)) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNW) ->
  exists g q : X -> W,
    is_bilinear_kernel_convolution hNW B f K g /\
    is_bilinear_kernel_convolution hNW B fi K q /\
    forall x, has_norm_partial_derivative NW g x i (q x).
Proof.
move=> hB hMeas hC hOff hClass hPartial hSepU hSepV hSepW hComplete.
have hLocal := bounded_kernel_locally_integrable hMeas hC.
have [D hD] := (norm_class_firstP hN hNU setT f).1 hClass.
have [g hg] := @compact_kernel_convolution_exists R m U V W NU NV NW
  hNU hNV hNW B f K r hB hOff (norm_class_one_zero hD)
  hSepU hSepV hSepW hComplete hLocal.
have [q hq] := @compact_kernel_convolution_exists R m U V W NU NV NW
  hNU hNV hNW B fi K r hB hOff (class_one_partial_continuous hClass hPartial)
  hSepU hSepV hSepW hComplete hLocal.
exists g, q; split; first exact hg.
split; first exact hq.
exact: (@compact_kernel_convolution_partial R m U V W NU NV NW hNU hNV hNW
  B f K r i fi g q hB hOff hClass hPartial hLocal hg hq).
Qed.

(** Source for [bounded_compact_kernel_smooth_input_all_orders]:
    Federer 5.2.8(1), p. 544, for an input of class infinity. *)
Corollary bounded_compact_kernel_smooth_input_all_orders r (C : R)
    (i : 'I_m) (fi : X -> U) (g q : X -> W) :
  norm_bounded_bilinear NU NV NW B ->
  is_measure_measurable_function mu
    (partial_function_total (fun w => (K w : real_norm_metric_space hNV))) ->
  (forall w, NV (K w) <= C) ->
  (forall w, r < N w -> K w = 0) ->
  norm_class_all_orders hN hNU setT f ->
  (forall z, has_norm_partial_derivative NU f z i (fi z)) ->
  is_bilinear_kernel_convolution hNW B f K g ->
  is_bilinear_kernel_convolution hNW B fi K q ->
  forall x, has_norm_partial_derivative NW g x i (q x).
Proof.
move=> hB hMeas hC hOff hf.
exact: (@bounded_compact_kernel_smooth_input_partial r C i fi g q
  hB hMeas hC hOff (hf 1%N)).
Qed.
End BoundedCompactKernel.

Section TruncatedKernel.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variables (f : X -> U) (K : X -> V).
Local Notation cut A := (fun w => if pselect (A w) then K w else 0).

(** Source for [truncated_kernel_measurable]: Federer 5.2.8, p. 542.
    The kernel restricted to the shell between the balls of radii e
    and rho is Lebesgue measurable. *)
Lemma truncated_kernel_measurable rho e :
  norm_class_zero N NV punctured K ->
  is_measure_measurable_function mu (partial_function_total
    (fun w => (cut (ball rho `\` ball e) w : real_norm_metric_space hNV))).
Proof.
move=> hK.
have hMeasK := @essential_kernel_measurable R m V NV hNV K hK.
have hBalls r := @euclidean_distribution_measure_borel R m (ball r)
  (closed_borel_set (@metric_closed_ball_closed R T 0 r)).
exact: (@measurable_total_cutoff R X (real_norm_metric_space hNV) mu hm
  (ball rho `\` ball e) (fun w => (K w : real_norm_metric_space hNV)) 0
  (@measure_measurable_difference R X mu hm _ _ (hBalls rho) (hBalls e))
  hMeasK).
Qed.

(** Source for [truncated_kernel_bounded]: Federer 5.2.8, p. 542.
    For 0 < e the closure of the shell is a compact subset of the
    punctured space, on which the continuous kernel is bounded. *)
Lemma truncated_kernel_bounded rho e :
  0 < e -> norm_class_zero N NV punctured K ->
  exists C : R, forall w, NV (cut (ball rho `\` ball e) w) <= C.
Proof.
move=> he hK.
pose Q : set T := ball rho `&` ~` [set w | mdist (0 : T) w < e].
have hClosed : closed Q.
  apply: closedI; first exact: (@metric_closed_ball_closed R T 0 rho).
  exact: open_closedC (@metric_open_ball_open R T 0 e).
have hCompact : compact Q.
  apply: (subclosed_compact hClosed
    (@euclidean_norm_closed_ball_compact R m 0 rho)).
  by move=> w [].
have hSub : Q `<=` punctured.
  move=> w [_ hw]; apply/negP => /eqP hw0; apply: hw.
  by rewrite /= hw0 mdistxx.
have [C [hC hBound]] := @norm_class_zero_compact_bounded R X V N NV hN hNV
  punctured Q K hCompact hSub hK.
exists C => w /=.
case: (pselect ((ball rho `\` ball e) w)) => [hw|hw].
- have [hIn hOut] := hw.
  apply: hBound; split; first exact hIn.
  move=> hLess; apply: hOut.
  exact: ltW hLess.
- by rewrite (real_seminorm_zero hNV.1); exact: ltW hC.
Qed.

(** Source for [truncated_kernel_vanishes]: Federer 5.2.8, p. 542.
    The truncated kernel vanishes off the ball of radius rho. *)
Lemma truncated_kernel_vanishes rho e w :
  rho < N w -> cut (ball rho `\` ball e) w = 0.
Proof.
move=> hw /=.
case: (pselect ((ball rho `\` ball e) w)) => [hw'|hw']; last by [].
exfalso; have [hIn _] := hw'; move: hIn.
change (~ (N (0-w) <= rho)).
by rewrite sub0r (real_seminorm_negate hN.1) leNgt hw.
Qed.

(** Source for [truncated_smooth_input_partial]: Federer 5.2.8(1),
    p. 544, the first formula of the proof: for 0 < eps and class-one
    chi, D_i g_eps(x) is the integral over B(0,rho) \ B(0,eps) of
    <D_i chi(x-w), K(w)>. *)
Theorem truncated_smooth_input_partial rho e (i : 'I_m) (fi : X -> U)
    (g q : X -> W) :
  0 < e ->
  norm_bounded_bilinear NU NV NW B ->
  norm_class_zero N NV punctured K ->
  norm_class hN hNU setT f 1%N ->
  (forall z, has_norm_partial_derivative NU f z i (fi z)) ->
  is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) g ->
  is_bilinear_kernel_convolution hNW B fi (cut (ball rho `\` ball e)) q ->
  forall x, has_norm_partial_derivative NW g x i (q x).
Proof.
move=> he hB hK hClass hPartial hConv hq.
have [C hC] := truncated_kernel_bounded rho he hK.
exact: (@bounded_compact_kernel_smooth_input_partial R m U V W NU NV NW
  hNU hNV hNW B f (cut (ball rho `\` ball e)) rho C i fi g q hB
  (truncated_kernel_measurable rho e hK) hC
  (fun w hw => truncated_kernel_vanishes e hw) hClass hPartial hConv hq).
Qed.

(** Source for [truncated_smooth_input_exists]: Federer 5.2.8(1),
    p. 544. For 0 < eps the truncated convolutions of chi and of
    D_i chi exist, and the second is the partial derivative of the
    first. *)
Theorem truncated_smooth_input_exists rho e (i : 'I_m) (fi : X -> U) :
  0 < e ->
  norm_bounded_bilinear NU NV NW B ->
  norm_class_zero N NV punctured K ->
  norm_class hN hNU setT f 1%N ->
  (forall z, has_norm_partial_derivative NU f z i (fi z)) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNW) ->
  exists g q : X -> W,
    is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) g /\
    is_bilinear_kernel_convolution hNW B fi (cut (ball rho `\` ball e)) q /\
    forall x, has_norm_partial_derivative NW g x i (q x).
Proof.
move=> he hB hK hClass hPartial hSepU hSepV hSepW hComplete.
have [C hC] := truncated_kernel_bounded rho he hK.
exact: (@bounded_compact_kernel_smooth_input_exists R m U V W NU NV NW
  hNU hNV hNW B f (cut (ball rho `\` ball e)) rho C i fi hB
  (truncated_kernel_measurable rho e hK) hC
  (fun w hw => truncated_kernel_vanishes e hw) hClass hPartial
  hSepU hSepV hSepW hComplete).
Qed.

(** Source for [truncated_smooth_input_all_orders]: Federer 5.2.8(1),
    p. 544, for an input chi of class infinity. *)
Corollary truncated_smooth_input_all_orders rho e (i : 'I_m)
    (fi : X -> U) (g q : X -> W) :
  0 < e ->
  norm_bounded_bilinear NU NV NW B ->
  norm_class_zero N NV punctured K ->
  norm_class_all_orders hN hNU setT f ->
  (forall z, has_norm_partial_derivative NU f z i (fi z)) ->
  is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) g ->
  is_bilinear_kernel_convolution hNW B fi (cut (ball rho `\` ball e)) q ->
  forall x, has_norm_partial_derivative NW g x i (q x).
Proof.
move=> he hB hK hf.
exact: (truncated_smooth_input_partial he hB hK (hf 1%N)).
Qed.
End TruncatedKernel.
