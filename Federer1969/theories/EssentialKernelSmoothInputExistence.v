(** Federer (1969), 5.2.7, p. 542: the first derivative obtained
    by convolving the actual derivative of a compactly supported input. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormClassOneDirectionalField
  NormRegularity NormCompactFunctionBound NormBoundedBilinearUP MetricClosedBalls
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanNormClosedBalls
  VectorDaniellHypotheses CompleteMetricUP SmoothCompactSet LocallyIntegrableVectorFieldUP
  NormClassZeroTotalMeasurable EssentialKernelConvolutionUP EssentialKernelConvolutionExistence
  EssentialKernelInputDifferential EssentialKernelInputLinearDifferential
  EssentialKernelConvolutionContinuity EssentialKernelCoordinateBound FiniteCoordinates
  NormClassOneLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelSmoothInput.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variables (f : X -> U) (K : X -> V) (g : X -> W).

(** Source for [kernel_convolution_has_input_differential]: Federer
    5.2.7, p. 542, the last display for first order. Every derivative
    of the input in a fixed direction is continuous and has compact
    support by the compact-support laws reused from 4.1.1. These
    actual convolution values constitute the differential of g. *)
Theorem kernel_convolution_has_input_differential (r:R) :
  norm_bounded_bilinear NU NV NW B ->
  (forall z, r<N z -> f z=0) -> norm_class hN hNU setT f 1%N ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space (real_norm_metric_space hNW) ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  is_bilinear_kernel_convolution hNW B f K g ->
  exists (D : X->Hom X U) (A : X->Hom X W),
    is_norm_class_one_field N NU setT f D /\
    (forall x, r<N x -> D x=0) /\
    (forall x, has_norm_differential N NW setT g x (A x)) /\
    forall v, is_bilinear_kernel_convolution hNW B (fun z=>D z v) K (fun z=>A z v).
Proof.
move=>hB hOff hClass hSepU hSepV hSepW hComplete hLocal hConv.
have [D hD] := (norm_class_firstP hN hNU setT f).1 hClass.
pose S := @metric_closed_ball R T 0 r.
have hCompact := @euclidean_norm_closed_ball_compact R m 0 r.
pose C := @Build_smooth_compact_set R X N hN setT S (fun _ _=>Logic.I) hCompact.
have far_from_ball x : ~S x -> r<N x.
  move=>hx; rewrite ltNge; apply/negP=>hSmall; apply: hx.
  change (is_true (N (0-x)<=r)).
  by rewrite sub0r (real_seminorm_negate hN.1).
have hCompactOff x : ~S x -> f x=0 by move=>hx; exact: hOff (far_from_ball x hx).
have hDAt x : has_norm_differential N NU setT f x (D x) :=
  norm_class_one_differential hD Logic.I.
have hDZero x : ~S x -> D x=0.
  exact: (@norm_differential_zero_off_compact R X U N NU hN hNU C f D hCompactOff hDAt x).
have hDOff x : r<N x -> D x=0.
  move=>hx; apply: hDZero.
  move=>hSmall; change (is_true (N (0-x)<=r)) in hSmall.
  by move:hSmall; rewrite sub0r (real_seminorm_negate hN.1) (lt_geF hx).
have hDirectional (v:X) : exists G, is_bilinear_kernel_convolution hNW B (fun z=>D z v) K G.
  have hDC := @norm_class_one_directional_continuous R X U N NU hN hNU setT f D v hD.
  have hMeas := @norm_class_zero_total_measurable R X U N NU hN hNU mu hm
    (@euclidean_distribution_measure_open R m) (fun z=>D z v) hDC.
  have [M [hM hBound]] := @norm_class_zero_compact_bounded R X U N NU hN hNU
    setT S (fun z=>D z v) hCompact (fun _ _=>Logic.I) hDC.
  have hEvery x : NU (D x v)<=M.
    case: (pselect (S x))=>[hx|hx]; first exact: hBound x hx.
    by rewrite (hDZero x hx) hom_zeroE (real_seminorm_zero hNU.1); exact: ltW hM.
  have hOutside x : r<N x -> D x v=0 by move=>hx; rewrite (hDOff x hx) hom_zeroE.
  exact: (@bilinear_kernel_convolution_exists R m U V W NU NV NW hNU hNV hNW
    B hB (fun z=>D z v) K r M (ltW hM) hEvery hOutside hSepU hSepV hSepW hComplete hMeas hLocal).
have [A hA] := @kernel_convolution_input_linear_differential R m U V W NW hNW B K D hB.1 hDirectional.
exists D,A; split; first exact hD.
split; first exact hDOff.
split; last exact hA.
exact: (@kernel_convolution_input_first_differential R m U V W NU NV NW hNU hNV hNW
  B f K g D A r hB hOff hDOff hClass hDAt hLocal hConv hA).
Qed.

(** Source for [kernel_convolution_class_one_input]: Federer
    5.2.7, p. 542, class one of the convolution when the input
    is of class one. Compact support passes to each derivative.
    The continuity estimate for their convolutions gives the
    full operator-norm continuity of the differential. *)
Theorem kernel_convolution_class_one_input r :
  (0<m)%N -> norm_bounded_bilinear NU NV NW B ->
  (forall z, r<N z -> f z=0) -> norm_class hN hNU setT f 1%N ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space (real_norm_metric_space hNW) ->
  norm_class_zero N NV (fun x=>is_true (x!=0)) K ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  is_bilinear_kernel_convolution hNW B f K g ->
  exists (D:X->Hom X U) (A:X->Hom X W),
    is_norm_class_one_field N NU setT f D /\
    (forall x, r<N x -> D x=0) /\
    is_norm_class_one_field N NW setT g A /\
    forall v, is_bilinear_kernel_convolution hNW B (fun z=>D z v) K (fun z=>A z v).
Proof.
move=>hDim hB hOff hClass hSepU hSepV hSepW hComplete hKContinuous hLocal hConv.
have [D [A [hD [hDOff [hActual hA]]]]] := @kernel_convolution_has_input_differential r hB hOff
  hClass hSepU hSepV hSepW hComplete hLocal hConv.
have hClass0 : norm_class_zero N NW setT g.
  exact: (@norm_everywhere_differentiable_class_zero R X W N NW hNW setT g A (fun x _=>hActual x)).
pose S := @metric_closed_ball R T 0 r.
have hCompact := @euclidean_norm_closed_ball_compact R m 0 r.
have hOutside x : ~S x -> r<N x.
  move=>hx; rewrite ltNge; apply/negP=>hn; apply: hx.
  change (is_true (N (0-x)<=r)).
  by rewrite sub0r (real_seminorm_negate hN.1).
have hDirectional v : norm_class_zero N NW setT (fun z=>A z v).
  have hDC := @norm_class_one_directional_continuous R X U N NU hN hNU setT f D v hD.
  have [M [hM hBound]] := @norm_class_zero_compact_bounded R X U N NU hN hNU
    setT S (fun z=>D z v) hCompact (fun _ _=>Logic.I) hDC.
  have hEvery x : NU (D x v)<=M.
    case:(pselect (S x))=>[hx|hx]; first exact: hBound x hx.
    by rewrite (hDOff _ (hOutside x hx)) hom_zeroE (real_seminorm_zero hNU.1); exact: ltW hM.
  have hZero x (hx:r<N x) : D x v=0 by rewrite (hDOff x hx) hom_zeroE.
  exact: (@essential_kernel_convolution_continuous R m U V W NU NV NW hNU hNV hNW
    B (fun z=>D z v) K (fun z=>A z v) r M hDim (ltW hM) hEvery hZero hB hSepV hSepW
    hKContinuous hLocal (hA v)).
exists D,A; split; first exact hD.
split; first exact hDOff.
split; last exact hA.
constructor; first exact hClass0.
- by move=>x _; exact: hActual.
- apply: (@kernel_differential_coordinate_continuous R m W NW hNW setT A)=>i.
  exact: hDirectional.
Qed.
End KernelSmoothInput.
