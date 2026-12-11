(** Federer (1969), 5.2.7, p. 542: the original convolution
    with a bounded input of compact support is continuous. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormClassOneUP NormOpenDomainLaws
  TensorUP NormBoundedBilinearUP MetricClosedBalls EuclideanLebesgueDimensions VectorDaniellHypotheses
  MeasureIntegralUP SummableRealFunctionUP ExtendedRealOrderTopology
  LocallyIntegrableVectorFieldUP EssentialKernelConvolutionUP
  EssentialKernelConvolutionDifference EssentialKernelTranslationContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EssentialKernelConvolutionContinuity.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variables (f : X -> U) (K : X -> V) (g : X -> W).

(** Source for [essential_kernel_convolution_bounded_difference]:
    Federer 5.2.7, p. 542, both lines of the translated difference
    estimate. The scalar norm integral is finite for every shift.
    For endomorphism evaluation its coefficient C is one. *)
Theorem essential_kernel_convolution_bounded_difference (x h:X) (r C M:R) :
  bilinear B -> 0<=C -> (forall u v, NW (B u v)<=C*(NU u*NV v)) ->
  (forall u, NU (f u)<=M) -> (forall u, ~ (@metric_closed_ball R T x r u) -> f u=0) ->
  is_separable_normed_space hNV -> is_separable_normed_space hNW ->
  @is_locally_integrable_vector_field R X V N NV hN hNV (@euclidean_lebesgue_measure R m) K ->
  is_bilinear_kernel_convolution hNW B f K g ->
  exists a:R, is_measure_integral (@euclidean_lebesgue_measure R m) (real_total_integrand
    (fun w=>if pselect (@metric_closed_ball R T 0 r w) then NV (K (w+h)-K w) else 0)) a%:E /\
    NW (g (x+h)-g x)<=(C*M)*a.
Proof.
move=>hB hC hPair hBound hOff hSepV hSepW hLocal hConv.
pose S := @metric_closed_ball R T 0 r.
have hSupport w : ~S w -> f (x-w)=0.
  move=>hw; apply: hOff=>hNear; apply: hw.
  change (is_true (N (x-(x-w))<=r)) in hNear.
  rewrite opprB [x+(w-x)]addrC subrK in hNear.
  change (is_true (N (0-w)<=r)).
  by rewrite sub0r (real_seminorm_negate hN.1).
have [a ha] := @essential_kernel_translation_integral_exists R m V NV hNV K r h hSepV hLocal.
exists a; split; first exact ha.
exact: (@bilinear_kernel_convolution_difference_bound R m U V W NU NV NW hNU hNV hNW
  B f K g x h C M a S hB hC hPair hBound hSupport hSepW hConv ha).
Qed.

(** Source for [essential_kernel_convolution_continuous]: Federer
    5.2.7, p. 542, the continuity assertion after the translated
    difference estimate. At each evaluation point one fixed ball
    contains the shifted input support. The local L1 translation
    continuity on that ball controls the change in the output. *)
Theorem essential_kernel_convolution_continuous r M :
  (0<m)%N -> 0<=M -> (forall u, NU (f u)<=M) -> (forall u, r<N u -> f u=0) ->
  norm_bounded_bilinear NU NV NW B ->
  is_separable_normed_space hNV -> is_separable_normed_space hNW ->
  norm_class_zero N NV (fun x=>is_true (x!=0)) K ->
  @is_locally_integrable_vector_field R X V N NV hN hNV (@euclidean_lebesgue_measure R m) K ->
  is_bilinear_kernel_convolution hNW B f K g ->
  norm_class_zero N NW setT g.
Proof.
move=>hDim hM hBound hOff [hB [C [hC hPair]]] hSepV hSepW hContinuous hLocal hConv x _.
split; first exact: norm_full_domain_interior.
move=>e he.
pose radius := Num.max 0 r+N x+1.
have hRadius : 0<radius.
  have h1 : 0<=Num.max 0 r by rewrite le_max lexx.
  have h2 := real_seminorm_nonnegative hN.1 x.
  rewrite /radius; lra.
pose S := @metric_closed_ball R T 0 radius.
have hSup w : ~S w -> f (x-w)=0.
  move=>hw; apply: hOff.
  have hFar : radius<N w.
    rewrite ltNge; apply/negP=>hW; apply: hw.
    change (is_true (N (0-w)<=radius)).
    by rewrite sub0r (real_seminorm_negate hN.1).
  have hRad : r<=Num.max 0 r by rewrite le_max lexx orbT.
  have hTri := real_seminorm_triangle hN.1 (w-x) x.
  rewrite subrK (real_seminorm_subtract hN.1 w x) in hTri.
  rewrite /radius in hFar; lra.
pose eps := e/(C*M+1).
have hCM : 0<=C*M := mulr_ge0 hC hM.
have hCM1 : 0<C*M+1 by lra.
have heps : 0<eps by rewrite /eps divr_gt0.
have [delta [hDelta hLone]] := @essential_kernel_translation_integral_small R m V NV hNV K
  radius eps hDim hRadius heps hSepV hContinuous hLocal.
exists delta; split=>// h _ hh.
have [a [ha hSmall]] := hLone h hh.
have hEstimate := @bilinear_kernel_convolution_difference_bound R m U V W NU NV NW hNU hNV hNW
  B f K g x h C M a S hB hC hPair hBound hSup hSepW hConv ha.
have hMul : eps*(C*M+1)=e by rewrite /eps divfK ?gt_eqF.
apply: le_lt_trans (le_trans hEstimate (ler_wpM2l hCM (ltW hSmall))) _.
by rewrite -hMul mulrDr mulr1 [(C*M)*eps]mulrC ltrDl.
Qed.
End EssentialKernelConvolutionContinuity.
