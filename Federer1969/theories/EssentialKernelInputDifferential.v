(** Federer (1969), 5.2.7, p. 542: differentiating the smooth
    input in the original convolution formula. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates FiniteNormEquivalence
  RealNormUP NormMetric NormBoundedBilinearUP NormDifferentialUP NormOpenDomainLaws
  NormRegularity NormFirstTaylorCompactRemainder NormFiniteLinearBound CompactKernelSourceBall
  EuclideanLebesgueDimensions SmoothCompactSet LocallyIntegrableVectorFieldUP
  MeasureVectorIntegralUP TotalVectorIntegralArithmetic TotalVectorIntegralEstimate
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic EssentialKernelConvolutionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelInputDifferential.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variables (f : X -> U) (K : X -> V) (g : X -> W).
Variables (D : X->Hom X U) (A : X->Hom X W).

(** Source for [kernel_convolution_input_first_differential]: Federer
    5.2.7, p. 542, the final differentiation assertion, for order one.
    The proposed linear differential is evaluated by integrating the
    input differential. The uniform first Taylor remainder on a compact
    ball gives the original differential after integration. *)
Theorem kernel_convolution_input_first_differential r :
  norm_bounded_bilinear NU NV NW B ->
  (forall z, r<N z -> f z=0) ->
  (forall z, r<N z -> D z=0) ->
  norm_class hN hNU setT f 1%N ->
  (forall z, has_norm_differential N NU setT f z (D z)) ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  is_bilinear_kernel_convolution hNW B f K g ->
  (forall v, is_bilinear_kernel_convolution hNW B (fun z=>D z v) K (fun z=>A z v)) ->
  forall x, has_norm_differential N NW setT g x (A x).
Proof.
move=>[hLinear [C [hC hBound]]] hOff hDOff hClass hD hLocal hConv hA x.
constructor; first exact: norm_full_domain_interior.
- exact: (@norm_finite_linear_bounded R X W N NW hN hNW m
    (@coordinate_basis R m) (@coordinate_basisP R m) (A x)).
- move=>e he.
  pose S := @Build_smooth_compact_set R X N hN setT [set w|N (w-x)<=r+1]
    (fun _ _=>Logic.I) (@finite_norm_closed_ball_compact R X m (@coordinate_basis R m)
      (@coordinate_basisP R m) N hN x (r+1)).
  have [b hb] := locally_integrable_vector_compact_norm hLocal S.
  pose p := (C+1)*(`|b|+1).
  have hp : 0<p by rewrite /p mulr_gt0; have := normr_ge0 b; lra.
  pose c := e/p.
  have hc : 0<c by rewrite /c divr_gt0.
  have hcP : c * p = e by rewrite /c divfK ?gt_eqF.
  pose L := [set z:X|N (z-0)<=r+1].
  have hL := @finite_norm_closed_ball_compact R X m (@coordinate_basis R m)
    (@coordinate_basisP R m) N hN 0 (r+1).
  have [d [hd hRem]] := @norm_first_taylor_compact_remainder R X U N NU hN hNU
    setT L f hClass hL (fun _ _=>Logic.I) c hc.
  exists (Num.min d 1); split; first by rewrite lt_min hd ltr01.
  move=>h _; rewrite lt_min=>/andP [hHd hH1].
  pose delta w := f (x+h-w)-f (x-w)-D (x-w) h.
  pose F w := B (delta w) (K w).
  have hDiff := @total_vector_integral_subtract R X W NW hNW mu hm
    (fun w=>B (f (x+h-w)) (K w)) (fun w=>B (f (x-w)) (K w))
    (g (x+h)) (g x) (hConv (x+h)) (hConv x).
  have hErr := @total_vector_integral_subtract R X W NW hNW mu hm _
    (fun w=>B (D (x-w) h) (K w)) _ (A x h) hDiff (hA h x).
  have hErrF : is_measure_vector_integral mu
      (partial_function_total (fun w=>(F w:real_norm_metric_space hNW))) (g (x+h)-g x-A x h).
    have hEq : (fun w:X=>B (f (x+h-w)) (K w)-B (f (x-w)) (K w)-B (D (x-w) h) (K w))=F.
      apply: funext=>w.
      pose T := @HomMap R U W (B^~ (K w)) (introT (asboolP _) (hLinear.1 (K w))).
      change (T (f (x+h-w))-T (f (x-w))-T (D (x-w) h)=T (delta w)).
      by rewrite /delta !linearB.
    by rewrite hEq in hErr.
  pose a := (C*c)*N h.
  have hScalar := @real_total_integral_scale R X mu hm _ b a hb.
  have hIntegral : NW (g (x+h)-g x-A x h)<=a*b.
    apply: (@total_vector_integral_dominated_norm R X W NW hNW mu hm F _ _ _ hErrF hScalar)=>w.
    case:(pselect (smooth_compact_carrier S w))=>hw.
    * have hBase : L (x-w).
        change (is_true (N (x-w-0)<=r+1)).
        by rewrite subr0 (real_seminorm_subtract hN.1 x w).
      have hXY : x+h-w=x-w+h by rewrite addrAC.
      have hEst : NU (delta w)<=c*N h by rewrite /delta hXY; exact: (hRem _ _ hBase hHd _ (hD _)).
      apply: le_trans (hBound (delta w) (K w)) _.
      have hP := ler_wpM2r (real_seminorm_nonnegative hNV.1 (K w)) hEst.
      have hCP := ler_wpM2l hC hP.
      by rewrite [C*((c*N h)*NV (K w))]mulrA [C*(c*N h)]mulrA in hCP.
    * have hFar : r+1<N (w-x).
        rewrite ltNge; apply/negP=>hClose; exact: hw hClose.
      have [hOld hNew] := @norm_kernel_source_ball_shift R X N hN x h w r hH1 hFar.
      have hZero : delta w=0 by rewrite /delta (hOff _ hOld) (hOff _ hNew) (hDOff _ hOld) hom_zeroE subrr subr0.
      apply: le_trans (hBound (delta w) (K w)) _.
      by rewrite hZero (real_seminorm_zero hNU.1) !mul0r !mulr0.
  apply: le_trans hIntegral _.
  have hB := ler_norm b.
  have hRest : C*b<=p by rewrite /p; have := normr_ge0 b; nra.
  have hScaled := ler_wpM2l (ltW hc) hRest.
  rewrite hcP in hScaled.
  have hN0 := real_seminorm_nonnegative hN.1 h.
  have hDone := ler_wpM2r hN0 hScaled.
  have hEq : a*b = (c*(C*b))*N h by rewrite /a; ring.
  by rewrite hEq.
Qed.
End KernelInputDifferential.
