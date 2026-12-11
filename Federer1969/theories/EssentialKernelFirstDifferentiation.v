(** Federer (1969), 5.2.7, p. 542: differentiation of the
    singular kernel when its degree exceeds 1-m. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness FiniteCoordinates RealNormUP NormMetric CompleteMetricUP
  NormDifferentialUP NormDifferentialLocal NormDifferentialLocalAgreement NormClassOneUP
  NormRegularity NormFiniteLinearBound NormBoundedBilinearUP InnerConvex NormUniformDifferentialLimit
  EuclideanLebesgueDimensions MetricClosedBalls EuclideanNormClosedBalls
  VectorDaniellHypotheses PartialFunctionBasic MeasurableFunctionUP LocallyIntegrableVectorFieldUP
  ContinuousFieldLocalIntegrability LocallyBoundedMeasurableFieldIntegrability
  ExtendedRealReciprocalBounds HausdorffFibreCutoffs
  AnnularCutoffUP AnnularCutoffSealed EssentialHomogeneityUP EssentialKernelLocalIntegral
  EssentialKernelConvolutionUP EssentialKernelConvolutionExistence EssentialKernelConvolutionContinuity
  EssentialKernelCoordinateBound EssentialKernelDirectionalDerivative
  EssentialKernelDifferentialFamily EssentialKernelSmoothKernelDifferential
  EssentialKernelCompactApproximation EssentialKernelApproximationLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FirstKernelDifferentiation.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation ball := (fun r=>@metric_closed_ball R T 0 r).
Local Notation punctured := (fun x:X=>is_true (x!=0)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variables (f:X->U) (K:X->V) (g:X->W).

(** Source for [essential_kernel_convolution_first_differentiation]:
    Federer 5.2.7, p. 542, the assertion for p=1. Differentiate the
    smooth compact approximations by the rule of 4.1.2. Their values
    and all coordinate derivatives converge locally uniformly,
    with the inner cutoff error controlled by the strict degree bound.
    The differential is the actual original convolution with DK. *)
Theorem essential_kernel_convolution_first_differentiation degree r M :
  (0<m)%N -> 1<m%:R+degree -> 0<=r -> 0<=M ->
  norm_bounded_bilinear NU NV NW B -> (forall x, NU (f x)<=M) -> (forall x, r<N x -> f x=0) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space (real_norm_metric_space hNW) ->
  is_measure_measurable_function mu (partial_function_total (fun x=>(f x:real_norm_metric_space hNU))) ->
  norm_class_all_orders hN hNV punctured K -> @is_essentially_homogeneous_kernel R X V N degree K ->
  is_bilinear_kernel_convolution hNW B f K g ->
  exists (D:X->Hom X V) (L:X->Hom X W),
    (forall x, punctured x -> has_norm_differential N NV punctured K x (D x)) /\
    is_norm_class_one_field N NW setT g L /\
    forall v, is_bilinear_kernel_convolution hNW B f (fun x=>D x v) (fun x=>L x v).
Proof.
move=>hDim hDegree hr hM hB hBound hOff hSepU hSepV hSepW hComplete hMeas hK hHom hG.
have [hBilinear [C [hC hPair]]] := hB.
have [D hD] := (norm_class_firstP hN hNV punctured K).1 (hK 1%N).
have hDAt x (hx:punctured x) := norm_class_one_differential hD hx.
have hK0 := (norm_class_zeroP hN hNV punctured K).1 (hK 0%N).
have hDegree0 : 0<m%:R+degree := lt_trans ltr01 hDegree.
have hLocal := @essential_kernel_compact_norm_integral R m V NV hNV degree K hDim hDegree0 hK0 hHom.
have hDerivative v := @essential_kernel_first_directional_derivative R m V NV hNV K D degree v hK hHom hDAt.
have hDegreeD : 0<m%:R+(degree-1) by rewrite addrA subr_gt0.
have hD0 v := (norm_class_zeroP hN hNV punctured (fun x=>D x v)).1 ((hDerivative v).1 0%N).
have hLocalD v := @essential_kernel_compact_norm_integral R m V NV hNV (degree-1) (fun x=>D x v)
  hDim hDegreeD (hD0 v) (hDerivative v).2.
have hLocalF : @is_locally_integrable_vector_field R X U N NU hN hNU mu f.
  apply: (@locally_bounded_measurable_field_locally_integrable R m U NU hNU f hMeas)=>compact_set.
  by exists M; split=>// x _; exact: hBound.
have [L hL] := @kernel_convolution_differential_family_exists R m U V W NU NV NW hNU hNV hNW
  B f D r M hB hM hBound hOff hSepU hSepV hSepW hComplete hMeas hLocalD.
have hClass0 := @essential_kernel_convolution_continuous R m U V W NU NV NW hNU hNV hNW
  B f K g r M hDim hM hBound hOff hB hSepV hSepW hK0 hLocal hG.
have hClassD i := @essential_kernel_convolution_continuous R m U V W NU NV NW hNU hNV hNW
  B f (fun x=>D x (@coordinate_basis R m i)) (fun x=>L x (@coordinate_basis R m i)) r M
  hDim hM hBound hOff hB hSepV hSepW (hD0 (@coordinate_basis R m i)) (hLocalD (@coordinate_basis R m i))
  (hL (@coordinate_basis R m i)).
have hLContinuous := @kernel_differential_coordinate_continuous R m W NW hNW setT L hClassD.
have hDiff x0 : has_norm_differential N NW setT g x0 (L x0).
  pose a := N x0+1.
  pose S : set X := [set x|N x<a].
  have hA0 : 0<a.
    apply: lt_le_trans ltr01 _.
    by rewrite /a lerDr; exact: real_seminorm_nonnegative hN.1 x0.
  have hx0 : S x0 by change (is_true (N x0<N x0+1)); rewrite ltrDl ltr01.
  have hA x : S x -> norm_domain_interior N S x.
    move=>hx; change (is_true (N x<a)) in hx.
    exists (a-N x); split; first by rewrite subr_gt0.
    move=>h hh; change (is_true (N (x+h)<a)).
    have hTri := real_seminorm_triangle hN.1 x h.
    apply: le_lt_trans hTri _.
    by move: hh; rewrite ltrBrDl.
  have hConvex : is_inner_convex S.
    move=>x y hx hy s hs hs1.
    change (is_true (N x<a)) in hx.
    change (is_true (N y<a)) in hy.
    have hs0 : 0<=1-s by rewrite subr_ge0.
    have hMax : Num.max (N x) (N y)<a by rewrite gt_max hx hy.
    have hTri := real_seminorm_triangle hN.1 ((1-s)*:x) (s*:y).
    rewrite !(real_seminorm_scale hN.1) (ger0_norm hs0) (ger0_norm hs) in hTri.
    have hX : N x<=Num.max (N x) (N y) by rewrite le_max lexx.
    have hY : N y<=Num.max (N x) (N y) by rewrite le_max lexx orbT.
    have hBoth := lerD (ler_wpM2l hs0 hX) (ler_wpM2l hs hY).
    rewrite -mulrDl subrK mul1r in hBoth.
    exact: le_lt_trans (le_trans hTri hBoth) hMax.
  pose s := r+a+1.
  have hRA : 0<=r+a := addr_ge0 hr (ltW hA0).
  have hs : 0<s by apply: lt_le_trans ltr01 _; rewrite /s lerDr.
  have hSupport x w : S x -> f (x-w)!=0 -> N w<s.
    move=>hx hw.
    have hLess : N (x-w)<=r.
      rewrite leNgt; apply/negP=>hNw.
      by move: hw; rewrite (hOff _ hNw) eqxx.
    have hT := real_seminorm_triangle hN.1 (w-x) x.
    rewrite subrK (real_seminorm_subtract hN.1 w x) in hT.
    change (is_true (N x<a)) in hx.
    have hRadius : r+N x<s.
      rewrite /s -addrA ltrD2l.
      apply: lt_trans hx _; by rewrite ltrDl ltr01.
    exact (le_lt_trans (le_trans hT (lerD hLess (lexx (N x)))) hRadius).
  have hOutside rad w : ~ball rad w -> rad<N w.
    move=>hw; rewrite ltNge; apply/negP=>hSmall; apply: hw.
    change (is_true (N (0-w)<=rad)).
    by rewrite sub0r (real_seminorm_negate hN.1).
  pose t := (1/2:R).
  have ht : 0<t<1 by apply/andP; split; rewrite /t; lra.
  pose u := @AnnularCutoff.value R X (@euclidean_inner_product R m) ip m
    (@coordinate_basis R m) (@coordinate_basisP R m) t ht.
  pose Ccut := @AnnularCutoff.bound R X (@euclidean_inner_product R m) ip m
    (@coordinate_basis R m) (@coordinate_basisP R m) t ht.
  have hCut := @AnnularCutoff.laws R X (@euclidean_inner_product R m) ip m
    (@coordinate_basis R m) (@coordinate_basisP R m) t ht.
  have hCcut := annular_cutoff_bound_positive hCut.
  pose rho (n:nat) := (n.+1%:R : R)^-1.
  have hRhoPos n : 0<rho n by rewrite /rho invr_gt0 ltr0n.
  have hRhoSmall d : 0<d -> exists n,forall j,(n<=j)%N ->rho j<=d.
    move=>hd.
    have [n hn] := @positive_reciprocal_nat_small R d hd.
    exists n=>j hj.
    exact: le_trans (@fibre_reciprocal_cutoff_antitone R n j hj) (ltW hn).
  have hExists n := @essential_kernel_compact_approximation R m V NV hNV K D t Ccut s u
    (rho n) (andP ht).1 hs (hRhoPos n) hCut hK hDAt.
  have [F hF] := choice hExists.
  have [E hE] := choice hF.
  have hFClass n := (hE n).1.
  have hED n := (hE n).2.1.
  have hEOff n := (hE n).2.2.1.
  have hEEqual n := (hE n).2.2.2.1.
  have hFErr n := (hE n).2.2.2.2.1.
  have hEErr n := (hE n).2.2.2.2.2.
  have hFLocal n := @continuous_field_locally_norm_integrable R m V NV hNV (F n)
    ((norm_class_zeroP hN hNV setT (F n)).1 (hFClass n 0%N)).
  have hELocal n v := @continuous_field_locally_norm_integrable R m V NV hNV (fun x=>E n x v)
    ((norm_class_zeroP hN hNV setT _).1
      (@actual_directional_derivative_class R m V NV hNV (F n) (E n) setT 0%N v
        (hFClass n 1%N) (fun x _=>hED n x))).
  have hGC n := @bilinear_kernel_convolution_exists R m U V W NU NV NW hNU hNV hNW
    B hB f (F n) r M hM hBound hOff hSepU hSepV hSepW hComplete hMeas (hFLocal n).
  have [G hGJ] := choice hGC.
  have hDC n := @kernel_convolution_differential_family_exists R m U V W NU NV NW hNU hNV hNW
    B f (E n) r M hB hM hBound hOff hSepU hSepV hSepW hComplete hMeas (hELocal n).
  have [LJ hLJ] := choice hDC.
  have hGDiff n := @kernel_convolution_smooth_kernel_first_differential R m U V W NU NV NW hNU hNV hNW
    B f (F n) (G n) (E n) (LJ n) ((s+1)/t) hB
    (fun x hx=>(hEOff n x hx).1) (fun x hx=>(hEOff n x hx).2)
    (hFClass n 1%N) (hED n) hLocalF hSepW (hGJ n) (hLJ n).
  have hP n x w (hx:S x) (hw:f (x-w)!=0) (hW:~ball (rho n) w) :=
    hEEqual n w (hSupport x w hx hw) (hOutside _ _ hW).
  have hValLim := @essential_kernel_approximation_value_limit R m U V W NU NV NW hNU hNV hNW
    B f K C M hBilinear hC hM hPair hBound S rho hRhoPos hRhoSmall g F G hDim hLocal hG hGJ
    (fun n x w hx hw hW=>(hP n x w hx hw hW).1) (fun n x w hx hw _=>hFErr n w (hSupport x w hx hw)).
  have hDLim v := @essential_kernel_approximation_direction_limit R m U V W NU NV NW hNU hNV hNW
    B f K C M hBilinear hC hM hPair hBound S rho hRhoPos hRhoSmall degree Ccut v D
    (fun x=>L x v) E (fun n x=>LJ n x v) hDim hDegree (ltW hCcut) hK0 hHom (hLocalD v) (hL v)
    (fun n=>hLJ n v) (fun n x w hx hw hW=>(hP n x w hx hw hW).2)
    (fun n x w hx hw _=>hEErr n w v (hSupport x w hx hw)).
  have [J [hJ hCoord]] := @kernel_differential_coordinate_bound R m W NW hNW.
  have hUniform e : 0<e -> exists n, forall j,(n<=j)%N -> forall x,S x -> forall v,
      NW ((LJ j x-L x) v)<=e*N v.
    move=>he.
    pose b := e/J.
    have hb : 0<b by rewrite /b divr_gt0.
    have hTail (i:'I_m) := hDLim (@coordinate_basis R m i) b hb.
    have [n hn] := choice hTail.
    pose j0 := \max_(i:'I_m) n i.
    exists j0=>j hj x hx v.
    have hIndex i : (n i<=j0)%N by rewrite /j0; exact: leq_bigmax.
    have hBefore i : (n i<=j)%N := leq_trans (hIndex i) hj.
    have hAt i : NW ((LJ j x-L x) (@coordinate_basis R m i))<=b.
      change (is_true (NW (LJ j x (@coordinate_basis R m i)-L x (@coordinate_basis R m i))<=b)).
      exact: ltW (hn i j (hBefore i) x hx).
    have hEst := hCoord (LJ j x-L x) b (ltW hb) hAt v.
    have hProduct : J*b=e by rewrite /b mulrC divfK ?gt_eqF.
    by rewrite hProduct in hEst.
  have hRestriction n x (hx:S x) := @norm_differential_restrict R X W N NW setT S
    (G n) x (LJ n x) (fun _ _=>Logic.I) (hA x hx) (hGDiff n x).
  have hBounded x (_:S x) := @norm_finite_linear_bounded R X W N NW hN hNW m
    (@coordinate_basis R m) (@coordinate_basisP R m) (L x).
  have hPoint x (hx:S x) (e:R) (he:0<e) : exists n,forall j,(n<=j)%N -> NW (G j x-g x)<e.
    have [n hn] := hValLim e he; exists n=>j hj; exact: hn j hj x hx.
  have hLimit := @norm_uniform_differential_limit R X W N NW hN hNW S G LJ g L
    hConvex hRestriction hBounded hPoint hUniform x0 hx0.
  have [d [hd hNear]] := hA x0 hx0.
  apply: (@norm_differential_local_agreement R X W N NW hN S setT g g x0 (L x0) d hd _ _ hLimit).
  - move=>h hh; split; first by [].
    by move=>_; exact: hNear h hh.
  - by [].
exists D,L; split; first exact hDAt.
split; last exact hL.
constructor; [exact hClass0|by move=>x _; exact: hDiff|exact hLContinuous].
Qed.
End FirstKernelDifferentiation.
