(** Federer (1969), 5.2.7, p. 542: the two printed
    differentiation identities, for every multiindex of total degree p. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness FiniteCoordinates RealNormUP NormMetric CompleteMetricUP
  NormBoundedBilinearUP NormClassOneUP NormRegularity NormCompactFunctionBound
  NormHigherMultiPartialUP NormIteratedDirectionalUP ContinuousMultilinearSealed SymmetricMultiIndices
  EuclideanLebesgueDimensions EuclideanNormClosedBalls MetricClosedBalls
  VectorDaniellHypotheses PartialFunctionBasic MeasurableFunctionUP LocallyIntegrableVectorFieldUP
  EssentialHomogeneityUP EssentialKernelLocalIntegral EssentialKernelConvolutionUP
  EssentialKernelConvolutionContinuity EssentialKernelSmoothInputExistence
  EssentialKernelFirstDifferentiation EssentialKernelIteratedDifferentiation EssentialKernelMultiPartialClass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelDifferentialIdentities.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation punctured := (fun x:X=>is_true (x!=0)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : norm_bounded_bilinear NU NV NW B.
Hypothesis hDim : (0<m)%N.
Hypotheses (hSepU:is_separable_normed_space hNU) (hSepV:is_separable_normed_space hNV)
  (hSepW:is_separable_normed_space hNW) (hComplete:is_complete_metric_space (real_norm_metric_space hNW)).
Variables (f:X->U) (K:X->V) (g:X->W).
Variable r:R.
Hypothesis hOff:forall x,r<N x -> f x=0.
Hypothesis hConv:is_bilinear_kernel_convolution hNW B f K g.
Local Notation eU := (fun j=>@ContinuousMultilinear.evaluation R j X U N NU hN hNU).
Local Notation nU := (fun j=>@ContinuousMultilinear.norm R j X U N NU hN hNU).
Local Notation eV := (fun j=>@ContinuousMultilinear.evaluation R j X V N NV hN hNV).
Local Notation nV := (fun j=>@ContinuousMultilinear.norm R j X V N NV hN hNV).
Local Notation eW := (fun j=>@ContinuousMultilinear.evaluation R j X W N NW hN hNW).
Local Notation nW := (fun j=>@ContinuousMultilinear.norm R j X W N NW hN hNW).

(** Source for [essential_kernel_convolution_input_derivatives]:
    Federer 5.2.7, p. 542, the final display, D^alpha(chi*K)=(D^alpha chi)*K.
    The compactly supported input has class p. The kernel's local
    summability suffices at all those orders, so its degree is only
    used in the separate local summability theorem. *)
Theorem essential_kernel_convolution_input_derivatives p :
  norm_class hN hNU setT f p -> norm_class_zero N NV punctured K ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  norm_class hN hNW setT g p /\ forall alpha:symmetric_indices m p,
    exists (theta:X->U) (q:X->W),
      (forall x,has_norm_multi_partial N eU nU setT f alpha x (theta x)) /\
      (forall x,has_norm_multi_partial N eW nW setT g alpha x (q x)) /\
      is_bilinear_kernel_convolution hNW B theta K q.
Proof.
move=>hF hK hLocal.
pose S := @metric_closed_ball R T 0 r.
have hCompact := @euclidean_norm_closed_ball_compact R m 0 r.
have [M [hM hNear]] := @norm_class_zero_compact_bounded R X U N NU hN hNU
  setT S f hCompact (fun _ _=>Logic.I) (norm_class_continuous hF).
have hEvery x : NU (f x)<=M.
  case:(pselect (S x))=>[hx|hx]; first exact: hNear x hx.
  have hFar : r<N x.
    rewrite ltNge; apply/negP=>hSmall; apply: hx.
    change (is_true (N (0-x)<=r)).
    by rewrite sub0r (real_seminorm_negate hN.1).
  by rewrite (@hOff x hFar) (real_seminorm_zero hNU.1); exact: ltW hM.
have hG0 := @essential_kernel_convolution_continuous R m U V W NU NV NW hNU hNV hNW
  B f K g r M hDim (ltW hM) hEvery (@hOff) hB hSepV hSepW hK hLocal hConv.
have hIter s k : (size s+k<=p)%N -> exists (theta:X->U) (q:X->W),
    norm_class hN hNU setT theta k /\ (forall x,r<N x ->theta x=0) /\
    is_bilinear_kernel_convolution hNW B theta K q /\
    (forall x,has_norm_iterated_directional NU setT f s x (theta x)) /\
    forall x,has_norm_iterated_directional NW setT g s x (q x).
  move=>hL.
  exact: (@essential_kernel_iterated_input R m U V W NU NV NW hNU hNV hNW
    B hB hDim hSepU hSepV hSepW hComplete r K hK hLocal s k f g (@hOff) (norm_class_lower hL hF) hConv).
have hG : norm_class hN hNW setT g p.
  apply: (@kernel_class_from_iterated_partials R m W NW hNW g p hG0)=>nu hn.
  pose s := [seq (@coordinate_basis R m) i|i<-nu].
  have hs : (size s+1<=p)%N by rewrite /s size_map addn1.
  have [theta [q [hTheta [hThetaOff [hQ [_ hQWord]]]]]] := @hIter s 1%N hs.
  have [D [A [_ [_ [hA _]]]]] := @kernel_convolution_class_one_input R m U V W NU NV NW hNU hNV hNW
    B theta K q r hDim hB hThetaOff hTheta hSepU hSepV hSepW hComplete hK hLocal hQ.
  exists q; split; first by exists A.
  exact hQWord.
split; first exact hG.
move=>alpha.
have [nu [hSize hCount]] := kernel_multiindex_coordinate_word alpha.
pose s := [seq (@coordinate_basis R m) i|i<-nu].
have hs : (size s+0<=p)%N by rewrite /s size_map addn0 hSize.
have [theta [q [_ [_ [hQ [hThetaWord hQWord]]]]]] := @hIter s 0%N hs.
exists theta,q; split.
- move=>x; exact: (@kernel_ordered_multi_partial R m U NU hNU setT f theta p alpha nu
    hSize hCount hF (fun y _=>hThetaWord y) x Logic.I).
- split; last exact hQ.
  move=>x; exact: (@kernel_ordered_multi_partial R m W NW hNW setT g q p alpha nu
    hSize hCount hG (fun y _=>hQWord y) x Logic.I).
Qed.

(** Source for [essential_kernel_convolution_kernel_derivatives]:
    Federer 5.2.7, p. 542, the displayed identity D^alpha(chi*K)=chi*D^alpha K.
    The strict threshold lambda-p>-m is preserved. The input is the
    original bounded measurable field of compact support. *)
Theorem essential_kernel_convolution_kernel_derivatives degree p M :
  (p%:R:R)<m%:R+degree -> 0<=r -> 0<=M -> (forall x,NU (f x)<=M) ->
  is_measure_measurable_function mu (partial_function_total (fun x=>(f x:real_norm_metric_space hNU))) ->
  norm_class_all_orders hN hNV punctured K -> @is_essentially_homogeneous_kernel R X V N degree K ->
  norm_class hN hNW setT g p /\ forall alpha:symmetric_indices m p,
    exists (theta:X->V) (q:X->W),
      (forall x,punctured x ->has_norm_multi_partial N eV nV punctured K alpha x (theta x)) /\
      (forall x,has_norm_multi_partial N eW nW setT g alpha x (q x)) /\
      is_bilinear_kernel_convolution hNW B f theta q.
Proof.
move=>hDegree hr hM hBound hMeas hK hHom.
have hDegree0 : 0<m%:R+degree := le_lt_trans (ler0n _ _) hDegree.
have hK0 := (norm_class_zeroP hN hNV punctured K).1 (hK 0%N).
have hLocal := @essential_kernel_compact_norm_integral R m V NV hNV degree K hDim hDegree0 hK0 hHom.
have hG0 := @essential_kernel_convolution_continuous R m U V W NU NV NW hNU hNV hNW
  B f K g r M hDim hM hBound (@hOff) hB hSepV hSepW hK0 hLocal hConv.
have hIter s : ((size s)%:R:R)<m%:R+degree -> exists (theta:X->V) (q:X->W),
    norm_class_all_orders hN hNV punctured theta /\
    @is_essentially_homogeneous_kernel R X V N (degree-(size s)%:R) theta /\
    is_bilinear_kernel_convolution hNW B f theta q /\
    (forall x,punctured x ->has_norm_iterated_directional NV punctured K s x (theta x)) /\
    forall x,has_norm_iterated_directional NW setT g s x (q x).
  move=>hDs.
  exact: (@essential_kernel_iterated_kernel R m U V W NU NV NW hNU hNV hNW B hB hDim
    hSepU hSepV hSepW hComplete r f M hr hM hBound (@hOff) hMeas s degree K g hDs hK hHom hConv).
have hG : norm_class hN hNW setT g p.
  apply: (@kernel_class_from_iterated_partials R m W NW hNW g p hG0)=>nu hn.
  pose s := [seq (@coordinate_basis R m) i|i<-nu].
  have hs : (size s<p)%N by rewrite /s size_map.
  have hDs : ((size s)%:R:R)<m%:R+degree.
    apply: lt_trans _ hDegree; by rewrite ltr_nat.
  have [theta [q [hTheta [hThetaHom [hQ [_ hQWord]]]]]] := @hIter s hDs.
  have hLe : ((size s).+1%:R:R)<=p%:R by rewrite ler_nat.
  rewrite -[(size s).+1]addn1 natrD in hLe.
  have hThetaDegree : 1<m%:R+(degree-(size s)%:R) by lra.
  have [D [A [_ [hA _]]]] := @essential_kernel_convolution_first_differentiation R m U V W
    NU NV NW hNU hNV hNW B f theta q (degree-(size s)%:R) r M hDim hThetaDegree hr hM
    hB hBound (@hOff) hSepU hSepV hSepW hComplete hMeas hTheta hThetaHom hQ.
  exists q; split; first by exists A.
  exact hQWord.
split; first exact hG.
move=>alpha.
have [nu [hSize hCount]] := kernel_multiindex_coordinate_word alpha.
pose s := [seq (@coordinate_basis R m) i|i<-nu].
have hs : ((size s)%:R:R)<m%:R+degree by rewrite /s size_map hSize.
have [theta [q [_ [_ [hQ [hThetaWord hQWord]]]]]] := @hIter s hs.
exists theta,q; split.
- exact: (@kernel_ordered_multi_partial R m V NV hNV punctured K theta p alpha nu
    hSize hCount (hK p) hThetaWord).
- split; last exact hQ.
  move=>x; exact: (@kernel_ordered_multi_partial R m W NW hNW setT g q p alpha nu
    hSize hCount hG (fun y _=>hQWord y) x Logic.I).
Qed.
End KernelDifferentialIdentities.
