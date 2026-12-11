(** Federer (1969), 5.2.7, p. 542: the two differentiation
    rules iterated in arbitrary sequences of coordinate directions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric CompleteMetricUP NormBoundedBilinearUP
  NormDifferentialUP NormDifferentialDirectional NormClassOneUP NormRegularity
  NormIteratedDirectionalUP NormIteratedDirectionalLaws EssentialHomogeneityUP
  VectorDaniellHypotheses PartialFunctionBasic MeasurableFunctionUP EuclideanLebesgueDimensions
  LocallyIntegrableVectorFieldUP EssentialKernelConvolutionUP EssentialKernelSmoothInputExistence
  EssentialKernelDirectionalDerivative EssentialKernelFirstDifferentiation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [kernel_iterated_direction_step]: Federer 5.2.7,
    p. 542, repeated differentiation of the convolution. Extend the
    exact recurrence of 3.1.11 by one actual norm differential on
    the original domain. Values outside that domain have no role. *)
Lemma kernel_iterated_direction_step (R:realType) (X Y:lmodType R)
    (NX:X->R) (NY:Y->R) (hNX:is_real_norm NX) (hNY:is_real_norm NY)
    (A:X->Prop) (f F:X->Y) (D:X->Hom X Y) (s:seq X) (v:X) :
  (forall x, A x -> has_norm_iterated_directional NY A f s x (F x)) ->
  (forall x, A x -> has_norm_differential NX NY A F x (D x)) ->
  forall x, A x -> has_norm_iterated_directional NY A f (v::s) x (D x v).
Proof.
move=>hF hD x hx; exists F; split.
- move=>y z hz.
  have hy := @norm_iterated_directional_domain R X Y NY A f s y z hz.
  exact: (@norm_iterated_directional_unique R X Y NY hNY A f s y (F y) z (hF y hy) hz).
- split; last exact: (norm_differential_directional_limit hNX hNY (hD x hx) v).
  have [r [hr hBall]] := norm_differential_interior (hD x hx).
  have hv := real_seminorm_nonnegative hNX.1 v.
  have hDen : 0<NX v+1 by apply: lt_le_trans ltr01 _; rewrite lerDr.
  exists (r/(NX v+1)); split; first by rewrite divr_gt0.
  move=>t ht.
  have hT : `|t|*(NX v+1)<r by move:ht; rewrite ltr_pdivlMr.
  have hNorm : NX (t*:v)<r.
    rewrite (real_seminorm_scale hNX.1).
    apply: le_lt_trans _ hT.
    have hVle : NX v<=NX v+1 by rewrite lerDl ler01.
    exact (ler_wpM2l (normr_ge0 t) hVle).
  exists (F (x+t*:v)); exact: hF (x+t*:v) (hBall (t*:v) hNorm).
Qed.

Section KernelIteration.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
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
Variable r : R.

(** Source for [essential_kernel_iterated_input]: Federer 5.2.7,
    p. 542, the final formula for derivatives of the input.
    The induction retains the residual class and the support of the
    input derivatives, with the actual iterated graphs on both sides. *)
Theorem essential_kernel_iterated_input (K:X->V) :
  norm_class_zero N NV punctured K ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  forall (s:seq X) k (f:X->U) (g:X->W),
  (forall x, r<N x -> f x=0) -> norm_class hN hNU setT f (size s+k)%N ->
  is_bilinear_kernel_convolution hNW B f K g ->
  exists (theta:X->U) (q:X->W),
    norm_class hN hNU setT theta k /\ (forall x,r<N x -> theta x=0) /\
    is_bilinear_kernel_convolution hNW B theta K q /\
    (forall x,has_norm_iterated_directional NU setT f s x (theta x)) /\
    forall x,has_norm_iterated_directional NW setT g s x (q x).
Proof.
move=>hK hLocal.
elim=>[|v s IH] k f g hOff hClass hConv.
- exists f,g; split; first exact hClass.
  split=>//; split=>//; split; by move=>x; split.
- have hSize : (size s+k.+1)%N=(size (v::s)+k)%N by rewrite /= addnS addSn.
  have hF : norm_class hN hNU setT f (size s+k.+1)%N by rewrite hSize.
  have [theta [q [hTheta [hOffTheta [hQ [hIterTheta hIterQ]]]]]] := IH k.+1 f g hOff hF hConv.
  have hOne : (1<=k.+1)%N by rewrite ltnS leq0n.
  have hTheta1 : norm_class hN hNU setT theta 1%N := norm_class_lower hOne hTheta.
  have [D [A [hD [hDOff [hA hConvA]]]]] := @kernel_convolution_class_one_input R m U V W NU NV NW
    hNU hNV hNW B theta K q r hDim hB hOffTheta hTheta1 hSepU hSepV hSepW hComplete hK hLocal hQ.
  have hThD x (_:True) : has_norm_differential N NU setT theta x (D x) :=
    norm_class_one_differential hD Logic.I.
  have hAD x (_:True) : has_norm_differential N NW setT q x (A x) :=
    norm_class_one_differential hA Logic.I.
  exists (fun x=>D x v),(fun x=>A x v); split.
  + exact: (@actual_directional_derivative_class R m U NU hNU theta D setT k v hTheta hThD).
  + split; first by move=>x hx; rewrite (hDOff _ hx) hom_zeroE.
    split; first exact: hConvA v.
    split.
    * move=>x; exact: (@kernel_iterated_direction_step R X U N NU hN hNU setT f theta D s v
        (fun y _=>hIterTheta y) hThD x Logic.I).
    * move=>x; exact: (@kernel_iterated_direction_step R X W N NW hN hNW setT g q A s v
        (fun y _=>hIterQ y) hAD x Logic.I).
Qed.

(** Source for [essential_kernel_iterated_kernel]: Federer 5.2.7,
    p. 542, the kernel derivatives. Each differentiation lowers
    the degree by one. The strict threshold keeps each kernel-side
    step in the actual locally summable regime. *)
Theorem essential_kernel_iterated_kernel (f:X->U) (M:R) :
  0<=r -> 0<=M -> (forall x, NU (f x)<=M) -> (forall x, r<N x -> f x=0) ->
  is_measure_measurable_function mu (partial_function_total (fun x=>(f x:real_norm_metric_space hNU))) ->
  forall (s:seq X) degree (K:X->V) (g:X->W),
  (size s)%:R<m%:R+degree -> norm_class_all_orders hN hNV punctured K ->
  @is_essentially_homogeneous_kernel R X V N degree K -> is_bilinear_kernel_convolution hNW B f K g ->
  exists (theta:X->V) (q:X->W),
    norm_class_all_orders hN hNV punctured theta /\
    @is_essentially_homogeneous_kernel R X V N (degree-(size s)%:R) theta /\
    is_bilinear_kernel_convolution hNW B f theta q /\
    (forall x,punctured x ->has_norm_iterated_directional NV punctured K s x (theta x)) /\
    forall x,has_norm_iterated_directional NW setT g s x (q x).
Proof.
move=>hr hM hBound hOff hMeas.
elim=>[|v s IH] degree K g hDegree hK hHom hConv.
- exists K,g; split; first exact hK.
  split; first by rewrite /= subr0.
  split=>//; split; by move=>x; split.
- have hDegree1 : 1<m%:R+(degree-(size s)%:R).
    rewrite /= -[(size s).+1]addn1 natrD in hDegree; lra.
  have hDegree0 : (size s)%:R<m%:R+degree by lra.
  have [theta [q [hTh [hThHom [hQ [hIterTh hIterQ]]]]]] := IH degree K g hDegree0 hK hHom hConv.
  have [D [A [hD [hA hConvA]]]] := @essential_kernel_convolution_first_differentiation R m U V W
    NU NV NW hNU hNV hNW B f theta q (degree-(size s)%:R) r M hDim hDegree1 hr hM hB
    hBound hOff hSepU hSepV hSepW hComplete hMeas hTh hThHom hQ.
  have [hTh1 hHom1] := @essential_kernel_first_directional_derivative R m V NV hNV theta D
    (degree-(size s)%:R) v hTh hThHom hD.
  have hAD x (_:True) : has_norm_differential N NW setT q x (A x) :=
    norm_class_one_differential hA Logic.I.
  exists (fun x=>D x v),(fun x=>A x v); split; first exact hTh1.
  split.
  + have hSame : degree-(size (v::s))%:R=degree-(size s)%:R-1
      by rewrite /= -[(size s).+1]addn1 natrD opprD addrA.
    by rewrite hSame.
  + split; first exact: hConvA v.
    split.
    * exact: (@kernel_iterated_direction_step R X V N NV hN hNV punctured K theta D s v hIterTh hD).
    * move=>x; exact: (@kernel_iterated_direction_step R X W N NW hN hNW setT g q A s v
        (fun y _=>hIterQ y) hAD x Logic.I).
Qed.
End KernelIteration.
