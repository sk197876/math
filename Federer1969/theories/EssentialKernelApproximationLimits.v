(** Federer (1969), 5.2.7, p. 542, comparison with 4.1.2:
    convergence of the smooth convolution approximations and their directions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormClassOneUP MetricClosedBalls EuclideanNormClosedBalls
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic LocallyIntegrableVectorFieldUP
  EuclideanLebesgueDimensions EssentialHomogeneityUP EssentialKernelConvolutionUP
  EssentialKernelConvolutionComparison EssentialKernelSmallBallIntegral
  EssentialKernelFirstOrderSmallBall.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [kernel_cutoff_error_budget]: Federer 5.2.7, p. 542.
    The integral of the kernel derivative on the small ball and the
    product-rule contribution from the cutoff fit one error bound. *)
Local Lemma kernel_cutoff_error_budget (R:realType) (a1 a2 q b A p:R) :
  0<b -> a1<p/2 -> q*a2<=b*A -> b*(2*(A+1))=p -> a1+q*a2<p.
Proof. move=>hb hSmall hMass hP; nra. Qed.

Section EssentialKernelLimits.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation ball := (fun r=>@metric_closed_ball R T 0 r).
Local Notation punctured := (fun x:X=>is_true (x!=0)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variables (f:X->U) (K:X->V).
Variables (C M:R).
Hypotheses (hB:bilinear B) (hC:0<=C) (hM:0<=M).
Hypothesis hPair:forall u v,NW (B u v)<=C*(NU u*NV v).
Hypothesis hBound:forall u,NU (f u)<=M.
Variable S : set X.
Variable rho : nat->R.
Hypothesis hRhoPos:forall n,0<rho n.
Hypothesis hRhoSmall:forall d:R,0<d ->exists n,forall j,(n<=j)%N ->rho j<=d.

(** Source for [essential_kernel_approximation_value_limit]: Federer
    5.2.7, p. 542, the norm estimate transfers smallness of the
    integrated kernel error to uniform smallness of the convolution
    error on the evaluation set. *)
Theorem essential_kernel_approximation_value_limit (G:X->W) (F:nat->X->V) (GJ:nat->X->W) :
  (0<m)%N -> @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  is_bilinear_kernel_convolution hNW B f K G ->
  (forall n,is_bilinear_kernel_convolution hNW B f (F n) (GJ n)) ->
  (forall n x w, S x -> f (x-w)!=0 -> ~ball (rho n) w -> F n w=K w) ->
  (forall n x w, S x -> f (x-w)!=0 -> ball (rho n) w -> NV (F n w-K w)<=NV (K w)) ->
  forall e:R,0<e ->exists n,forall j,(n<=j)%N ->forall x,S x -> NW (GJ j x-G x)<e.
Proof.
move=>hDim hLocal hG hGJ hOff hNear e he.
have hCM := mulr_ge0 hC hM.
have hCM1 : 0<C*M+1 by apply: lt_le_trans ltr01 _; rewrite lerDr.
pose p := e/(C*M+1).
have hp : 0<p by rewrite /p divr_gt0.
have [d [hd hSmall]] := @essential_kernel_small_ball_norm_integral R m V NV hNV K p hDim hp hLocal.
have [n hn] := @hRhoSmall d hd.
exists n=>j hj x hx.
have [a [ha hA]] := hSmall (rho j) (hRhoPos j) (hn j hj).
pose H w := if pselect (ball (rho j) w) then NV (K w) else 0.
have hH w : 0<=H w.
  rewrite /H; case: (pselect (ball (rho j) w))=>hw.
  - exact: real_seminorm_nonnegative hNV.1 _.
  - exact: lexx.
have hError w (hw: f (x-w)!=0) : NV (F j w-K w)<=H w.
  rewrite /H; case: (pselect (ball (rho j) w))=>hW; first exact: hNear j x w hx hw hW.
  by rewrite (hOff j x w hx hw hW) subrr (real_seminorm_zero hNV.1).
have hEst := @kernel_convolution_comparison R m U V W NU NV NW hNU hNV hNW
  B f (F j) K (GJ j) G x M C a H hB hC hPair hM hBound (hGJ j) hG hH hError ha.
have hP : p*(C*M+1)=e by rewrite /p divfK ?gt_eqF.
rewrite mulrA in hEst.
apply: le_lt_trans (le_trans hEst (ler_wpM2l hCM (ltW hA))) _.
by rewrite -hP mulrDr mulr1 [(C*M) * p]mulrC ltrDl.
Qed.

(** Source for [essential_kernel_approximation_direction_limit]:
    Federer 5.2.7, p. 542, the threshold for one derivative of the
    kernel. It makes the cutoff derivative error vanish in the
    original Lebesgue integral, uniformly over the evaluation set. *)
Theorem essential_kernel_approximation_direction_limit degree (Ccut:R)
    (v:X) (D:X->Hom X V) (G:X->W) (F:nat->X->Hom X V) (GJ:nat->X->W) :
  (0<m)%N -> 1<m%:R+degree -> 0<=Ccut ->
  norm_class_zero N NV punctured K ->
  @is_essentially_homogeneous_kernel R X V N degree K ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu (fun w=>D w v) ->
  is_bilinear_kernel_convolution hNW B f (fun w=>D w v) G ->
  (forall n,is_bilinear_kernel_convolution hNW B f (fun w=>F n w v) (GJ n)) ->
  (forall n x w, S x -> f (x-w)!=0 -> ~ball (rho n) w -> F n w=D w) ->
  (forall n x w, S x -> f (x-w)!=0 -> ball (rho n) w ->
    NV ((F n w-D w) v)<=NV (D w v)+((Ccut/rho n)*N v)*NV (K w)) ->
  forall e:R,0<e ->exists n,forall j,(n<=j)%N ->forall x,S x -> NW (GJ j x-G x)<e.
Proof.
move=>hDim hDegree hCcut hSmooth hK hLocal hG hGJ hOutside hNear e he.
have hCM := mulr_ge0 hC hM.
have hCM1 : 0<C*M+1 by apply: lt_le_trans ltr01 _; rewrite lerDr.
pose p := e/(C*M+1).
have hp : 0<p by rewrite /p divr_gt0.
have hp2 : 0<p/2 by rewrite divr_gt0 // ltr0n.
have hv := real_seminorm_nonnegative hN.1 v.
have hS := mulr_ge0 hCcut hv.
have hV1 : 0<Ccut*N v+1 by apply: lt_le_trans ltr01 _; rewrite lerDr.
have hTwo : 0<(2:R) by rewrite ltr0n.
have hDen : 0<2*(Ccut*N v+1) := mulr_gt0 hTwo hV1.
pose b := p/(2*(Ccut*N v+1)).
have hb : 0<b by rewrite /b divr_gt0.
have [d1 [hd1 hSmall]] := @essential_kernel_small_ball_norm_integral R m V NV hNV
  (fun w=>D w v) (p/2) hDim hp2 hLocal.
have [d2 [hd2 hRate]] := @essential_kernel_norm_integral_little_o_radius R m V NV hNV K
  degree b hDim hDegree hb hSmooth hK.
have hd : 0<Num.min d1 d2 by rewrite lt_min hd1 hd2.
have [n hn] := @hRhoSmall (Num.min d1 d2) hd.
exists n=>j hj x hx.
have hR1 : rho j<=d1 by apply: le_trans (hn j hj) _; rewrite ge_min lexx.
have hR2 : rho j<=d2 by apply: le_trans (hn j hj) _; rewrite ge_min lexx orbT.
have hR := hRhoPos j.
have [a1 [ha1 hA1]] := hSmall (rho j) hR hR1.
have [a2 [ha2 hA2]] := hRate (rho j) hR hR2.
pose q := (Ccut/rho j)*N v.
have hq : 0<=q := mulr_ge0 (divr_ge0 hCcut (ltW hR)) hv.
pose H1 w := if pselect (ball (rho j) w) then NV (D w v) else 0.
pose H2 w := if pselect (ball (rho j) w) then NV (K w) else 0.
pose H w := H1 w+q*H2 w.
have hI2 := @real_total_integral_scale R X mu hm H2 a2 q ha2.
have hI := real_total_integral_add hm ha1 hI2.
have hH w : 0<=H w.
  rewrite /H /H1 /H2; case: (pselect (ball (rho j) w))=>hW; last by rewrite mulr0 addr0.
  exact: addr_ge0 (real_seminorm_nonnegative hNV.1 _) (mulr_ge0 hq (real_seminorm_nonnegative hNV.1 _)).
have hPoint w (hw:f (x-w)!=0) : NV (F j w v-D w v)<=H w.
  rewrite /H /H1 /H2; case: (pselect (ball (rho j) w))=>hW.
  - change (is_true (NV ((F j w-D w) v)<=NV (D w v)+q*NV (K w))).
    exact: hNear j x w hx hw hW.
  - by rewrite (hOutside j x w hx hw hW) subrr (real_seminorm_zero hNV.1) mulr0 addr0.
have hEst := @kernel_convolution_comparison R m U V W NU NV NW hNU hNV hNW
  B f (fun w=>F j w v) (fun w=>D w v) (GJ j) G x M C (a1+q*a2) H
  hB hC hPair hM hBound (hGJ j) hG hH hPoint hI.
have hqA := ler_wpM2l hq hA2.
have hQcalc : q*(b*rho j)=b*(Ccut*N v).
  by rewrite /q; field; exact: lt0r_neq0 hR.
rewrite hQcalc in hqA.
have hBeq : b*(2*(Ccut*N v+1))=p by rewrite /b divfK ?gt_eqF.
have hP : p*(C*M+1)=e by rewrite /p divfK ?gt_eqF.
have hSum := @kernel_cutoff_error_budget R a1 a2 q b (Ccut*N v) p hb hA1 hqA hBeq.
rewrite [C*(M*(a1+q*a2))]mulrA in hEst.
apply: le_lt_trans (le_trans hEst (ler_wpM2l hCM (ltW hSum))) _.
by rewrite -hP mulrDr mulr1 [(C*M) * p]mulrC ltrDl.
Qed.
End EssentialKernelLimits.
