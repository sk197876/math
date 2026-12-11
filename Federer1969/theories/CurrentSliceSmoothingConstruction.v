(** Federer (1969), 4.2.1, printed p. 395: the smoothing step in the
    proof of the estimate (A),
      M<T,u,r+> <= Lip(u) liminf_{h->0+} ||T||{x: r<u(x)<r+h}/h.
    For h>0 the function gamma_h o u is approximated uniformly by smooth
    functions chi_i whose differentials vanish off the open strip
    {x: r<u(x)<r+h} and whose Lipschitz constants tend to Lip(u)/h.
    The trapezoid gamma_h is first stretched inwards, then smoothed by
    convolution at radii tending to zero.  The last section expresses the
    functions chi_i as smooth forms of degree zero on the open set U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLinear NormDifferentialLocalAgreement
  NormDifferentialLocal NormDifferentialDirectional NormDifferentialFiniteCalculus
  NormDifferentialLipschitzBound NormRegularity NormRegularityOperations
  NormRegularityLinearMaps NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanOneNormDifferential EuclideanScalarCoordinateMaps
  SmoothingKernelSealed SmoothingDilationSealed SmoothingKernelUP
  SmoothingDilationUP SmoothingDilationSmooth SmoothingDilationIntegral
  SmoothingDilationNonzeroRadius SmoothingConvolutionUP
  AmbientLipschitzSmoothingFamily SmoothingConvolutionLocalAgreement
  SmoothingLipschitzBound SmoothingLipschitzError
  WeightedConstantVectorIntegral EuclideanOwnNormSeparable
  EuclideanOwnNormCompleteness NormClassZeroTotalMeasurable
  NormedInvariantVectorIntegral MeasureVectorIntegralUP MeasureIntegralUP
  PartialFunctionBasic SummableRealFunctionUP EuclideanLebesgueDimensions
  EuclideanReflectionTranslation
  EuclideanDistributionMeasureContext GeometricUniformTail
  LipschitzUP LipschitzBasic LipschitzConstant
  AlternatingForms AlternatingZero CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentFormInducedNorm CurrentZeroCovectorMaps
  SmoothFunctionSpaceUP SmoothCurrentExteriorDerivative ExteriorDifferentialUP
  ExteriorDerivativeUP ExteriorDifferentialNormBound AlternatingFormUnitBounds
  CurrentSliceMass CurrentSliceRadiusMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanConstantConvolution.
Variable R:realType.
Variables n nu:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation phi:=(@SmoothingKernel.value R n).
Local Notation hPhi:=(@SmoothingKernel.laws R n).
Local Notation family:=(@SmoothingDilation.value R n phi).
Local Notation hFamily:=(@SmoothingDilation.laws R n phi).
Variable e:R.
Hypothesis he:0<e.

(** Source for [slice_smoothing_unit_weighted_constant]: auxiliary lemma for
    the approximation of gamma_h o u in Federer 4.2.1, p. 395.  The
    smoothing kernel of 4.1.2 has integral one, so its product with a
    constant vector c has integral c. *)
Lemma slice_smoothing_unit_weighted_constant (c:Y):
  is_measure_vector_integral (@euclidean_lebesgue_measure R n)
    (partial_function_total (fun z=>(family e z*:c:real_norm_metric_space hNY))) c.
Proof.
have hSmooth:=@smoothing_dilation_smooth R n phi hPhi family hFamily e he.
have hMeas:=@norm_class_zero_scalar_real_measurable R X NX hNX
  (@euclidean_lebesgue_measure R n) (euclidean_lebesgue_is_measure R n)
  (@euclidean_distribution_measure_open R n) (family e)
  (norm_class_continuous (hSmooth 0%N)).
have hIntegral:=@nonnegative_weighted_constant_vector_integral R X Y NY hNY
  (@euclidean_lebesgue_measure R n) (euclidean_lebesgue_is_measure R n)
  (family e) 1 c (@euclidean_own_norm_separable R nu) hMeas
  (@smoothing_dilation_nonnegative R n phi hPhi family hFamily e he)
  (@smoothing_dilation_integral_one R n phi family hPhi hFamily e he).
by rewrite scale1r in hIntegral.
Qed.

(** Source for [slice_smoothing_constant_convolution]: auxiliary lemma for
    the approximation in Federer 4.2.1, p. 395.  The convolution of 4.1.2
    maps a constant function to itself. *)
Lemma slice_smoothing_constant_convolution (c:Y):
  is_smoothing_convolution hNY (family e) (fun _=>c) (fun _=>c).
Proof.
move=>x.
exact:(@normed_invariant_total_vector_integral R X Y NY hNY
  (@euclidean_lebesgue_measure R n) (euclidean_lebesgue_is_measure R n)
  (fun z=>x-z) (fun z=>family e z*:c) c
  (can_inj (@euclidean_reflection_translation_involutive R n x))
  (@euclidean_reflection_translation_measure R n x)
  (slice_smoothing_unit_weighted_constant c)).
Qed.

(** Source for [slice_smoothing_closed_ball_plateau]: auxiliary lemma for
    the condition spt d chi_i in {x: r<u(x)<r+h} of Federer 4.2.1, p. 395.
    If f equals c on the closed ball of radius e about x, then its
    convolution with the kernel of radius e (4.1.2) equals c at x. *)
Lemma slice_smoothing_closed_ball_plateau (f g:X->Y) (c:Y) x:
  is_smoothing_convolution hNY (family e) f g->
  (forall z,NX (x-z)<=e->f z=c)->g x=c.
Proof.
move=>hConvolution hPlateau.
exact:(@smoothing_convolution_closed_ball_agreement R n Y NY hNY phi family
  f (fun _=>c) g (fun _=>c) e hPhi hFamily he hConvolution
  (slice_smoothing_constant_convolution c) x hPlateau).
Qed.

(** Source for [slice_smoothing_two_ball_plateau]: auxiliary lemma for the
    condition spt d chi_i in {x: r<u(x)<r+h} of Federer 4.2.1, p. 395.
    If f equals c on the closed ball of radius 2e about x, then the
    convolution equals c on the open ball of radius e about x. *)
Lemma slice_smoothing_two_ball_plateau (f g:X->Y) (c:Y) x:
  is_smoothing_convolution hNY (family e) f g->
  (forall z,NX (x-z)<=2*e->f z=c)->
  forall y,NX (y-x)<e->g y=c.
Proof.
move=>hConvolution hPlateau y hy.
apply:(@slice_smoothing_closed_ball_plateau f g c y hConvolution)=>z hz.
apply:hPlateau.
have hTriangle:=real_seminorm_triangle hNX.1 (x-y) (y-z).
have hSplit:(x-y)+(y-z)=x-z by rewrite addrA subrK.
rewrite hSplit in hTriangle.
have hNear:NX (x-y)<e.
  have hDiff:x-y=-(y-x) by rewrite opprB.
  by rewrite hDiff (real_seminorm_negate hNX.1).
apply:le_trans hTriangle _.
by apply:ltW;have:=lerD (ltW hNear) hz;lra.
Qed.

End EuclideanConstantConvolution.

(** Source for [slice_smoothing_zero_differential]: auxiliary lemma for the
    condition spt d chi_i in {x: r<u(x)<r+h} of Federer 4.2.1, p. 395.
    A function which is constant near x has differential zero at x, by
    3.1.1. *)
Lemma slice_smoothing_zero_differential (R:realType) n
    (f:R_n R n->R^o) x c e:0<e->
  (forall y,inner_norm (@euclidean_inner_productP R n) (y-x)<e->f y=c)->
  has_norm_differential (inner_norm (@euclidean_inner_productP R n))
    (fun t:R^o=>`|t|) setT f x 0.
Proof.
move=>he hConstant.
have hInterior:norm_domain_interior (inner_norm (@euclidean_inner_productP R n))
    setT x:=norm_full_domain_interior _ _.
have hConst:=@norm_differential_constant R (R_n R n) R^o
  (inner_norm (@euclidean_inner_productP R n)) (fun t:R^o=>`|t|)
  (inner_norm_real_norm (@euclidean_inner_productP R n))
  (@scalar_absolute_value_norm R) setT x c hInterior.
apply:(@norm_differential_local_agreement R (R_n R n) R^o
  (inner_norm (@euclidean_inner_productP R n)) (fun t:R^o=>`|t|)
  (inner_norm_real_norm (@euclidean_inner_productP R n)) setT setT
  (fun _=>c) f x 0 e he (fun _ _=>iff_refl _) _ hConst)=>h hh _.
have hNear:inner_norm (@euclidean_inner_productP R n) ((x+h)-x)<e.
  by rewrite addrAC subrr add0r.
exact:esym (hConstant (x+h) hNear).
Qed.

Section ScalarLocallyConstantSmoothing.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R 1).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation hR:=(@scalar_absolute_value_norm R).
Local Notation phi:=(@SmoothingKernel.value R n).
Local Notation hPhi:=(@SmoothingKernel.laws R n).
Local Notation family:=(@SmoothingDilation.value R n phi).
Local Notation hFamily:=(@SmoothingDilation.laws R n phi).
Variable F:nat->X->R^o.
Variable K:nat->R.
Variable C:R.
Variable rho:nat->R.
Hypothesis hK:forall i,0<=K i.
Hypothesis hC:0<=C.
Hypothesis hKC:forall i,K i<=C.
Hypothesis hF:forall i x y,`|F i x-F i y|<=K i*NX (x-y).
Hypothesis hRho:forall i,0<rho i.
Variable B:set X.
Hypothesis hPlateau:forall i x,~B x->exists c:R,
  forall z,NX (x-z)<=2*rho i->F i z=c.

(** Source for [slice_smoothing_embed_difference]: auxiliary lemma for the
    approximation in Federer 4.2.1, p. 395.  The identification of R with
    R^1 preserves differences. *)
Lemma slice_smoothing_embed_difference (a b:R):
  @euclidean_one_embed R a-@euclidean_one_embed R b=
  @euclidean_one_embed R (a-b).
Proof. by apply/ffunP=>i;rewrite /euclidean_one_embed !ffunE. Qed.

(** Source for [slice_smoothing_embed_norm]: auxiliary lemma for the
    approximation in Federer 4.2.1, p. 395.  The identification of R with
    R^1 carries the absolute value to the Euclidean norm. *)
Lemma slice_smoothing_embed_norm (a:R):
  NY (@euclidean_one_embed R a)=`|a|.
Proof. by rewrite euclidean_one_norm_coordinate /euclidean_one_embed ffunE. Qed.

(** Source for [ambient_scalar_smoothing_with_plateaux_exists]: the
    smoothing used for the functions chi_i of Federer 4.2.1, p. 395, by
    the convolutions of 4.1.2.  Let F_i have Lipschitz constant K_i<=C and
    be constant on the closed ball of radius 2 rho_i about each point
    outside B.  Then there are smooth chi_i with Lipschitz constant K_i,
    with |chi_i-F_i|<=K_i rho_i, and with D chi_i(x)=0 for x outside B. *)
Theorem ambient_scalar_smoothing_with_plateaux_exists:
  exists chi:nat->X->R^o,
    (forall i,norm_class_all_orders hNX hR setT (chi i)) /\
    (forall i x y,`|chi i x-chi i y|<=K i*NX (x-y)) /\
    (forall i x y,`|chi i x-chi i y|<=C*NX (x-y)) /\
    (forall i x,`|chi i x-F i x|<=K i*rho i) /\
    forall i x,~B x->has_norm_differential NX (fun t:R^o=>`|t|) setT
      (chi i) x 0.
Proof.
pose G (i:nat) (x:X):Y:=@euclidean_one_embed R (F i x).
have hBoundLift i x y:NY (G i x-G i y)<=K i*NX (x-y).
  by rewrite /G slice_smoothing_embed_difference slice_smoothing_embed_norm.
have hCommon i x y:NY (G i x-G i y)<=C*NX (x-y).
  apply:le_trans (hBoundLift i x y) _.
  apply:ler_wpM2r.
  - exact:real_seminorm_nonnegative hNX.1 (x-y).
  - exact:hKC i.
have[a [hConvolution [hAClass [hALip _]]]]:=
  @ambient_lipschitz_smoothing_family_exists R n 1 G C hC hCommon rho hRho.
have hASharp i x y:NY (a i x-a i y)<=K i*NX (x-y).
  exact:(@smoothing_lipschitz_bound R n Y NY hNY phi hPhi family hFamily
    (rho i) (G i) (a i) (K i) (hRho i) (hConvolution i) (hBoundLift i) x y).
have hAError i x:NY (a i x-G i x)<=K i*rho i.
  exact:(@smoothing_lipschitz_error_bound R n Y NY hNY
    (@euclidean_own_norm_complete R 1) phi hPhi family hFamily (rho i)
    (G i) (a i) (K i) (hRho i) (hK i) (hConvolution i) (hBoundLift i) x).
pose chi (i:nat) (x:X):R^o:=@euclidean_one_project R (a i x).
have hSmooth i:norm_class_all_orders hNX hR setT (chi i).
  move=>k.
  have hClass:=@norm_class_postcompose_linear R X Y R^o NX NY
    (fun t:R^o=>`|t|) hNX hNY hR setT (a i)
    (@euclidean_scalar_coordinate_map R 1 ord0) k
    (@euclidean_scalar_coordinate_bounded R 1 ord0)
    (hAClass i k).
    exact:hClass.
exists chi;split;first exact:hSmooth.
split.
- move=>i x y;have hValue:=hASharp i x y.
  rewrite -(euclidean_one_projectK (a i x)) -(euclidean_one_projectK (a i y))
    slice_smoothing_embed_difference slice_smoothing_embed_norm in hValue.
  exact:hValue.
- split.
  + move=>i x y;have hValue:=hALip i x y.
    rewrite -(euclidean_one_projectK (a i x)) -(euclidean_one_projectK (a i y))
      slice_smoothing_embed_difference slice_smoothing_embed_norm in hValue.
    exact:hValue.
  + split.
    * move=>i x;have hValue:=hAError i x.
      rewrite -(euclidean_one_projectK (a i x)) /G
        slice_smoothing_embed_difference slice_smoothing_embed_norm in hValue.
      exact:hValue.
    * move=>i x hx.
      have[c hc]:=@hPlateau i x hx.
      apply:(@slice_smoothing_zero_differential R n (chi i) x c (rho i)
        (hRho i))=>y hy.
      have hLocal:forall z,NX (x-z)<=2*rho i->G i z=@euclidean_one_embed R c.
        by move=>z hz;rewrite /G (hc z hz).
      have hValue:=@slice_smoothing_two_ball_plateau R n 1 (rho i) (hRho i)
        (G i) (a i) (@euclidean_one_embed R c) x (hConvolution i) hLocal y hy.
      by rewrite /chi hValue euclidean_one_embedK.
Qed.

End ScalarLocallyConstantSmoothing.

Section SliceSmoothingTrapezoidBounds.
Variable R:realType.

(** Source for [slice_smoothing_inset_below]: auxiliary lemma for the
    approximation of gamma_h in Federer 4.2.1, p. 395.  The inward
    stretched trapezoid vanishes for t<=r+e. *)
Lemma slice_smoothing_inset_below (h e r t:R):0<h-2*e->t<=r+e->
  current_slice_inset_trapezoid h e r t=0.
Proof.
move=>hhe ht;rewrite /current_slice_inset_trapezoid.
exact:current_slice_trapezoid_below.
Qed.

(** Source for [slice_smoothing_inset_above]: auxiliary lemma for the
    approximation of gamma_h in Federer 4.2.1, p. 395.  The inward
    stretched trapezoid equals one for t>=r+h-e. *)
Lemma slice_smoothing_inset_above (h e r t:R):0<h-2*e->r+h-e<=t->
  current_slice_inset_trapezoid h e r t = 1.
Proof.
move=>hhe ht;rewrite /current_slice_inset_trapezoid.
apply:current_slice_trapezoid_above=>//;lra.
Qed.

(** Source for [slice_smoothing_inset_middle]: auxiliary lemma for the
    approximation of gamma_h in Federer 4.2.1, p. 395.  The inward
    stretched trapezoid is affine on [r+e,r+h-e]. *)
Lemma slice_smoothing_inset_middle (h e r t:R):0<h-2*e->r+e<=t<=r+h-e->
  current_slice_inset_trapezoid h e r t=(t-r-e)/(h-2*e).
Proof.
move=>hhe ht;rewrite /current_slice_inset_trapezoid.
have hRange:r+e<=t<=r+e+(h-2*e) by apply/andP;split;lra.
rewrite (current_slice_trapezoid_middle hhe hRange).
by congr (_/_);ring.
Qed.

(** Source for [slice_smoothing_inset_lipschitz]: auxiliary lemma for
    Lip(chi_i) -> Lip(gamma_h o u) in Federer 4.2.1, p. 395.  The inward
    stretched trapezoid has Lipschitz constant 1/(h-2e). *)
Lemma slice_smoothing_inset_lipschitz (h e r t s:R):0<h-2*e->
  `|current_slice_inset_trapezoid h e r t-
    current_slice_inset_trapezoid h e r s|<=`|t-s|/(h-2*e).
Proof.
move=>hhe;rewrite /current_slice_inset_trapezoid.
exact:current_slice_radius_trapezoid_lipschitz.
Qed.

(** Source for [slice_smoothing_inset_composition_bound]: auxiliary lemma
    for Lip(chi_i) -> Lip(gamma_h o u) <= Lip(u)/h in Federer 4.2.1,
    p. 395.  If u has Lipschitz constant L, the stretched trapezoid
    composed with u has Lipschitz constant L/(h-2e). *)
Lemma slice_smoothing_inset_composition_bound n (h e r:R)
    (u:R_n R n->R^o) L:0<h-2*e->0<=L->
  (forall x y,`|u x-u y|<=L*inner_norm (@euclidean_inner_productP R n) (x-y))->
  forall x y,`|current_slice_inset_trapezoid h e r (u x)-
    current_slice_inset_trapezoid h e r (u y)|<=
    (L/(h-2*e))*inner_norm (@euclidean_inner_productP R n) (x-y).
Proof.
move=>hhe hL hu x y.
have hTrapezoid:`|current_slice_inset_trapezoid h e r (u x)-
  current_slice_inset_trapezoid h e r (u y)|<=`|u x-u y|/(h-2*e).
  exact:slice_smoothing_inset_lipschitz.
apply:le_trans hTrapezoid _.
have hInv:0<=(h-2*e)^-1 by rewrite invr_ge0;exact:ltW hhe.
have hProduct:=ler_wpM2l hInv (hu x y).
have hScale:(h-2*e)^-1*(`|u x-u y|)=`|u x-u y|/(h-2*e) by ring.
rewrite hScale in hProduct.
have hFinal:(h-2*e)^-1*(L*inner_norm (@euclidean_inner_productP R n) (x-y))=
  (L/(h-2*e))*inner_norm (@euclidean_inner_productP R n) (x-y) by ring.
by rewrite hFinal in hProduct.
Qed.

(** Source for [slice_smoothing_affine_gap]: auxiliary arithmetic for the
    uniform approximation of gamma_h in Federer 4.2.1, p. 395.  If
    a(h-2e)=s-e and 0<=a<=1, then |a-s/h|<=e/h. *)
Lemma slice_smoothing_affine_gap (h e s a:R):0<h->0<=e->
  a*(h-2*e)=s-e->0<=a<=1->`|a-s/h|<=e/h.
Proof.
move=>hh he hA /andP[hA0 hA1].
have hS:s=a*(h-2*e)+e by rewrite hA;ring.
have hDiff:a-s/h=e*(2*a-1)/h by rewrite hS;field;lra.
have hAbs:`|2*a-1|<=1 by rewrite ler_norml;apply/andP;split;lra.
have hInv:0<=h^-1 by rewrite invr_ge0;exact:ltW hh.
have hNum:`|e*(2*a-1)|<=e.
  have hScaled:=ler_wpM2l he hAbs.
  by rewrite mulr1 in hScaled;rewrite normrM (ger0_norm he).
rewrite hDiff normrM (ger0_norm hInv).
exact:(ler_wpM2r hInv hNum).
Qed.

(** Source for [slice_smoothing_inset_error]: auxiliary lemma for the
    uniform approximation of gamma_h o u in Federer 4.2.1, p. 395.  The
    inward stretched trapezoid differs from gamma_h by at most e/h. *)
Lemma slice_smoothing_inset_error (h e r t:R):0<h->0<e->2*e<h->
  `|current_slice_inset_trapezoid h e r t-
    current_slice_trapezoid h r t|<=e/h.
Proof.
move=>hh he h2e;have hhe:0<h-2*e by lra.
have hE:0<=e/h by apply:divr_ge0;[exact:ltW he|exact:ltW hh].
have hInv:0<=h^-1 by rewrite invr_ge0;exact:ltW hh.
case:(leP t r)=>[hLow|hLow].
- have hInset:current_slice_inset_trapezoid h e r t=0.
    apply:slice_smoothing_inset_below;lra.
  have hGamma:current_slice_trapezoid h r t=0.
    exact:current_slice_trapezoid_below.
  by rewrite hInset hGamma subrr normr0.
- case:(leP t (r+e))=>[hLeft|hLeft].
  + have hInset:current_slice_inset_trapezoid h e r t=0.
      apply:slice_smoothing_inset_below;lra.
    have hGamma:current_slice_trapezoid h r t=(t-r)/h.
      apply:current_slice_trapezoid_middle=>//;apply/andP;split;lra.
    rewrite hInset hGamma sub0r normrN ger0_norm;last by apply:divr_ge0;lra.
    have hNum:t-r<=e by lra.
    exact:(ler_wpM2r hInv hNum).
  + case:(leP t (r+h-e))=>[hMiddle|hMiddle].
    * have hInset:current_slice_inset_trapezoid h e r t=(t-r-e)/(h-2*e).
        apply:slice_smoothing_inset_middle=>//;apply/andP;split;lra.
      have hGamma:current_slice_trapezoid h r t=(t-r)/h.
        apply:current_slice_trapezoid_middle=>//;apply/andP;split;lra.
      rewrite hInset hGamma.
      apply:(slice_smoothing_affine_gap hh (ltW he)).
      -- by rewrite divfK // gt_eqF.
      -- apply/andP;split;first by apply:divr_ge0;lra.
         by rewrite ler_pdivrMr // mul1r;lra.
    * have hInset:current_slice_inset_trapezoid h e r t = 1.
        apply:slice_smoothing_inset_above;lra.
      case:(leP (r+h) t)=>[hRight|hRight].
      -- have hGamma:current_slice_trapezoid h r t = 1.
           exact:current_slice_trapezoid_above.
         by rewrite hInset hGamma subrr normr0.
      -- have hGamma:current_slice_trapezoid h r t=(t-r)/h.
           apply:current_slice_trapezoid_middle=>//;apply/andP;split;lra.
         have hCalc:current_slice_inset_trapezoid h e r t-
             current_slice_trapezoid h r t=(h-(t-r))/h.
           by rewrite hInset hGamma;field;lra.
         rewrite hCalc ger0_norm;last by apply:divr_ge0;lra.
         have hNum:h-(t-r)<=e by lra.
         exact:(ler_wpM2r hInv hNum).
Qed.

(** Source for [slice_smoothing_product_small]: auxiliary arithmetic for
    Lip(chi_i) -> Lip(gamma_h o u) in Federer 4.2.1, p. 395.  If
    0<=c<=C and 0<=x<epsilon/(C+1), then cx<epsilon. *)
Lemma slice_smoothing_product_small (c C x epsilon:R):
  0<=c->c<=C->0<=x->x<epsilon/(C+1)->0<epsilon->c*x<epsilon.
Proof.
move=>hc hcC hx hxSmall hEpsilon.
have hC:0<=C:=le_trans hc hcC.
have hC1:0<C+1 by lra.
have hFirst:c*x<=C*x:=ler_wpM2r hx hcC.
have hSecond:C*x<=C*(epsilon/(C+1)):=ler_wpM2l hC (ltW hxSmall).
have hRatio:C/(C+1)<1 by rewrite ltr_pdivrMr // mul1r;lra.
have hThird:epsilon*(C/(C+1))<epsilon*1 by rewrite ltr_pM2l.
have hIdentity:C*(epsilon/(C+1))=epsilon*(C/(C+1)) by ring.
rewrite mulr1 -hIdentity in hThird.
exact:le_lt_trans hFirst (le_lt_trans hSecond hThird).
Qed.

End SliceSmoothingTrapezoidBounds.

(** Source for [slice_smoothing_epsilon]: the inward shifts e_i=(h/8)2^-i
    used to approximate gamma_h in Federer 4.2.1, p. 395.  They are
    positive, at most h/8, and tend to zero. *)
Definition slice_smoothing_epsilon (R:realType) (h:R) (i:nat):R:=
  h/8*(1/2)^+i.

(** Source for [slice_smoothing_radius]: the smoothing radii
    rho_i=e_i/(2(L+1)) for the approximation in Federer 4.2.1, p. 395.
    A function with Lipschitz constant L varies by at most e_i on a ball
    of radius 2 rho_i. *)
Definition slice_smoothing_radius (R:realType) (L h:R) (i:nat):R:=
  slice_smoothing_epsilon h i/(2*(L+1)).

(** Source for [slice_smoothing_cap]: the Lipschitz constants L/(h-2e_i)
    of the functions chi_i in Federer 4.2.1, p. 395; they tend to L/h. *)
Definition slice_smoothing_cap (R:realType) (L h:R) (i:nat):R:=
  L/(h-2*slice_smoothing_epsilon h i).

(** Source for [slice_smoothing_common_cap]: the common bound 4L/(3h) of
    the Lipschitz constants of the chi_i in Federer 4.2.1, p. 395. *)
Definition slice_smoothing_common_cap (R:realType) (L h:R):R:=4*L/(3*h).

Section SliceSmoothingParameters.
Variable R:realType.
Variables L h:R.

(** Source for [slice_smoothing_epsilon_positive]: auxiliary lemma for the
    approximation in Federer 4.2.1, p. 395; the shifts e_i are positive. *)
Lemma slice_smoothing_epsilon_positive i:0<h->0<slice_smoothing_epsilon h i.
Proof.
move=>hh;rewrite /slice_smoothing_epsilon;apply:mulr_gt0;first lra.
by apply:exprn_gt0;lra.
Qed.

(** Source for [slice_smoothing_epsilon_le]: auxiliary lemma for the
    approximation in Federer 4.2.1, p. 395; the shifts satisfy e_i<=h/8. *)
Lemma slice_smoothing_epsilon_le i:0<h->slice_smoothing_epsilon h i<=h/8.
Proof.
move=>hh;rewrite /slice_smoothing_epsilon.
have hPower:(1/2:R)^+i<=1 by apply:exprn_ile1;lra.
have hBase:0<=h/8 by lra.
have hProduct:=ler_wpM2l hBase hPower.
by rewrite mulr1 in hProduct.
Qed.

(** Source for [slice_smoothing_inset_denominator]: auxiliary lemma for
    the approximation in Federer 4.2.1, p. 395; the stretched trapezoid
    has positive width h-2e_i. *)
Lemma slice_smoothing_inset_denominator i:0<h->
  0<h-2*slice_smoothing_epsilon h i.
Proof. move=>hh;have hLe:=slice_smoothing_epsilon_le i hh;lra. Qed.

(** Source for [slice_smoothing_radius_positive]: auxiliary lemma for the
    approximation in Federer 4.2.1, p. 395; the smoothing radii are
    positive. *)
Lemma slice_smoothing_radius_positive i:0<=L->0<h->
  0<slice_smoothing_radius L h i.
Proof.
move=>hL hh;rewrite /slice_smoothing_radius.
have hEps:=slice_smoothing_epsilon_positive i hh.
apply:divr_gt0=>//;lra.
Qed.

(** Source for [slice_smoothing_radius_twice]: auxiliary lemma for the
    approximation in Federer 4.2.1, p. 395; 2 rho_i=e_i/(L+1). *)
Lemma slice_smoothing_radius_twice i:0<=L->
  2*slice_smoothing_radius L h i=slice_smoothing_epsilon h i/(L+1).
Proof. move=>hL;rewrite /slice_smoothing_radius;field;lra. Qed.

(** Source for [slice_smoothing_radius_margin]: auxiliary lemma for the
    condition spt d chi_i in {x: r<u(x)<r+h} of Federer 4.2.1, p. 395.
    A function with Lipschitz constant L varies by at most e_i over a
    distance 2 rho_i. *)
Lemma slice_smoothing_radius_margin i:0<=L->0<h->
  L*(2*slice_smoothing_radius L h i)<=slice_smoothing_epsilon h i.
Proof.
move=>hL hh.
have hD:0<L+1 by lra.
have hRatio:L/(L+1)<=1 by rewrite ler_pdivrMr // mul1r;lra.
have hEps:0<=slice_smoothing_epsilon h i:=
  ltW (slice_smoothing_epsilon_positive i hh).
have hProduct:=ler_wpM2l hEps hRatio;rewrite mulr1 in hProduct.
rewrite (slice_smoothing_radius_twice i hL).
have hIdentity:L*(slice_smoothing_epsilon h i/(L+1))=
  slice_smoothing_epsilon h i*(L/(L+1)) by ring.
by rewrite hIdentity.
Qed.

(** Source for [slice_smoothing_uniform_error_tail]: auxiliary lemma for
    the uniform approximation of gamma_h o u in Federer 4.2.1, p. 395;
    the error bounds 2e_i/h tend to zero. *)
Lemma slice_smoothing_uniform_error_tail delta:0<h->0<delta->exists N:nat,
  forall i,(N<=i)%N->2*slice_smoothing_epsilon h i/h<delta.
Proof.
move=>hh hd.
have hq:0<(1/2:R)<1 by apply/andP;split;lra.
have hM:0<=(1/4:R) by lra.
have [N hN]:=@geometric_uniform_tail R (1/2) (1/4) delta hq hM hd.
exists N=>i hi;have hSmall:=hN i hi.
have hEq:2*slice_smoothing_epsilon h i/h=(1/2)^+i*(1/4).
  rewrite /slice_smoothing_epsilon;move:((1/2:R)^+i)=>p;field;lra.
by rewrite hEq.
Qed.

(** Source for [slice_smoothing_cap_nonnegative]: auxiliary lemma for the
    approximation in Federer 4.2.1, p. 395; the constants L/(h-2e_i) are
    nonnegative. *)
Lemma slice_smoothing_cap_nonnegative i:0<=L->0<h->
  0<=slice_smoothing_cap L h i.
Proof.
move=>hL hh;have hDen:=slice_smoothing_inset_denominator i hh.
rewrite /slice_smoothing_cap;exact:divr_ge0 hL (ltW hDen).
Qed.

(** Source for [slice_smoothing_common_cap_nonnegative]: auxiliary lemma
    for the approximation in Federer 4.2.1, p. 395; the common bound
    4L/(3h) is nonnegative. *)
Lemma slice_smoothing_common_cap_nonnegative:0<=L->0<h->
  0<=slice_smoothing_common_cap L h.
Proof. move=>hL hh;rewrite /slice_smoothing_common_cap;apply:divr_ge0;lra. Qed.

(** Source for [slice_smoothing_cap_le_common]: auxiliary lemma for the
    approximation in Federer 4.2.1, p. 395; L/(h-2e_i)<=4L/(3h). *)
Lemma slice_smoothing_cap_le_common i:0<=L->0<h->
  slice_smoothing_cap L h i<=slice_smoothing_common_cap L h.
Proof.
move=>hL hh.
have hLe:=slice_smoothing_epsilon_le i hh.
have hDen:0<h-2*slice_smoothing_epsilon h i by lra.
have hRef:0<3*h/4 by lra.
have hInv:(h-2*slice_smoothing_epsilon h i)^-1<=(3*h/4)^-1.
  by rewrite (lef_pV2 hDen hRef);lra.
have hCompare:=ler_wpM2l hL hInv.
have hEq:L/(3*h/4)=slice_smoothing_common_cap L h.
  rewrite /slice_smoothing_common_cap;field;lra.
by rewrite /slice_smoothing_cap;rewrite hEq in hCompare.
Qed.

(** Source for [slice_smoothing_cap_le_two]: auxiliary lemma for the
    approximation in Federer 4.2.1, p. 395; L/(h-2e_i)<=2L/h. *)
Lemma slice_smoothing_cap_le_two i:0<=L->0<h->
  slice_smoothing_cap L h i<=2*L/h.
Proof.
move=>hL hh.
have hLe:=slice_smoothing_epsilon_le i hh.
have hDen:0<h-2*slice_smoothing_epsilon h i by lra.
have hHalf:0<h/2 by lra.
have hInv:(h-2*slice_smoothing_epsilon h i)^-1<=(h/2)^-1.
  by rewrite (lef_pV2 hDen hHalf);lra.
have hCompare:=ler_wpM2l hL hInv.
have hEq:L/(h/2) = 2*L/h by rewrite invf_div;ring.
by rewrite /slice_smoothing_cap;rewrite hEq in hCompare.
Qed.

(** Source for [slice_smoothing_cap_radius]: auxiliary lemma for the
    uniform approximation of gamma_h o u in Federer 4.2.1, p. 395.  The
    smoothing error (L/(h-2e_i)) rho_i is at most e_i/h. *)
Lemma slice_smoothing_cap_radius i:0<=L->0<h->
  slice_smoothing_cap L h i*slice_smoothing_radius L h i<=
    slice_smoothing_epsilon h i/h.
Proof.
move=>hL hh.
have hCap:=slice_smoothing_cap_le_two i hL hh.
have hRho:0<=slice_smoothing_radius L h i:=
  ltW (slice_smoothing_radius_positive i hL hh).
have hProduct:=ler_wpM2r hRho hCap.
have hD:0<L+1 by lra.
have hRatio:L/(L+1)<=1 by rewrite ler_pdivrMr // mul1r;lra.
have hEps:=slice_smoothing_epsilon_positive i hh.
have hE:0<=slice_smoothing_epsilon h i/h by apply:divr_ge0;lra.
have hRest:=ler_wpM2l hE hRatio;rewrite mulr1 in hRest.
apply:le_trans hProduct _.
have hFirst:2*L/h*slice_smoothing_radius L h i=
  L/h*(2*slice_smoothing_radius L h i) by ring.
have hIdentity:2*L/h*slice_smoothing_radius L h i=
    (slice_smoothing_epsilon h i/h)*(L/(L+1)).
  by rewrite hFirst (slice_smoothing_radius_twice i hL);ring.
by rewrite hIdentity.
Qed.

(** Source for [slice_smoothing_cap_tail]: the limit
    Lip(chi_i) -> Lip(gamma_h o u) <= Lip(u)/h of Federer 4.2.1, p. 395,
    for the constants L/(h-2e_i): they tend to L/h. *)
Lemma slice_smoothing_cap_tail epsilon:0<=L->0<h->0<epsilon->exists N:nat,
  forall i,(N<=i)%N->`|slice_smoothing_cap L h i-L/h|<epsilon.
Proof.
move=>hL hh hEpsilon.
have hC:=slice_smoothing_common_cap_nonnegative hL hh.
have hC1:0<slice_smoothing_common_cap L h+1 by lra.
have hDelta:0<epsilon/(slice_smoothing_common_cap L h+1) by apply:divr_gt0.
have [N hN]:=slice_smoothing_uniform_error_tail hh hDelta.
exists N=>i hi.
have hDen:=slice_smoothing_inset_denominator i hh.
have hEps:=slice_smoothing_epsilon_positive i hh.
have hCap0:=slice_smoothing_cap_nonnegative i hL hh.
have hProduct:slice_smoothing_cap L h i*(h-2*slice_smoothing_epsilon h i)=L.
  by rewrite /slice_smoothing_cap divfK // gt_eqF.
have hEq:slice_smoothing_cap L h i-L/h=
    slice_smoothing_cap L h i*(2*slice_smoothing_epsilon h i/h).
  move:(slice_smoothing_cap L h i) hProduct=>c hc;rewrite -hc;field;lra.
have hFactor:0<=2*slice_smoothing_epsilon h i/h by apply:divr_ge0;lra.
rewrite hEq ger0_norm;last exact:mulr_ge0 hCap0 hFactor.
exact:(slice_smoothing_product_small hCap0
  (slice_smoothing_cap_le_common i hL hh) hFactor (hN i hi) hEpsilon).
Qed.

End SliceSmoothingParameters.

Section SliceSmoothingFamily.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hR:=(@scalar_absolute_value_norm R).
Variables L h r:R.
Variable u:X->R^o.
Hypothesis hL:0<=L.
Hypothesis hh:0<h.
Hypothesis hLip:forall x y,`|u x-u y|<=L*NX (x-y).

(** Source for [slice_smoothing_input_plateau]: auxiliary lemma for the
    condition spt d chi_i in {x: r<u(x)<r+h} of Federer 4.2.1, p. 395.
    If x lies outside the open strip, the stretched trapezoid composed
    with u is constant on the closed ball of radius 2 rho_i about x. *)
Lemma slice_smoothing_input_plateau i x:~(r<u x<r+h)->exists c:R,
  forall z,NX (x-z)<=2*slice_smoothing_radius L h i->
    current_slice_inset_trapezoid h (slice_smoothing_epsilon h i) r (u z)=c.
Proof.
move=>hOutside.
have hDen:=slice_smoothing_inset_denominator i hh.
have hMove z:NX (x-z)<=2*slice_smoothing_radius L h i->
    `|u z-u x|<=slice_smoothing_epsilon h i.
  move=>hz.
  have hNear:NX (z-x)<=2*slice_smoothing_radius L h i.
    have hDiff:z-x=-(x-z) by rewrite opprB.
    by rewrite hDiff (real_seminorm_negate hNX.1).
  have hScale:=ler_wpM2l hL hNear.
  exact:le_trans (hLip z x)
    (le_trans hScale (slice_smoothing_radius_margin i hL hh)).
have hRange z:NX (x-z)<=2*slice_smoothing_radius L h i->
    -slice_smoothing_epsilon h i<=u z-u x<=slice_smoothing_epsilon h i.
  by move=>hz;rewrite -ler_norml;exact:hMove.
case:(leP (u x) r)=>[hLow|hLow].
- exists 0=>z hz;apply:slice_smoothing_inset_below=>//.
  have hBounds:=hRange z hz;lra.
- case:(ltP (u x) (r+h))=>[hHigh|hHigh].
  + by case:hOutside;rewrite hLow hHigh.
  + exists 1=>z hz;apply:slice_smoothing_inset_above=>//.
    have hBounds:=hRange z hz;lra.
Qed.

(** Source for [slice_smoothing_family_exists]: Federer 4.2.1, p. 395:
    "For each h>0 we uniformly approximate gamma_h o u by a sequence of
    functions chi_i in E^0(R^n) with spt d chi_i in {x: r<u(x)<r+h},
    Lip(chi_i) -> Lip(gamma_h o u) <= Lip(u)/h as i -> oo".  Here u has
    Lipschitz constant L and chi_i has Lipschitz constant L/(h-2e_i);
    the differential of chi_i vanishes at every point outside the open
    strip. *)
Theorem slice_smoothing_family_exists:
  exists chi:nat->X->R^o,
    (forall i,norm_class_all_orders hNX hR setT (chi i)) /\
    (forall i x y,`|chi i x-chi i y|<=slice_smoothing_cap L h i*NX (x-y)) /\
    (forall i x,~(r<u x<r+h)->
      has_norm_differential NX (fun t:R^o=>`|t|) setT (chi i) x 0) /\
    forall delta,0<delta->exists N:nat,forall i,(N<=i)%N->forall x,
      `|chi i x-current_slice_trapezoid h r (u x)|<delta.
Proof.
pose F (i:nat) (x:X):R^o:=
  current_slice_inset_trapezoid h (slice_smoothing_epsilon h i) r (u x).
have hK i:0<=slice_smoothing_cap L h i:=slice_smoothing_cap_nonnegative i hL hh.
have hC:0<=slice_smoothing_common_cap L h:=
  slice_smoothing_common_cap_nonnegative hL hh.
have hKC i:slice_smoothing_cap L h i<=slice_smoothing_common_cap L h:=
  slice_smoothing_cap_le_common i hL hh.
have hF i x y:`|F i x-F i y|<=slice_smoothing_cap L h i*NX (x-y).
  exact:(@slice_smoothing_inset_composition_bound R n h
    (slice_smoothing_epsilon h i) r u L
    (slice_smoothing_inset_denominator i hh) hL hLip x y).
have hRho i:0<slice_smoothing_radius L h i:=
  slice_smoothing_radius_positive i hL hh.
have hPlateau i x:~(r<u x<r+h)->exists c:R,forall z,
    NX (x-z)<=2*slice_smoothing_radius L h i->F i z=c.
  by move=>hx;exact:(@slice_smoothing_input_plateau i x hx).
have [chi [hSmooth [hSharp [_ [hError hZero]]]]]:=
  @ambient_scalar_smoothing_with_plateaux_exists R n F
    (slice_smoothing_cap L h) (slice_smoothing_common_cap L h)
    (slice_smoothing_radius L h) hK hC hKC hF hRho
    [set y|r<u y<r+h] hPlateau.
have hApprox i x:`|chi i x-current_slice_trapezoid h r (u x)|<=
    2*slice_smoothing_epsilon h i/h.
  have hConv:`|chi i x-F i x|<=slice_smoothing_epsilon h i/h.
    exact:le_trans (hError i x) (slice_smoothing_cap_radius i hL hh).
  have hDen:=slice_smoothing_inset_denominator i hh.
  have hPre:`|F i x-current_slice_trapezoid h r (u x)|<=
      slice_smoothing_epsilon h i/h.
    apply:(@slice_smoothing_inset_error R h (slice_smoothing_epsilon h i) r
      (u x) hh (slice_smoothing_epsilon_positive i hh)).
    lra.
  have hTriangle:=ler_normD (chi i x-F i x)
    (F i x-current_slice_trapezoid h r (u x)).
  have hSplit:(chi i x-F i x)+(F i x-current_slice_trapezoid h r (u x))=
    chi i x-current_slice_trapezoid h r (u x) by rewrite addrA subrK.
  rewrite hSplit in hTriangle.
  have hSum:=lerD hConv hPre.
  have hEq:slice_smoothing_epsilon h i/h+slice_smoothing_epsilon h i/h=
    2*slice_smoothing_epsilon h i/h by ring.
  rewrite hEq in hSum.
  exact:le_trans hTriangle hSum.
exists chi;split;first exact:hSmooth.
split;first exact:hSharp.
split;first by move=>i x hx;exact:hZero i x hx.
move=>delta hd;have [N hN]:=slice_smoothing_uniform_error_tail hh hd.
exists N=>i hi x;exact:le_lt_trans (hApprox i x) (hN i hi).
Qed.

End SliceSmoothingFamily.

Section MetricSliceSmoothingFamily.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variables h r:R.
Variable u:X->R^o.
Hypothesis hh:0<h.
Hypothesis hMetric:@is_metric_lipschitz R XT (real_line_metric R) setT u.

(** Source for [slice_smoothing_metric_lipschitz_family_exists]: Federer
    4.2.1, p. 395: "For each h>0 we uniformly approximate gamma_h o u by
    a sequence of functions chi_i in E^0(R^n) with
    spt d chi_i in {x: r<u(x)<r+h}, Lip(chi_i) -> Lip(gamma_h o u) <=
    Lip(u)/h as i -> oo".  The constant L is now the least Lipschitz
    constant Lip(u) of 2.2.7. *)
Theorem slice_smoothing_metric_lipschitz_family_exists:
  exists chi:nat->X->R^o,
    (forall i,norm_class_all_orders hNX (@scalar_absolute_value_norm R)
      setT (chi i)) /\
    (forall i x y,`|chi i x-chi i y|<=
      slice_smoothing_cap (metric_lipschitz_constant hMetric) h i*NX (x-y)) /\
    (forall i x,~(r<u x<r+h)->
      has_norm_differential NX (fun t:R^o=>`|t|) setT (chi i) x 0) /\
    forall delta,0<delta->exists N:nat,forall i,(N<=i)%N->forall x,
      `|chi i x-current_slice_trapezoid h r (u x)|<delta.
Proof.
have hNonnegative:=metric_lipschitz_constant_nonnegative hMetric.
have hBound x y:`|u x-u y|<=metric_lipschitz_constant hMetric*NX (x-y).
  exact:(@metric_lipschitz_constant_attained R XT (real_line_metric R) setT
    u hMetric x y Logic.I Logic.I).
exact:(@slice_smoothing_family_exists R n (metric_lipschitz_constant hMetric)
  h r u hNonnegative hh hBound).
Qed.

End MetricSliceSmoothingFamily.

Section SliceSmoothingForms.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation hR:=(@scalar_absolute_value_norm R).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT:=(current_domain R n U).
Local Notation Y:=(A_m X R^o 0%N).
Local Notation NY0:=(@current_form_comass R h2 n 0%N).
Local Notation NY1:=(@current_form_comass R h2 n 1%N).
Local Notation hNY0:=(@current_form_comass_real_norm R h2 n 0%N).
Local Notation hNY1:=(@current_form_comass_real_norm R h2 n 1%N).
Local Notation E:=(@current_smooth_space R h2 n U hU 0%N).
Local Notation ev0:=(@current_smooth_value R h2 n U hU 0%N).
Local Notation ev1:=(@current_smooth_value R h2 n U hU 1%N).
Local Notation hE:=(@current_smooth_space_laws R h2 n U hU 0%N).
Local Notation d:=(@smooth_current_exterior_derivative R h2 n 0 U hU).
Local Notation zf:=(@current_scalar_zero_form R n).
Local Notation coeff:=(@current_zero_form_coefficient R n).

(** Source for [slice_smoothing_zero_form_exists]: auxiliary lemma for
    "chi_i in E^0(R^n)" in Federer 4.2.1, p. 395.  A smooth real function
    on R^n defines a smooth form of degree zero on the open set U, by
    4.1.1 and 4.1.7. *)
Lemma slice_smoothing_zero_form_exists (chi:X->R^o):
  norm_class_all_orders hNX hR setT chi->
  exists g:E,forall x,U x->ev0 g x=zf (chi x).
Proof.
move=>hSmooth.
have hClass:norm_class_all_orders hNX hNY0 U (fun x=>zf (chi x)).
  move=>k.
  apply:(@norm_class_open_restriction R X Y NX NY0 hNX hNY0 setT U
    (fun x=>zf (chi x)) k (fun _ _=>Logic.I) hU).
  exact:(@norm_class_postcompose_linear R X R^o Y NX (fun t:R^o=>`|t|) NY0
    hNX hR hNY0 setT chi zf k (@current_scalar_zero_form_bounded R h2 n)
    (hSmooth k)).
exact:(smooth_function_evaluation_surjective hE hClass).
Qed.

(** Source for [slice_smoothing_zero_form_differential]: auxiliary lemma
    for the currents T L d chi_i of Federer 4.2.1, p. 395.  At a point
    of U the exterior derivative of the form of degree zero with
    coefficient chi is given, through the formula of 4.1.6, by the
    differential of chi. *)
Lemma slice_smoothing_zero_form_differential (chi:X->R^o) (g:E) x:
  (forall y,U y->ev0 g y=zf (chi y))->U x->
  exists D:Hom X Y,
    has_norm_differential NX (fun t:R^o=>`|t|) setT chi x (hom_comp coeff D) /\
    is_exterior_differential_value D (ev1 (d g) x).
Proof.
move=>hValue hx.
have [D [hD hExterior]]:=
  @smooth_current_exterior_derivative_actual R h2 n 0%N U hU g x hx.
exists D;split;last exact:hExterior.
have [e [he hBall]]:=hU x hx.
have hFull:has_norm_differential NX NY0 setT (fun y=>zf (chi y)) x D.
  apply:(@norm_differential_local_agreement R X Y NX NY0 hNX U setT
    (ev0 g) (fun y=>zf (chi y)) x D e he _ _ hD).
  - by move=>v hv;split=>// _;exact:hBall v hv.
  - by move=>v hv hUv;exact:hValue _ hUv.
have hCoefficient:=@norm_differential_postcompose R X Y R^o NX NY0
  (fun t:R^o=>`|t|) hNX setT (fun y=>zf (chi y)) x D coeff hFull
  (@current_zero_form_coefficient_bounded R h2 n).
apply:(@norm_differential_domain_agreement R X R^o NX (fun t:R^o=>`|t|) hNX
  setT (fun y=>coeff (zf (chi y))) chi x (hom_comp coeff D) _ hCoefficient).
by move=>y _;rewrite current_scalar_zero_form_inverse.
Qed.

(** Source for [slice_smoothing_zero_form_exterior_bound]: auxiliary lemma
    for M(T L d chi_i) <= Lip(chi_i) ||T||{x: r<u(x)<r+h} in Federer
    4.2.1, p. 395.  A bound K |v| for the differential of chi at x gives
    the comass bound |d chi(x)|<=K, by the formula of 4.1.6. *)
Lemma slice_smoothing_zero_form_exterior_bound (chi:X->R^o) (g:E) (K:R) x:
  0<=K->(forall y,U y->ev0 g y=zf (chi y))->U x->
  (forall D:Hom X R^o,
    has_norm_differential NX (fun t:R^o=>`|t|) setT chi x D->
    forall v,`|D v|<=K*NX v)->
  NY1 (ev1 (d g) x)<=K.
Proof.
move=>hK hValue hx hBound.
have [D [hD hExterior]]:=slice_smoothing_zero_form_differential hValue hx.
have hDifferential v:NY0 (D v)<=K*NX v.
  rewrite (@current_zero_form_coefficient_norm R h2 n);exact:hBound _ hD v.
apply:(alternating_form_unit_tuple_least hNX (@scalar_absolute_value_norm R)
  (@current_form_comass_is_induced R h2 n 1%N _) hK)=>t hUnit.
rewrite hExterior exterior_differential_trace_tuple_values big_ord1 expr0 scale1r.
have hEmpty:exterior_omitted_tuple t ord0=[tuple]:=tuple0 _.
rewrite hEmpty.
have hNorm:`|(D (tnth t ord0)) [tuple]|=NY0 (D (tnth t ord0)).
  symmetry;exact:(@current_zero_form_coefficient_norm R h2 n (D (tnth t ord0))).
rewrite hNorm.
have hScale:=ler_wpM2l hK (hUnit ord0);rewrite mulr1 in hScale.
exact:le_trans (hDifferential (tnth t ord0)) hScale.
Qed.

(** Source for [slice_smoothing_zero_form_exterior_lipschitz]: auxiliary
    lemma for M(T L d chi_i) <= Lip(chi_i) ||T||{x: r<u(x)<r+h} in
    Federer 4.2.1, p. 395.  If chi has Lipschitz constant K, then
    |d chi(x)|<=K at every point x of U, by 3.1.1 and 4.1.6. *)
Lemma slice_smoothing_zero_form_exterior_lipschitz (chi:X->R^o) (g:E) (K:R) x:
  0<=K->(forall y,U y->ev0 g y=zf (chi y))->U x->
  (forall a b,`|chi a-chi b|<=K*NX (a-b))->
  NY1 (ev1 (d g) x)<=K.
Proof.
move=>hK hValue hx hLipschitz.
apply:(slice_smoothing_zero_form_exterior_bound hK hValue hx)=>D hD v.
exact:(@norm_differential_global_lipschitz_bound R X R^o NX (fun t:R^o=>`|t|)
  hNX hR chi x D K hD hLipschitz v).
Qed.

(** Source for [slice_smoothing_zero_form_exterior_zero]: auxiliary lemma
    for spt d chi_i in {x: r<u(x)<r+h} in Federer 4.2.1, p. 395.  If the
    differential of chi vanishes at a point x of U, then d chi(x)=0. *)
Lemma slice_smoothing_zero_form_exterior_zero (chi:X->R^o) (g:E) x:
  (forall y,U y->ev0 g y=zf (chi y))->U x->
  has_norm_differential NX (fun t:R^o=>`|t|) setT chi x 0->
  ev1 (d g) x=0.
Proof.
move=>hValue hx hZero.
have hLe:NY1 (ev1 (d g) x)<=0.
  apply:(slice_smoothing_zero_form_exterior_bound (lexx 0) hValue hx)=>D hD v.
  by rewrite -(norm_differential_unique hNX hR hZero hD) hom_zeroE normr0 mul0r.
apply:hNY1.2;apply/eqP;rewrite eq_le hLe /=.
exact:real_seminorm_nonnegative hNY1.1 _.
Qed.

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variables r h:R.

(** Source for [current_slice_smooth_approximation_exists]: Federer 4.2.1,
    p. 395: "For each h>0 we uniformly approximate gamma_h o u by a
    sequence of functions chi_i in E^0(R^n) with
    spt d chi_i in {x: r<u(x)<r+h}, Lip(chi_i) -> Lip(gamma_h o u) <=
    Lip(u)/h as i -> oo".  The chi_i are smooth forms of degree zero on
    the open set U.  The numbers cap_i bound the comass of d chi_i and
    tend to Lip(u)/h; this is the form of the hypotheses of
    [current_slice_fixed_radius_mass_bound]. *)
Theorem current_slice_smooth_approximation_exists:0<h->
  exists (g:nat->E) (cap:nat->R),
    (forall delta,0<delta->exists N,forall i,(N<=i)%N->forall x:UT,
      NY0 (zf (current_slice_trapezoid h r (u (set_val x)))-
        ev0 (g i) (set_val x))<delta) /\
    (forall epsilon,0<epsilon->exists N,forall i,(N<=i)%N->
      `|cap i-metric_lipschitz_constant hLip/h|<epsilon) /\
    (forall i (x:UT),@current_slice_band R n U u r h x->
      NY1 (ev1 (d (g i)) (set_val x))<=cap i) /\
    (forall i (x:UT),~ @current_slice_band R n U u r h x->
      ev1 (d (g i)) (set_val x)=0).
Proof.
move=>hh.
have hL:=metric_lipschitz_constant_nonnegative hLip.
have [chi [hSmooth [hSharp [hZero hUniform]]]]:=
  @slice_smoothing_metric_lipschitz_family_exists R n h r u hh hLip.
have hForm i:exists g:E,forall x,U x->ev0 g x=zf (chi i x).
  exact:slice_smoothing_zero_form_exists (hSmooth i).
have [g hg]:=choice hForm.
exists g,(slice_smoothing_cap (metric_lipschitz_constant hLip) h);split.
- move=>delta hDelta;have [N hN]:=hUniform delta hDelta.
  exists N=>i hi x.
  have hx:U (set_val x):=set_valP x.
  rewrite (hg i _ hx) (@current_zero_form_coefficient_norm R h2 n)
    (linB (hom_linear coeff)) !current_scalar_zero_form_inverse distrC.
  exact:hN i hi (set_val x).
- split;first by move=>epsilon hEpsilon;exact:slice_smoothing_cap_tail.
  split.
  + move=>i x _.
    exact:(slice_smoothing_zero_form_exterior_lipschitz
      (slice_smoothing_cap_nonnegative i hL hh) (hg i) (set_valP x)
      (hSharp i)).
  + move=>i x hOff.
    exact:(slice_smoothing_zero_form_exterior_zero (hg i) (set_valP x)
      (hZero i (set_val x) hOff)).
Qed.

End SliceSmoothingForms.
