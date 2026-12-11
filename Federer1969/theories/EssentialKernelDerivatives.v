(** Federer (1969), 5.2.7, p. 542: the actual multiindex
    derivatives of a smooth essentially homogeneous kernel. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates RealNormUP RealPower
  RealPowerSuccessor RealPowerNaturalHausdorff RealExponentialSealed
  NormDifferentialUP NormHigherDifferentialUP NormHigherDifferentialLocal
  NormHigherDifferentialUnique NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherMultiPartialUP NormRegularity ContinuousMultilinearUP ContinuousMultilinearSealed
  SymmetricForms SymmetricFormPostcompose SymmetricMultiIndices HomogeneousPolynomialFunctions
  PolynomialTaylorTerms PolynomialTaylorTermPolynomial HomogeneousPolynomialDifferentials
  PolynomialLinearComposition FiniteInnerSymmetricFormBounds
  EssentialHomogeneityUP EssentialKernelHigherDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section KernelMultiPartial.
Variable R : realType.
Variable m : nat.
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation X := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation hOpen := (@essential_kernel_punctured_interior R X N hN).
Local Notation Z := (fun j=>@ContinuousMultilinear.space R j X V N NV hN hNV).
Local Notation ev := (fun j=>@ContinuousMultilinear.evaluation R j X V N NV hN hNV).
Local Notation ZN := (fun j=>@ContinuousMultilinear.norm R j X V N NV hN hNV).
Local Notation hZ := (fun j=>@ContinuousMultilinear.laws R j X V N NV hN hNV).

(** Source for [kernel_polynomial_directional_contraction]: Federer
    5.2.7, p. 542. Fixing the vectors at which a Taylor contraction is
    evaluated leaves a homogeneous polynomial in the base point. This
    is the contraction of 1.10.4, p. 46. *)
Local Lemma kernel_polynomial_directional_contraction d k (phi : S_m X V d)
    (v : {ffun 'I_k -> X}) :
  is_homogeneous_polynomial (d-k) (fun x=>symmetric_taylor_term k phi x [tuple v j | j<k]).
Proof.
pose u := [tuple v j | j<k].
have hLin : linear (fun f : S_m X V k=>f u).
  by move=>a f g; rewrite sform_addE sform_scaleE.
pose E := @HomMap R (S_m X V k) V (fun f=>f u) (introT (asboolP _) hLin).
have [F hF] := @symmetric_taylor_term_polynomial R X V d k phi.
exists (symmetric_form_postcompose (hom_as_linear E) F)=>x.
rewrite sform_polynomial_postcompose -hF.
by [].
Qed.

(** Source for [kernel_logarithmic_polynomial_derivative]: Federer
    5.2.7, p. 542. In the derivative kernel the coefficient of log |x|
    is the corresponding derivative of the original polynomial, of
    degree lower by the number of differentiations. It vanishes if
    the order exceeds the original polynomial degree. *)
Lemma kernel_logarithmic_polynomial_derivative degree (P : X -> V) k
    (v : {ffun 'I_k -> X}) :
  kernel_logarithmic_polynomial degree P ->
  exists E : X -> Z k,
    (forall x, punctured x -> has_norm_higher_differential N ev ZN punctured P k x (E x)) /\
    kernel_logarithmic_polynomial (degree-k%:R) (fun x=>ev k v (E x)).
Proof.
move=>[hZero|[d [hDegree [phi hPhi]]]].
- exists (fun _=>0); split.
  + move=>x hx.
    have hAt := @norm_higher_differential_constant R X V N NV hN hNV
      Z ev ZN hZ punctured hOpen 0 0 (linear0 (@ev 0%N [ffun i : 'I_0=>(0:X)])) k x hx.
    have hConst j : @constant_higher_form R Z 0 j = 0 by case:j.
    rewrite hConst in hAt.
    apply: ((@norm_higher_differential_local_agreement R X V N NV hN hNV
      Z ev ZN hZ k punctured punctured punctured (fun _=>0) P hOpen
      (fun _ _=>iff_refl _) (fun y _ _=>esym (hZero y)) x hx 0).1 hAt).
  + left=> x; exact: linear0.
- have hPhiBound := @finite_inner_symmetric_form_bounded R X V B hB NV hNV.1
    m (@coordinate_basis R m) (@coordinate_basisP R m) d phi.
  have [E [hE [hD hCont]]] := @homogeneous_polynomial_differential_fields
    R X V N NV hN hNV Z ev ZN hZ punctured hOpen d phi hPhiBound.
  exists (E k); split.
  + move=>x hx.
    apply: ((@norm_higher_differential_local_agreement R X V N NV hN hNV
      Z ev ZN hZ k punctured punctured punctured (sform_polynomial_value phi) P hOpen
      (fun _ _=>iff_refl _) (fun y _ _=>esym (hPhi y)) x hx (E k x)).1 (hD k x hx)).
  + case: (leqP k d)=>hK.
    * right; exists (d-k)%N; split.
      -- by rewrite hDegree natrB.
      -- have [F hF] := kernel_polynomial_directional_contraction phi v.
         exists F=>x; by rewrite hE hF.
    * left=>x; by rewrite hE symmetric_taylor_term_above_degree // sform_zeroE.
Qed.

(** Source for [essential_kernel_derivative_field_scaling]: Federer
    5.2.7, p. 542. Taking kth differentials of the dilation law multiplies
    the left by t^k, so the power in the derivative law decreases by k.
    The two sides have the same actual higher differential on the
    punctured domain. *)
Lemma essential_kernel_derivative_field_scaling degree (K P : X -> V) k
    (D E : X -> Z k) :
  (forall x, punctured x -> has_norm_higher_differential N ev ZN punctured K k x (D x)) ->
  (forall x, punctured x -> has_norm_higher_differential N ev ZN punctured P k x (E x)) ->
  (forall t x, 0 < t -> punctured x ->
    K (t *: x) = real_power t degree *: (K x + RealExponential.logarithm t *: P x)) ->
  forall t x, 0 < t -> punctured x ->
  D (t *: x) = real_power t (degree-k%:R) *: (D x + RealExponential.logarithm t *: E x).
Proof.
move=>hD hE hK t x ht hx.
have hLeft := @essential_kernel_higher_differential_dilation R X V N NV hN hNV
  Z ev ZN hZ K t ht k D hD x hx.
have hScaled := @norm_higher_differential_field_scale R X V N NV hN hNV
  Z ev ZN hZ punctured k P E (RealExponential.logarithm t) hE.
have hSum := @norm_higher_differential_field_add R X V N NV hN hNV
  Z ev ZN hZ punctured k K _ D _ hD hScaled.
have hRight := @norm_higher_differential_field_scale R X V N NV hN hNV
  Z ev ZN hZ punctured k _ _ (real_power t degree) hSum x hx.
have hRight' := (@norm_higher_differential_local_agreement R X V N NV hN hNV
  Z ev ZN hZ k punctured punctured punctured (fun y=>K (t *: y)) _ hOpen
  (fun _ _=>iff_refl _) (fun y hy _=>hK t y ht hy) x hx _).2 hRight.
have hEq := norm_higher_differential_unique hN hNV hZ hLeft hRight'.
have hPower : real_power t degree = t^+k * real_power t (degree-k%:R).
  rewrite -(@real_power_natural_exponent R t k (ltW ht)) -real_power_add_exponents_positive //.
  by rewrite addrC subrK.
rewrite hPower -scalerA in hEq.
have htK : 0 < t^+k := exprn_gt0 _ ht.
move: (congr1 (fun y : Z k=>(t^+k)^-1 *: y) hEq).
by rewrite !(scalerA (t^+k)^-1 (t^+k)) mulVf ?gt_eqF // !scale1r.
Qed.

(** Source for [essential_kernel_multi_partial_homogeneous]: the first
    sentence on p. 542, Federer 5.2.7. The actual D^alpha of a smooth
    essentially homogeneous kernel has degree lambda-p. The result
    concerns every original multiindex of total degree p. *)
Theorem essential_kernel_multi_partial_homogeneous degree (K : X -> V) k
    (v : {ffun 'I_k -> X}) (D : X -> Z k) :
  (forall x, punctured x -> has_norm_higher_differential N ev ZN punctured K k x (D x)) ->
  @is_essentially_homogeneous_kernel R X V N degree K ->
  @is_essentially_homogeneous_kernel R X V N (degree-k%:R) (fun x=>ev k v (D x)).
Proof.
move=>hD [P [Q [hP [hQ hK]]]].
have [E [hE hPoly]] := @kernel_logarithmic_polynomial_derivative degree P k v hP.
apply: (@essentially_homogeneous_kernel_of_dilation R X V N hN
  (degree-k%:R) (fun x=>ev k v (D x)) (fun x=>ev k v (E x)) hPoly).
move=>t x ht hx.
have hKScale := @essentially_homogeneous_kernel_dilation R X V N hN degree K P Q hP hQ hK.
rewrite (@essential_kernel_derivative_field_scaling degree K P k D E hD hE hKScale t x ht hx).
by rewrite linearZ linearD linearZ.
Qed.

(** Source for [essential_kernel_smooth_multi_partial]: Federer
    5.2.7, p. 542, for an original multiindex alpha of degree k.
    The field is the actual D^alpha K on the punctured space, and
    the logarithmic polynomial and degree are supplied by the preceding
    differentiation of the dilation law. *)
Theorem essential_kernel_smooth_multi_partial degree (K : X -> V) k
    (alpha : symmetric_indices m k) :
  norm_class_all_orders hN hNV punctured K ->
  @is_essentially_homogeneous_kernel R X V N degree K ->
  exists G : X -> V,
    (forall x, punctured x ->
      has_norm_multi_partial N ev ZN punctured K alpha x (G x)) /\
    @is_essentially_homogeneous_kernel R X V N (degree-k%:R) G.
Proof.
move=>hSmooth hK.
have [_ [D [hD hContinuous]]] := hSmooth k.
pose v := norm_multi_partial_arguments R alpha.
exists (fun x=>ev k v (D x)); split.
- move=>x hx; exists (D x); by split; first exact: hD x hx.
- exact: (@essential_kernel_multi_partial_homogeneous degree K k v D hD hK).
Qed.
End KernelMultiPartial.
