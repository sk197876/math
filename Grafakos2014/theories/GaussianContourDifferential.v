(** Grafakos (2014), Example 2.2.9, pp. 108–109.
    The two real components of exp(-pi (t+i s)^2) satisfy
    the differential identities used for the horizontal contour shift. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormDifferentialLocal
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialChain
  NormDifferentialScalarProduct NormHigherCurveDerivativeUP NormedPrimitiveCell
  NormOpenDomainLaws NormDifferentialScalar
  RealExponentialSealed RealExponentialDifferential
  CircularTrigonometrySealed CircularScalarLipschitz EllipticLegendreTrigonometry.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianContour.
Variable R : realType.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation cos := (@CircularTrigonometry.cosine R).
Local Notation sin := (@CircularTrigonometry.sine R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation L c := (@scalar_coefficient_linear_map R R^o c).
Local Notation D f x c := (has_norm_differential NS NS setT f x (L c)).

Local Lemma scalar_linear_differential c t : D (fun q : R^o => c*q) t c.
Proof.
have h := @norm_differential_linear R R^o R^o NS NS GS GS setT t (L c)
  (@norm_full_domain_interior R R^o NS t) (scalar_coefficient_linear_bound GS c).
have e : (L c : R^o -> R^o) = fun q : R^o => c*q.
  by apply: funext=> q; rewrite /scalar_coefficient_linear_map /= mulrC.
by rewrite e in h.
Qed.

Local Lemma scalar_affine_differential (f : R^o -> R^o) x d a b :
  D f x d -> D (fun t : R^o => a*f t+b) x (a*d).
Proof.
move=> hd.
have hI := @norm_full_domain_interior R R^o NS x.
have hc := @norm_differential_constant R R^o R^o NS NS GS GS setT x b hI.
have h := @norm_differential_scale R R^o R^o NS NS GS GS setT f x (L d) a hd.
have hs := @norm_differential_add R R^o R^o NS NS GS setT _ _ x _ _ h hc.
have e : a*:L d + 0 = L (a*d).
  apply: hom_ext=> q.
  rewrite addr0 hom_scaleE.
  change (a*(q*d) = q*(a*d)).
  by rewrite mulrCA.
by rewrite e in hs.
Qed.

Local Lemma scalar_product_differential (f g : R^o -> R^o) t a b :
  D f t a -> D g t b ->
  D (fun q : R^o => f q*g q) t (a*g t+f t*b).
Proof.
move=> hf hg.
have h := @norm_differential_scalar_product R R^o R^o NS NS GS GS setT
  f g t (L a) (L b) hf hg.
have e : scalar_vector_product_linear_term (f t) (g t) (L a) (L b) =
    L (a*g t+f t*b).
  apply: hom_ext=> v.
  rewrite /scalar_vector_product_linear_term hom_addE hom_compE hom_scaleE.
  change ((v*a)*g t+f t*(v*b)=v*(a*g t+f t*b)).
  ring.
by rewrite e in h.
Qed.

Local Lemma scalar_composition_differential (f g : R^o -> R^o) t a b :
  D f t a -> D g (f t) b -> D (fun q : R^o => g (f q)) t (b*a).
Proof.
move=> hf hg.
have h := @norm_differential_chain R R^o R^o R^o NS NS NS GS GS GS setT setT f g t (L a) (L b) hf hg.
have e : hom_comp (L b) (L a) = L (b*a).
  apply: hom_ext=> v; rewrite hom_compE.
  change ((v*a)*b = v*(b*a)); ring.
rewrite e in h.
apply: norm_differential_restrict h; last exact: norm_full_domain_interior.
by move=> x _; split.
Qed.

Local Lemma exponential_derivative t : D exp t (exp t).
Proof.
have h := @real_exponential_differential R t.
have e : real_exponential_linear_term t = L (exp t).
  by apply: hom_ext=> q; rewrite /real_exponential_linear_term /scalar_coefficient_linear_map /= mulrC.
by rewrite e in h.
Qed.

Local Lemma quadratic_differential a b t :
  D (fun q : R^o => a*q^+2+b) t (2*a*t).
Proof.
have hLin := @scalar_linear_differential 1 t.
have e : (fun q : R^o => 1*q) = (fun q => q) by apply: funext=> q; rewrite mul1r.
rewrite e in hLin.
have hS := @scalar_product_differential _ _ t 1 1 hLin hLin.
rewrite mul1r mulr1 in hS.
have h := @scalar_affine_differential _ t _ a b hS.
have eF : (fun q : R^o => a*(q*q)+b) = fun q : R^o => a*q^+2+b.
  by apply: funext=> q; rewrite expr2.
have eD : a*(t+t) = 2*a*t by ring.
by rewrite eF eD in h.
Qed.

Local Lemma gaussian_cos_differential a b c t :
  D (fun q : R^o => exp (a*q^+2+b)*cos (c*q)) t
    (exp (a*t^+2+b)*(2*a*t*cos (c*t)-c*sin (c*t))).
Proof.
have hE := @scalar_composition_differential _ exp t _ _
  (@quadratic_differential a b t) (exponential_derivative _).
have hC := @scalar_composition_differential _ cos t _ _
  (@scalar_linear_differential c t) (@circular_cosine_full_differential R (c*t)).
have h := @scalar_product_differential _ _ t _ _ hE hC.
have e : exp (a*t^+2+b)*(2*a*t)*cos (c*t)+exp (a*t^+2+b)*(-sin (c*t)*c) =
    exp (a*t^+2+b)*(2*a*t*cos (c*t)-c*sin (c*t)) by ring.
by rewrite e in h.
Qed.

Local Lemma gaussian_sin_differential a b c t :
  D (fun q : R^o => exp (a*q^+2+b)*sin (c*q)) t
    (exp (a*t^+2+b)*(2*a*t*sin (c*t)+c*cos (c*t))).
Proof.
have hE := @scalar_composition_differential _ exp t _ _
  (@quadratic_differential a b t) (exponential_derivative _).
have hS := @scalar_composition_differential _ sin t _ _
  (@scalar_linear_differential c t) (@circular_sine_full_differential R (c*t)).
have h := @scalar_product_differential _ _ t _ _ hE hS.
have e : exp (a*t^+2+b)*(2*a*t)*sin (c*t)+exp (a*t^+2+b)*(cos (c*t)*c) =
    exp (a*t^+2+b)*(2*a*t*sin (c*t)+c*cos (c*t)) by ring.
by rewrite e in h.
Qed.

Definition grafakos_gaussian_contour_real (t s : R) :=
  exp (pi*(s^+2-t^+2))*cos (2*pi*t*s).
Definition grafakos_gaussian_contour_imaginary (t s : R) :=
  -exp (pi*(s^+2-t^+2))*sin (2*pi*t*s).

Definition grafakos_gaussian_contour_real_dt (t s : R) :=
  exp (pi*(s^+2-t^+2))*(-2*pi*t*cos (2*pi*t*s)-2*pi*s*sin (2*pi*t*s)).
Definition grafakos_gaussian_contour_imaginary_dt (t s : R) :=
  exp (pi*(s^+2-t^+2))*(2*pi*t*sin (2*pi*t*s)-2*pi*s*cos (2*pi*t*s)).

Theorem grafakos_2_2_9_gaussian_contour_derivatives t s :
  D (fun q : R^o => grafakos_gaussian_contour_real q s) t (grafakos_gaussian_contour_real_dt t s) /\
  D (fun q : R^o => grafakos_gaussian_contour_imaginary q s) t (grafakos_gaussian_contour_imaginary_dt t s) /\
  D (fun q : R^o => grafakos_gaussian_contour_real t q) s (-grafakos_gaussian_contour_imaginary_dt t s) /\
  D (fun q : R^o => grafakos_gaussian_contour_imaginary t q) s (grafakos_gaussian_contour_real_dt t s).
Proof.
have eT (q : R) : -pi*q^+2+pi*s^+2 = pi*(s^+2-q^+2) by ring.
have eTS (q : R) : (2*pi*s)*q = 2*pi*q*s by ring.
have eS (q : R) : pi*q^+2+(-pi*t^+2) = pi*(q^+2-t^+2) by ring.
have hR := @gaussian_cos_differential (-pi) (pi*s^+2) (2*pi*s) t.
have hV := @gaussian_sin_differential (-pi) (pi*s^+2) (2*pi*s) t.
have hI := @scalar_affine_differential _ t _ (-1) 0 hV.
have hRS := @gaussian_cos_differential pi (-pi*t^+2) (2*pi*t) s.
have hVS := @gaussian_sin_differential pi (-pi*t^+2) (2*pi*t) s.
have hIS := @scalar_affine_differential _ s _ (-1) 0 hVS.
have eRealT : (fun q : R^o => exp (-pi*q^+2+pi*s^+2)*cos ((2*pi*s)*q)) =
    fun q : R^o => grafakos_gaussian_contour_real q s.
  by apply: funext=> q; rewrite /grafakos_gaussian_contour_real eT eTS.
have eImagT : (fun q : R^o => (-1)*(exp (-pi*q^+2+pi*s^+2)*sin ((2*pi*s)*q))+0) =
    fun q : R^o => grafakos_gaussian_contour_imaginary q s.
  by apply: funext=> q; rewrite /grafakos_gaussian_contour_imaginary eT eTS addr0 mulN1r mulNr.
have eRealS : (fun q : R^o => exp (pi*q^+2+-pi*t^+2)*cos ((2*pi*t)*q)) =
    fun q : R^o => grafakos_gaussian_contour_real t q.
  by apply: funext=> q; rewrite /grafakos_gaussian_contour_real eS.
have eImagS : (fun q : R^o => (-1)*(exp (pi*q^+2+-pi*t^+2)*sin ((2*pi*t)*q))+0) =
    fun q : R^o => grafakos_gaussian_contour_imaginary t q.
  by apply: funext=> q; rewrite /grafakos_gaussian_contour_imaginary eS addr0 mulN1r mulNr.
rewrite eRealT eT eTS in hR.
rewrite eImagT eT eTS in hI.
rewrite eRealS eS in hRS.
rewrite eImagS eS in hIS.
have er : exp (pi*(s^+2-t^+2))*(2*(-pi)*t*cos (2*pi*t*s)-2*pi*s*sin (2*pi*t*s)) =
    grafakos_gaussian_contour_real_dt t s by rewrite /grafakos_gaussian_contour_real_dt; ring.
have ei : (-1)*(exp (pi*(s^+2-t^+2))*(2*(-pi)*t*sin (2*pi*t*s)+2*pi*s*cos (2*pi*t*s))) =
    grafakos_gaussian_contour_imaginary_dt t s by rewrite /grafakos_gaussian_contour_imaginary_dt; ring.
have ers : exp (pi*(s^+2-t^+2))*(2*pi*s*cos (2*pi*t*s)-2*pi*t*sin (2*pi*t*s)) =
    -grafakos_gaussian_contour_imaginary_dt t s by rewrite /grafakos_gaussian_contour_imaginary_dt; ring.
have eis : (-1)*(exp (pi*(s^+2-t^+2))*(2*pi*s*sin (2*pi*t*s)+2*pi*t*cos (2*pi*t*s))) =
    grafakos_gaussian_contour_real_dt t s by rewrite /grafakos_gaussian_contour_real_dt; ring.
by rewrite er in hR; rewrite ei in hI; rewrite ers in hRS; rewrite eis in hIS.
Qed.
End GaussianContour.
