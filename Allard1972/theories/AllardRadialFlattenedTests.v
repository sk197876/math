(** Allard (1972), proof of 5.1(1), pp. 444–445.
    The flattened scalar profile is smooth, and its
    differentiated product is the function used in
    the weighted derivative error estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology normedtype ring.
From Federer Require Import Hom RealNormUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormDifferentialUP NormDifferentialLinear
  NormHigherCurveDerivativeUP ProductInnerDifferential
  NormDifferentialSubtraction NormDifferentialScalarProduct.
From Allard Require Import AllardRadialProfileFlattening.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialFlattenedTests.
Variable R : realType.
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Variables theta theta' chi chi' : R^o -> R^o.
Variable r : R.
Local Notation f := (allard_flattened_radial_profile theta chi r).
Local Notation f' := (allard_flattened_radial_profile_derivative theta theta' chi chi' r).

Local Lemma scalar_domain_is_interior (x : R^o) : norm_domain_interior abs setT x.
Proof.
by exists 1; split; first exact: ltr01.
Qed.

Local Lemma scalar_rescaling_bounded : norm_bounded_linear abs abs (coef r^-1).
Proof.
exists `|r^-1|; split; first exact: normr_ge0.
by move=> t; change (`|t*r^-1| <= `|r^-1| * `|t|); rewrite normrM mulrC.
Qed.

Theorem allard_radial_flattened_class :
  norm_class_all_orders hAbs hAbs setT theta ->
  norm_class_all_orders hAbs hAbs setT chi ->
  norm_class_all_orders hAbs hAbs setT f.
Proof.
move=> smooth_theta smooth_chi k.
have rescale := @norm_class_linear R R^o R^o abs abs hAbs hAbs setT
  (coef r^-1) k (fun x _ => scalar_domain_is_interior x) scalar_rescaling_bounded.
have chi_rescale : norm_class hAbs hAbs setT (fun t => chi (t/r)) k.
  exact: (@norm_class_compose_on R R^o R^o R^o abs abs abs hAbs hAbs hAbs
    setT setT _ chi k (fun _ _ => Logic.I) rescale (smooth_chi k)).
have theta_constant := @norm_class_constant R R^o R^o abs abs hAbs hAbs setT
  (theta 0) k (fun x _ => scalar_domain_is_interior x).
have offset := norm_class_subtract (smooth_theta k) theta_constant.
have product := @norm_class_scalar_product R R^o R^o abs abs hAbs hAbs setT
  (fun t => chi (t/r)) (fun t => theta t-theta 0) k chi_rescale offset.
exact: (norm_class_subtract (smooth_theta k) product).
Qed.

Theorem allard_radial_flattened_differential :
  (forall x, has_norm_differential abs abs setT theta x (coef (theta' x))) ->
  (forall x, has_norm_differential abs abs setT chi x (coef (chi' x))) ->
  forall x, has_norm_differential abs abs setT f x (coef (f' x)).
Proof.
move=> derivative_theta derivative_chi x.
have rescale := @norm_differential_linear R R^o R^o abs abs hAbs hAbs setT x
  (coef r^-1) (scalar_domain_is_interior x) scalar_rescaling_bounded.
have chi_rescale := @norm_differential_compose_on R R^o R^o R^o abs abs abs
  hAbs hAbs hAbs setT setT (coef r^-1) chi x (coef r^-1) (coef (chi' (x/r)))
  (fun _ _ => Logic.I) rescale (derivative_chi (x/r)).
have theta_constant := @norm_differential_constant R R^o R^o abs abs hAbs hAbs setT
  x (theta 0) (scalar_domain_is_interior x).
have offset := norm_differential_subtract hAbs hAbs (derivative_theta x) theta_constant.
rewrite subr0 in offset.
have product := @norm_differential_scalar_product R R^o R^o abs abs hAbs hAbs setT
  (fun t => chi (t/r)) (fun t => theta t-theta 0) x
  (hom_comp (coef (chi' (x/r))) (coef r^-1)) (coef (theta' x)) chi_rescale offset.
have output := norm_differential_subtract hAbs hAbs (derivative_theta x) product.
apply: (eq_ind _ (fun D => has_norm_differential abs abs setT f x D) output).
apply: hom_ext=> h.
rewrite /scalar_vector_product_linear_term.
change (h*theta' x - ((h*r^-1*chi' (x/r)) * (theta x-theta 0) +
  chi (x/r)*(h*theta' x)) = h*(f' x)).
rewrite /allard_flattened_radial_profile_derivative; ring.
Qed.

End AllardRadialFlattenedTests.
