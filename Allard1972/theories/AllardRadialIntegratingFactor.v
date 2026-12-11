(** Allard (1972), proof of 5.1(1), p. 445.
    Differentiate t f(t) for the integrating factor
    used in the radial Stieltjes identity. The power
    of t is -k and the derivative of the positive
    exponential is computed at the actual primitive. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormDifferentialLocal
  NormHigherCurveDerivativeUP ScalarCoefficientLinearAlgebra
  RealPower RealPowerDifferential RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff
  RealExponentialUP RealExponentialSealed RealExponentialDifferential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialIntegratingFactor.
Variable R : realType.
Variable k : nat.
Local Notation N := (fun t : R^o => `|t|).
Local Notation hN := (@scalar_absolute_value_norm R).
Local Notation coeff := (@scalar_coefficient_linear_map R R^o).
Local Notation exp := (@RealExponential.exponential R).
Local Notation power := (fun t : R^o => (real_power t (- k%:R) : R^o)).

Lemma allard_radial_integrating_factor_power (t : R) : 0 < t ->
  power t = (t^+k)^-1.
Proof.
move=> positive_t.
change (real_power t (- (k%:R : R)) = (t^+k)^-1).
by rewrite (@real_power_negative_exponent R t k%:R positive_t) real_power_natural_exponent ?ltW.
Qed.

Theorem allard_radial_integrating_factor_derivative (A : set R^o) (h : R^o -> R^o) (a q : R) :
  0 < a -> has_norm_differential N N A h a (coeff q) ->
  has_norm_differential N N A (fun t : R^o => power t * exp (h t)) a
    (coeff ((power a * exp (h a)) * (q-k%:R/a))).
Proof.
move=> positive_a differential_h.
have power_identity : real_power a (-k%:R-1) = power a/a.
  have add_exponents := @real_power_add_exponents_positive R a (-k%:R-1) 1 positive_a.
  rewrite subrK (real_power_one_exponent (ltW positive_a)) in add_exponents.
  by rewrite add_exponents mulfK ?gt_eqF.
have linear_power : real_power_linear_term (-k%:R) a = coeff ((-k%:R)*(power a/a)).
  apply: hom_ext=> t.
  change (((-k%:R) * real_power a (-k%:R-1))*t = t*((-k%:R)*(power a/a))).
  by rewrite power_identity (mulrC _ t).
have differential_power := @real_power_differential R (-k%:R) a positive_a.
rewrite linear_power in differential_power.
have restricted_power := norm_differential_restrict (fun _ _ => Logic.I)
  (norm_differential_interior differential_h) differential_power.
have linear_exp : real_exponential_linear_term (h a) = coeff (exp (h a)).
  by apply: hom_ext=> t; change (exp (h a)*t = t*exp (h a)); rewrite mulrC.
have differential_exp := @real_exponential_differential R (h a).
rewrite linear_exp in differential_exp.
have differential_exp_h := @norm_curve_chain_on_domain R R^o N hN A setT h exp a q (exp (h a))
  (fun _ _ => Logic.I) differential_h differential_exp.
have product := @norm_curve_scalar_product R R^o N hN A power (fun t => exp (h t)) a
  ((-k%:R)*(power a/a)) (q*exp (h a)) restricted_power differential_exp_h.
have value : ((-k%:R)*(power a/a)) * exp (h a) + power a * (q*exp (h a)) =
    (power a * exp (h a)) * (q-k%:R/a) by ring.
change (has_norm_differential N N A (fun t : R^o => power t * exp (h t)) a
  (coeff (((-k%:R)*(power a/a)) * exp (h a) + power a * (q*exp (h a))))) in product.
by rewrite value in product.
Qed.

End RadialIntegratingFactor.
