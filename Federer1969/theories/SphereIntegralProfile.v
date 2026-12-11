(** Federer (1969), 5.2.9, p. 545: the profile
      phi(s) = |s|^lambda (alpha + beta log|s|)     for s <> 0
    and psi(s) = beta |s|^lambda are continuous on R - {0}, the
    identity phi(t s) = t^lambda (phi(s) + log t psi(s)) holds for
    t > 0 and s <> 0, and phi, psi are dominated by three powers
    |s|^t with t > -1 when lambda > -1. The set of w in S^(m-1)
    with w_j = 0 is H^(m-1) null, by 3.2.13 and 2.10.45 in the form
    of the null theorem for homogeneous polynomials. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  NormClassOneUP NormClassZeroScalarProduct NormClassHigherDerivative
  NormRegularity NormRegularityOperations RealPower RealPowerSuccessor
  RealExponentialSealed RealExponentialLaws EssentialKernelRadialBounds
  HausdorffMeasure TensorUP GradedComponents SymmetricAlgebra SymmetricGrading
  SymmetricLowPowers SymmetricForms SymmetricFormIsomorphism
  PolynomialDiagonalNorm HomMonomorphisms PolynomialFunctions
  HomogeneousPolynomialFunctions EuclideanPolynomialSphereNull
  SphereIntegralRadialSmooth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelProfile.
Variable R : realType.
Local Notation NR := (fun t : R^o => `|t|).
Local Notation hNR := (scalar_absolute_value_norm R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation nonzero := (fun s : R^o => is_true (s != 0)).

(** Source for [kernel_profile]: the function
    phi(s) = |s|^lambda (alpha + beta log|s|) of Federer 5.2.9,
    p. 545, at s <> 0. *)
Definition kernel_profile (lambda alpha beta s : R) : R :=
  real_power `|s| lambda * (alpha + beta * log `|s|).

(** Source for [nonzero_reals_interior]: R - {0} is open,
    supporting Federer 5.2.9, p. 545. *)
Lemma nonzero_reals_interior (a : R^o) :
  a != 0 -> norm_domain_interior NR nonzero a.
Proof.
move=> ha; exists `|a|; split; first by rewrite normr_gt0.
move=> h hh; apply/eqP=> he.
have hah : a = - h by apply/eqP; rewrite -subr_eq0 opprK he.
by move: hh; rewrite hah normrN ltxx.
Qed.

(** Source for [absolute_value_nonzero_class]: s |-> |s| is
    continuous on R - {0}, supporting Federer 5.2.9, p. 545. *)
Lemma absolute_value_nonzero_class :
  norm_class hNR hNR nonzero (fun s : R^o => (`|s| : R^o)) 0.
Proof.
apply/norm_class_zeroP=> a ha; split; first exact: nonzero_reals_interior.
move=> e he; exists e; split=> // h _ hh.
apply: le_lt_trans (ler_dist_dist _ _) _.
by rewrite addrAC subrr add0r.
Qed.

(** Source for [logarithm_absolute_class]: s |-> log|s| is
    continuous on R - {0}, Federer 5.2.9, p. 545. *)
Lemma logarithm_absolute_class :
  norm_class hNR hNR nonzero (fun s : R^o => (log `|s| : R^o)) 0.
Proof.
apply: (@norm_class_compose_on R R^o R^o R^o NR NR NR hNR hNR hNR nonzero
  (fun t : R^o => 0 < t) _ _ 0 _ absolute_value_nonzero_class
  (logarithm_norm_class R 0)).
by move=> s hs; rewrite normr_gt0.
Qed.

(** Source for [power_absolute_class]: s |-> |s|^lambda is
    continuous on R - {0}, Federer 5.2.9, p. 545. *)
Lemma power_absolute_class (lambda : R) :
  norm_class hNR hNR nonzero (fun s : R^o => (real_power `|s| lambda : R^o)) 0.
Proof.
have hScaled := norm_class_scale lambda logarithm_absolute_class.
have hExp := @norm_class_compose_on R R^o R^o R^o NR NR NR hNR hNR hNR nonzero
  (fun _ => True) _ (fun t : R^o => (exp t : R^o)) 0 (fun _ _ => Logic.I)
  hScaled (exponential_norm_class R 0).
apply: (norm_class_domain_agreement _ hExp)=> s hs.
rewrite /real_power.
have hs' : `|s| != 0 by rewrite normr_eq0.
by rewrite (negbTE hs').
Qed.

(** Source for [kernel_profile_class_zero]: phi is continuous on
    R - {0}, Federer 5.2.9, p. 545. *)
Lemma kernel_profile_class_zero (lambda alpha beta : R) :
  norm_class_zero NR NR nonzero
    (fun s : R^o => (kernel_profile lambda alpha beta s : R^o)).
Proof.
have hConst := @norm_class_constant R R^o R^o NR NR hNR hNR nonzero
  (alpha : R^o) 0 nonzero_reals_interior.
have hSum :=
  norm_class_add hConst (norm_class_scale beta logarithm_absolute_class).
have hP := norm_class_continuous (power_absolute_class lambda).
have hQ := norm_class_continuous hSum.
exact: (@norm_class_zero_scalar_product R R^o R^o NR NR hNR nonzero _ _ hP hQ).
Qed.

(** Source for [kernel_profile_logarithm_class_zero]: psi is
    continuous on R - {0}, Federer 5.2.9, p. 545. *)
Lemma kernel_profile_logarithm_class_zero (lambda beta : R) :
  norm_class_zero NR NR nonzero
    (fun s : R^o => (beta * real_power `|s| lambda : R^o)).
Proof.
exact: (norm_class_continuous (norm_class_scale beta (power_absolute_class
  lambda))).
Qed.

(** Source for [kernel_profile_dilation]: Federer 5.2.9, p. 545:
    phi(t s) = t^lambda (phi(s) + log t psi(s)) for t > 0 and s <> 0,
    with psi(s) = beta |s|^lambda. *)
Lemma kernel_profile_dilation (lambda alpha beta t s : R) :
  0 < t -> s != 0 ->
  kernel_profile lambda alpha beta (t * s) = real_power t lambda *
    (kernel_profile lambda alpha beta s +
      log t * (beta * real_power `|s| lambda)).
Proof.
move=> ht hs.
have hs0 : 0 < `|s| by rewrite normr_gt0.
rewrite /kernel_profile normrM (gtr0_norm ht).
rewrite (real_power_product _ (ltW ht) (ltW hs0)).
rewrite (real_logarithm_product ht hs0).
ring.
Qed.

(** Source for [kernel_profile_bound]: Federer 5.2.9, p. 545, the
    summability estimate. For s <> 0 and e > 0,
      |phi(s)| <= |alpha| |s|^lambda + (|beta|/e) |s|^(lambda-e)
                  + (|beta|/e) |s|^(lambda+e),
    by |log r| <= (r^(-e) + r^e)/e. *)
Lemma kernel_profile_bound (lambda alpha beta e s : R) :
  0 < e -> s != 0 ->
  `|kernel_profile lambda alpha beta s| <=
    `|alpha| * real_power `|s| lambda +
    `|beta| / e * real_power `|s| (lambda - e) +
    `|beta| / e * real_power `|s| (lambda + e).
Proof.
move=> he hs.
have hs0 : 0 < `|s| by rewrite normr_gt0.
have hL := kernel_logarithm_two_powers_bound hs0 he.
have hP := real_power_nonnegative `|s| lambda.
have hAdd p q : real_power `|s| (p + q) = real_power `|s| p * real_power `|s| q.
  exact: real_power_add_exponents_positive.
rewrite /kernel_profile normrM (ger0_norm hP) (hAdd lambda (- e)).
rewrite (hAdd lambda e).
have hTri : `|alpha + beta * log `|s| | <= `|alpha| + `|beta| * `|log `|s| |.
  by apply: le_trans (ler_normD _ _) _; rewrite normrM.
have hB : `|beta| * `|log `|s| | <=
    `|beta| * ((real_power `|s| (- e) + real_power `|s| e) / e).
  by apply: ler_wpM2l.
have hC := ler_wpM2l hP (le_trans hTri (lerD (lexx _) hB)).
apply: le_trans hC _.
rewrite le_eqVlt; apply/orP; left; apply/eqP.
have he0 : e != 0 by rewrite gt_eqF.
field.
exact: he0.
Qed.
End KernelProfile.

Section CoordinateNull.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Variable j : 'I_m.

(** Source for [sphere_coordinate_functional]: the coordinate
    functional w |-> w_j, a linear map R^m -> R (Federer 1.1.1). *)
Definition sphere_coordinate_functional (w : X) : R^o := w j.

(** Source for [sphere_coordinate_functional_linear]: linearity of
    the coordinate functional, supporting Federer 5.2.9, p. 545. *)
Lemma sphere_coordinate_functional_linear :
  linear sphere_coordinate_functional.
Proof. by move=> a v w; rewrite /sphere_coordinate_functional !ffunE. Qed.
HB.instance Definition _ := GRing.isLinear.Build R X R^o *:%R
  sphere_coordinate_functional sphere_coordinate_functional_linear.

(** Source for [sphere_coordinate_homogeneous]: the coordinate
    functional is a homogeneous polynomial of degree 1, Federer
    1.10.4, p. 46. *)
Lemma sphere_coordinate_homogeneous :
  @is_homogeneous_polynomial R X R^o 1 sphere_coordinate_functional.
Proof.
pose f : {linear X -> R^o} := sphere_coordinate_functional.
pose h : Hom (symmetric_power X 1) R^o :=
  hom_comp (hom_of_linear f) (hom_of_linear (symmetric_first_inverse X)).
exists (hom_to_sform h)=> x.
rewrite sform_polynomial_diagonal_value.
have h1 : (1`!%:R : R) = 1 by rewrite /= mulr1n.
rewrite h1 invr1 scale1r hom_to_sformE /h hom_compE !hom_of_linearE.
congr (f _).
change (x = symmetric_degree_one X
  (component_val (symmetric_tuple_component [tuple x | _ < 1]))).
rewrite symmetric_tuple_componentE symmetric_degree_one_word.
have he : enum 'I_1 = [:: ord0].
  by apply: (inj_map val_inj); rewrite val_enum_ord.
by rewrite /= he.
Qed.

(** Source for [sphere_coordinate_zero_null]: Federer 5.2.9,
    p. 545: H^(m-1)(S^(m-1) /\ {w : w_j = 0}) = 0. *)
Lemma sphere_coordinate_zero_null :
  H [set w : X | w j = 0 /\ N w = 1] = 0%:E.
Proof.
have hPoly : is_polynomial_function (sphere_coordinate_functional : X -> R^o).
  exact: (polynomial_linear (sphere_coordinate_functional : {linear X -> R^o})).
pose P := @PolynomialMap R X R^o _ (introT (asboolP _) hPoly).
have hHom : @is_homogeneous_polynomial R X R^o 1 P.
  exact: sphere_coordinate_homogeneous.
have hNonzero : exists v, P v <> 0.
  exists (@coordinate_basis R m j).
  change ((@coordinate_basis R m j) j <> 0).
  by rewrite /coordinate_basis ffunE eqxx; apply/eqP; exact: oner_neq0.
exact: (@euclidean_homogeneous_polynomial_unit_sphere_null R m 1 P hHom
  hNonzero).
Qed.
End CoordinateNull.
