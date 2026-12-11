(** Federer (1969), 4.5.8, pp. 481-482: the coefficient
    <e_1 ^ ... ^ e_n, phi(y)> of a test form phi in D^n(R^n).  For
    S in D_n(R^{n+1}) one has Y_{n+1} ^ p^# phi =
    (f_phi o p) DY_1 ^ ... ^ DY_n ^ Y_{n+1} with
    f_phi(y) = <e_1 ^ ... ^ e_n, phi(y)>, so that
    S(Y_{n+1} ^ p^# phi) is the value of the 0-current
    S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1} at f_phi o p (p. 482,
    last display).  This file defines f_phi and proves the bound
    |f_phi(y)| <= ||phi(y)|| (1.8.1 and the mass of e_1 ^ ... ^ e_n),
    linearity in phi and continuity.  Supporting file. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws RealMetricBackground
  RealFunctionalNormUP ContinuousRealFunctional ContinuousDualUP
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness FiniteCoordinates
  ExteriorGrading FiniteExteriorPowers AlternatingForms MultivectorDualSealed
  CurrentCoefficientNorms CurrentMultivectorDual EuclideanTopCurrentMass
  ContinuousVectorFamily CompactSupportFunctionUP
  CompactContinuousVectorFields SmoothTestEvaluation
  DistributionVariationDomain DistributionSubspaceTestValues CurrentSpaces.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopCoefficient.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation A := (A_m Z R^o n).
Local Notation NA := (@current_form_comass R h2 n n).
Local Notation hNA := (@current_form_comass_real_norm R h2 n n).
Local Notation ed := (@MultivectorDual.evaluation R Z n).
Local Notation hDual := (@current_multivector_continuous_dual R h2 n n).

(** Source for [normal_top_base_interior]: R^n is open, so every point
    of R^n is interior to R^n; the domain of D^n(R^n) in Federer 4.5.8,
    p. 481 (4.1.1, p. 344).  Supporting lemma. *)
Lemma normal_top_base_interior (y : Z) : setT y ->
  norm_domain_interior NZ setT y.
Proof. by move=> _; exact: norm_full_domain_interior. Qed.

Local Notation hV := normal_top_base_interior.
Local Notation E := (@current_smooth_space R h2 n setT hV n).
Local Notation ev := (@current_smooth_value R h2 n setT hV n).
Local Notation hE := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation dvalues :=
  (@distribution_domain_values R ZT setT A DT (smooth_test_values_hom hE)).

(** Source for [normal_top_unit_vector]: the n-vector e_1 ^ ... ^ e_n of
    R^n in the last display of Federer 4.5.8, p. 482.  Definition. *)
Definition normal_top_unit_vector : exterior_power Z n :=
  e_lambda (@coordinate_basis R n) (ord_tuple n).

(** Source for [normal_top_point]: a point y of R^n as a point of the
    domain R^n of D^n(R^n), Federer 4.5.8, p. 481.  Definition. *)
Definition normal_top_point (y : Z) : VT := exist _ y (in_setT y).

(** Source for [normal_top_coefficient]: the coefficient
    f_phi(y) = <e_1 ^ ... ^ e_n, phi(x)> in the last display of
    Federer 4.5.8, p. 482.  Definition. *)
Definition normal_top_coefficient (phi : DT) (y : Z) : R :=
  ed normal_top_unit_vector (dvalues phi (normal_top_point y)).

(** Source for [normal_top_coefficient_bound]:
    |<e_1 ^ ... ^ e_n, phi(y)>| <= ||phi(y)||, since
    ||e_1 ^ ... ^ e_n|| = 1, Federer 1.8.1, p. 38, and 4.1.7, p. 358;
    used for the bound of T in 4.5.8, p. 482.  Supplied proof detail. *)
Lemma normal_top_coefficient_bound (phi : DT) y :
  `|normal_top_coefficient phi y| <= NA (dvalues phi (normal_top_point y)).
Proof.
have hb := real_functional_norm_bound
  (continuous_dual_norm_laws hDual normal_top_unit_vector)
  (dvalues phi (normal_top_point y)).
rewrite hom_as_linearE /normal_top_unit_vector in hb.
by rewrite euclidean_top_current_vector_mass_one mul1r in hb.
Qed.

(** Source for [normal_top_coefficient_linear]: f_phi depends linearly
    on phi, Federer 4.5.8, p. 482 (T is linear).  Supporting lemma. *)
Lemma normal_top_coefficient_linear (a : R) (phi psi : DT) y :
  normal_top_coefficient (a *: phi + psi) y =
  a * normal_top_coefficient phi y + normal_top_coefficient psi y.
Proof. by rewrite /normal_top_coefficient linearP /= linearP. Qed.

(** Source for [normal_top_point_continuous]: the inclusion of R^n
    into the relative topology of its subset R^n is continuous,
    Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_point_continuous : continuous (normal_top_point : ZT -> VT).
Proof.
apply: (@continuous_comp_initial VT ZT ZT set_val normal_top_point).
by move=> y; exact: cvg_id.
Qed.

(** Source for [normal_top_coefficient_continuous]: f_phi is
    continuous, Federer 4.5.8, p. 482 (phi is of class infinity and
    evaluation at e_1 ^ ... ^ e_n is continuous, 4.1.1, p. 344).
    Supporting lemma. *)
Lemma normal_top_coefficient_continuous (phi : DT) :
  continuous (normal_top_coefficient phi : ZT -> real_line_metric R).
Proof.
have hField := @smooth_test_original_continuous_field R Z A NZ NA hNZ hNA
  setT E ev hE phi.
move=> y.
have h1 := @normal_top_point_continuous y.
have h3 := continuous_comp h1 (hField.1 (normal_top_point y)).
have h4 := @continuous_dual_continuous _ _ _ _ _ _ _ hDual
  normal_top_unit_vector (dvalues phi (normal_top_point y)).
exact: (continuous_comp h3 h4).
Qed.

(** Source for [normal_top_coefficient_support]: f_phi vanishes off the
    support of ||phi||, Federer 4.5.8, p. 482 (spt phi, 4.1.1, p. 344).
    Supporting lemma. *)
Lemma normal_top_coefficient_support (phi : DT) y :
  ~ real_function_support (fun v : VT => NA (dvalues phi v))
    (normal_top_point y) -> normal_top_coefficient phi y = 0.
Proof.
move=> hy; rewrite /normal_top_coefficient.
by rewrite (compact_continuous_vector_zero_off_norm_support hNA hy) linear0.
Qed.

End NormalTopCoefficient.
