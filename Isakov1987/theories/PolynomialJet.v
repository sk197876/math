(** Isakov (1987), §1. Represent the Taylor polynomial of a
    finite jet by the symmetric forms of Federer 1.10.1–1.10.4.
    The value of each form on the corresponding repeated basis
    tuple is the original jet coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric FiniteCoordinates
  EuclideanCoordinateTopology Hom HomogeneousHom BoundedHom Graded GradedComponents GradedDegree CoefficientCoordinates FiniteDualDimension
  SymmetricAlgebra SymmetricGrading SymmetricForms SymmetricFormExtension SymmetricFormIsomorphism
  SymmetricFormSum SymmetricMultiIndices SymmetricIndexBounds SymmetricDividedBasis SymmetricDividedMonomials
  SymmetricMonomials SymmetricMonomialTuples HomogeneousPolynomialFunctions SymmetricPolynomialEvaluation PolynomialCoordinates
  SymmetricPolynomialInjectivity
  PolynomialFunctions PolynomialRepresentations PolynomialTaylor PolynomialTaylorTransform PolynomialTaylorExactExpansion.
From Isakov1987 Require Import ApproximateJet PolynomialSampling JetIndexBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PolynomialJet.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation M := (symmetric_multi_index n).
Local Notation degree := (@symmetric_multi_degree n).
Local Notation zero_index := (symmetric_multi_zero n).
Local Notation e := (@coordinate_basis R n).
Local Notation factorial a := ((symmetric_multi_factorial a)%:R : R).
Local Notation unbound a := (symmetric_indices_unbound a).
Local Notation form_space i := (S_m E Y i).
Local Notation G := (S_star_grading E Y).
Local Notation divided i a := (@symmetric_divided_basis_vector R E n e i a).
Local Notation basis i := (symmetric_divided_basis (@pchar_num R) (@coordinate_basisP R n) i).
Variable f : M -> E -> Y.

Definition isakov_1_coefficient_form (x : E) (i : nat) : form_space i :=
  hom_to_sform (\sum_(a : symmetric_indices n i)
    hom_with_coefficient ((factorial (unbound a))^-1 *: f (unbound a) x) (dual_basis (basis i) a)).
Local Notation J := isakov_1_coefficient_form.

Lemma isakov_1_coefficient_form_divided (x : E) (i : nat) (a : symmetric_indices n i) :
  sform_homogeneous (J x i) (symmetric_divided_monomial e (unbound a)) =
    (factorial (unbound a))^-1 *: f (unbound a) x.
Proof.
rewrite -(@symmetric_divided_basis_vectorE R E n e i a) sform_homogeneousE -sform_to_homE.
rewrite /J hom_to_sformK hom_sum_coefficientsE (bigD1 a) //.
have at_a : hom_with_coefficient ((factorial (unbound a))^-1 *: f (unbound a) x)
    (dual_basis (basis i) a) (divided i a) = (factorial (unbound a))^-1 *: f (unbound a) x.
  by rewrite hom_with_coefficientE dual_basisE eqxx scale1r.
rewrite at_a.
have vanishing : (\sum_(b : symmetric_indices n i | b != a)
      hom_with_coefficient ((factorial (unbound b))^-1 *: f (unbound b) x) (dual_basis (basis i) b) (divided i a)) = 0.
  by apply: big1=> b other; rewrite hom_with_coefficientE dual_basisE eq_sym (negbTE other) scale0r.
rewrite vanishing.
change ((factorial (unbound a))^-1 *: f (unbound a) x + (0:Y) =
  (factorial (unbound a))^-1 *: f (unbound a) x).
exact: addr0.
Qed.

Lemma isakov_1_coefficient_form_tuple (x : E) (i : nat) (a : symmetric_indices n i) :
  J x i (symmetric_monomial_tuple e a) = f (unbound a) x.
Proof.
have factor := @symmetric_multi_factorial_nonzero R (@pchar_num R) n (unbound a).
have value := isakov_1_coefficient_form_divided x a.
rewrite /symmetric_divided_monomial -(hom_as_linearE (sform_homogeneous (J x i))) linearZ in value.
change ((factorial (unbound a))^-1 *:
    sform_homogeneous (J x i) (symmetric_monomial e (unbound a)) =
    (factorial (unbound a))^-1 *: f (unbound a) x) in value.
rewrite symmetric_monomial_form_value in value.
have unscale u : factorial (unbound a) *: ((factorial (unbound a))^-1 *: u) = (u:Y).
  by rewrite scalerA mulfV // scale1r.
by move: (congr1 (fun u : Y => factorial (unbound a) *: u) value); rewrite !unscale.
Qed.

Definition isakov_1_jet_forms (x : E) : S_star E Y := \sum_(i : 'I_r.+1) sform_include (J x i).
Local Notation forms := isakov_1_jet_forms.

Lemma isakov_1_jet_forms_bound x : grade_bounded G (forms x) r.+1.
Proof. exact: sform_finite_sum_bound. Qed.

Lemma isakov_1_jet_forms_component x (i : 'I_r.+1) : sform_component i (forms x) = J x i.
Proof. exact: (@sform_finite_sum_component R E Y r.+1 (J x) (val i) (ltn_ord i)). Qed.

Definition isakov_1_jet_polynomial (x : E) : PolynomialFunction E Y :=
  polynomial_from_forms (symmetric_taylor_transform (forms x) (-x)).
Local Notation P := isakov_1_jet_polynomial.

Lemma isakov_1_jet_polynomial_degree x : (polynomial_degree (P x) <= r)%N.
Proof.
rewrite /P (polynomial_degree_from_forms (@pchar_num R)).
exact: (graded_degree_le_of_bound (symmetric_taylor_transform_bound (@pchar_num R) _ (isakov_1_jet_forms_bound x))).
Qed.

Lemma isakov_1_jet_polynomial_value (x y : E) :
  P x y = @isakov_1_taylor_polynomial R n m r f zero_index x y.
Proof.
rewrite /P polynomial_from_formsE (symmetric_taylor_transform_value (@pchar_num R)) addrC.
rewrite (symmetric_polynomial_value_bound _ (isakov_1_jet_forms_bound x)).
have shifted (a : M) : isakov_1_shift_index zero_index a = a.
  by apply/ffunP=> j; rewrite /isakov_1_shift_index /zero_index !ffunE add0n.
rewrite /isakov_1_taylor_polynomial symmetric_multi_degree_zero ?add0n.
transitivity (\sum_(i : 'I_r.+1) \sum_(a : symmetric_indices n i)
  (symmetric_scalar_monomial (y-x) (unbound a)/factorial (unbound a)) *: f (unbound a) x).
- apply: eq_bigr=> i _; rewrite isakov_1_jet_forms_component.
  rewrite -{1}(euclidean_coordinate_expansion (y-x)) (homogeneous_polynomial_coordinates (@pchar_num R)).
  by apply: eq_bigr=> a _; rewrite isakov_1_coefficient_form_divided scalerA.
- pose term (a : M) := (symmetric_scalar_monomial (y-x) a/factorial a) *: f a x.
  rewrite -(@isakov_1_sum_by_degree n r Y term).
  apply: eq_big=> a; first by rewrite isakov_1_degree_indicesE.
  move=> _; rewrite /term shifted.
  have scalar_equal : symmetric_scalar_monomial (y-x) (isakov_1_multi_index a) =
      \prod_(j < n) (y-x) j ^+ val (a j).
    rewrite /symmetric_scalar_monomial.
    by apply: eq_bigr=> j _; rewrite /isakov_1_multi_index !ffunE.
  by rewrite scalar_equal.
Qed.

Lemma isakov_1_jet_polynomial_at_centre (x : E) (i : 'I_r.+1) :
  polynomial_taylor_coefficient (P x) i x = J x i.
Proof.
rewrite /polynomial_taylor_coefficient /P (polynomial_from_formsK (@pchar_num R))
  (symmetric_taylor_transform_add (@pchar_num R)) addNr.
have equal : symmetric_taylor_transform (forms x) 0 = forms x.
  apply: (symmetric_polynomial_injective (@pchar_num R)); apply: funext=> y.
  by rewrite (symmetric_taylor_transform_value (@pchar_num R)) add0r.
by rewrite equal isakov_1_jet_forms_component.
Qed.

End PolynomialJet.
