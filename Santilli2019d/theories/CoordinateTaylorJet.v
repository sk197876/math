(** Santilli (2019), proof of Theorem 2.11, p. 1022. Express the
    Taylor polynomial of Definition 2.3 as the coordinate polynomial
    of Isakov (1987), Theorem 2. The coordinate values evaluate the
    symmetric differentials on the repeated coordinate vectors. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates Hom HomogeneousHom CoefficientCoordinates LinearBasis
  EuclideanInnerProduct InnerMetric InnerNorm EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic MetricDensities MetricDensityZeroUnions RealPowerNaturalHausdorff
  SymmetricMultiIndices SymmetricIndexBounds SymmetricMonomialTuples SymmetricDividedBasis
  SymmetricDividedMonomials SymmetricForms SymmetricFormExtension SymmetricFormIsomorphism SymmetricPolynomialEvaluation
  HomogeneousPolynomialFunctions PolynomialFunctions PolynomialRepresentations PolynomialTaylor PolynomialTaylorExactExpansion
  PolynomialDiagonalNorm.
From Isakov1987 Require Import ApproximateJet PolynomialJet ApproximateLipschitzJet.
From Santilli2019d Require Import ApproximateFunctionDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateTaylorJet.
Variables (R : realType) (m l : nat).
Local Notation E := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation M := (symmetric_multi_index m).
Local Notation degree := (@symmetric_multi_degree m).
Local Notation basis := (@coordinate_basis R m).
Local Notation Poly := (PolynomialFunction E Y).

Definition santilli_taylor_coordinate (P : Poly) (x : E) (b : M) : Y :=
  polynomial_taylor_coefficient P (degree b) x
    (symmetric_monomial_tuple basis (symmetric_indices_bound
      (Sub b (introT eqP (erefl (degree b))) : symmetric_degree_indices m (degree b)))).

Local Lemma coordinate_at_degree (P : Poly) (x : E) (i : nat) (b : symmetric_degree_indices m i) :
  santilli_taylor_coordinate P x (val b) =
  polynomial_taylor_coefficient P i x (symmetric_monomial_tuple basis (symmetric_indices_bound b)).
Proof.
case: b=> b h.
have degree_b : degree b = i := eqP h.
subst i.
have same : (Sub b (introT eqP (erefl (degree b))) : symmetric_degree_indices m (degree b)) =
    Sub b h by apply: val_inj.
by rewrite /santilli_taylor_coordinate /= same.
Qed.

Lemma santilli_taylor_coordinate_tuple (P : Poly) (x : E) (i : nat) (a : symmetric_indices m i) :
  santilli_taylor_coordinate P x (symmetric_indices_unbound a) =
  polynomial_taylor_coefficient P i x (symmetric_monomial_tuple basis a).
Proof.
have value := @coordinate_at_degree P x i (symmetric_indices_forget a).
by move: value; rewrite symmetric_indices_forgetK.
Qed.

Lemma santilli_taylor_value_coordinate (P : Poly) (x : E) :
  santilli_taylor_coordinate P x (symmetric_multi_zero m) = P x.
Proof.
have at_zero := @polynomial_taylor_formula_any_higher_order R (@pchar_num R) E Y P
  (polynomial_degree P) x 0 (leqnn _).
rewrite addr0 big_ord_recl /= in at_zero.
have higher_zero :
    \sum_(i < polynomial_degree P) sform_polynomial_value (polynomial_taylor_coefficient P i.+1 x) 0 = 0.
  apply: big1=> i _.
  have scale := @sform_polynomial_scale_argument R E Y i.+1 (polynomial_taylor_coefficient P i.+1 x) 0 0.
  by move: scale; rewrite scale0r expr0n scale0r.
rewrite higher_zero addr0 sform_polynomial_diagonal_value /= invr1 scale1r in at_zero.
have compare (b : symmetric_degree_indices m 0) :
    symmetric_monomial_tuple basis (symmetric_indices_bound b) = [tuple (0:E) | i < 0].
  by apply: eq_from_tnth=> i; case: i.
have equal := @coordinate_at_degree P x 0
  (Sub (symmetric_multi_zero m) (introT eqP (symmetric_multi_degree_zero m))).
rewrite compare in equal.
exact: etrans equal (esym at_zero).
Qed.

Lemma santilli_taylor_coordinate_form (P : Poly) (x : E) (i : nat) (f : M -> E -> Y) :
  (forall a : symmetric_indices m i, f (symmetric_indices_unbound a) x =
    santilli_taylor_coordinate P x (symmetric_indices_unbound a)) ->
  @isakov_1_coefficient_form R m l f x i = polynomial_taylor_coefficient P i x.
Proof.
move=> agrees.
apply: (can_inj (@sform_to_homK R E Y i)); apply: hom_ext=> z.
pose divided_basis := symmetric_divided_basis (@pchar_num R) (@coordinate_basisP R m) i.
apply: (basis_linear_ext divided_basis
  (hom_as_linear (sform_to_hom (@isakov_1_coefficient_form R m l f x i)))
  (hom_as_linear (sform_to_hom (polynomial_taylor_coefficient P i x)))) z=> a.
rewrite !hom_as_linearE !sform_to_homE -!sform_homogeneousE symmetric_divided_basis_vectorE.
rewrite /symmetric_divided_monomial -!(hom_as_linearE (sform_homogeneous _)) !linearZ !hom_as_linearE.
rewrite !symmetric_monomial_form_value (isakov_1_coefficient_form_tuple f) agrees.
by rewrite santilli_taylor_coordinate_tuple.
Qed.

Theorem santilli_2_11_coordinate_taylor_polynomial (P : Poly) (x y : E) (r : nat) (f : M -> E -> Y) :
  (polynomial_degree P <= r)%N ->
  (forall a, (degree a <= r)%N -> f a x = santilli_taylor_coordinate P x a) ->
  @isakov_1_taylor_polynomial R m l r f (symmetric_multi_zero m) x y = P y.
Proof.
move=> degree_P coefficients.
rewrite -isakov_1_jet_polynomial_value.
have reconstruct : y = x+(y-x) by rewrite addrC subrK.
rewrite reconstruct
  (@polynomial_taylor_formula_any_higher_order R (@pchar_num R) E Y
    (@isakov_1_jet_polynomial R m l r f x) r x (y-x) (@isakov_1_jet_polynomial_degree R m l r f x))
  (@polynomial_taylor_formula_any_higher_order R (@pchar_num R) E Y P r x (y-x) degree_P).
apply: eq_bigr=> i _; rewrite isakov_1_jet_polynomial_at_centre.
suffices -> : @isakov_1_coefficient_form R m l f x i = polynomial_taylor_coefficient P i x by [].
apply: santilli_taylor_coordinate_form=> a; apply: coefficients.
by rewrite symmetric_indices_unbound_degree; exact: leq_ord i.
Qed.

End CoordinateTaylorJet.

Section LinearRemainderJet.
Variables (R : realType) (m l r : nat).
Local Notation E := (R_n R m).
Local Notation F := (R_n R l).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R l)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation zero := (symmetric_multi_zero m).
Local Notation index := (symmetric_multi_index m).
Variables (A : set X) (f : X -> Y) (P : X -> PolynomialFunction E F) (jet : index -> X -> Y).

Theorem santilli_2_11_isakov_linear_jet :
  (forall x, A x -> jet zero x = f x) ->
  (forall b, (symmetric_multi_degree b <= r)%N ->
    is_measure_measurable_function (measure_restrict L A) (partial_function_total (jet b))) ->
  measure_almost_everywhere_on L A [set x |
    @santilli_2_3_polynomial_candidate R m l A f x r 1 (P x) /\
    forall b, (symmetric_multi_degree b <= r)%N -> jet b x = santilli_taylor_coordinate (P x) x b] ->
  @isakov_1987_approximate_linear_remainder_jet R m l r A jet.
Proof.
move=> value measurable ready; split; first exact: measurable.
apply: (measure_null_subset LM _ ready)=> x [Ax fails]; split=> //.
move=> [[degree_P [_ [_ remainder]]] coordinates]; apply: fails.
have [b error] := remainder ltr01.
pose c := Num.max 1 b.
have c0 : 0 < c by rewrite /c lt_max ltr01.
have le_b : b <= c by rewrite /c le_max lexx orbT.
exists c; split=> //.
apply: (@metric_restricted_density_zero_subset R X m L _ _ x LM _ error).
move=> y [[Ay different] above]; split; first by split.
have polynomial := @santilli_2_11_coordinate_taylor_polynomial R m l (P x) x y r jet degree_P coordinates.
have power_E : (r%:R+1:R) = r.+1%:R by rewrite -addn1 natrD.
rewrite /mkset power_E real_power_natural_exponent ?inner_norm_nonnegative //.
apply: le_lt_trans le_b _.
by move: above; rewrite /mkset (value y Ay) polynomial.
Qed.

(** Santilli (2019), proof of Theorem 2.12 for alpha = 0, p. 1022.
    The integer remainder is the order-r small-error condition of
    Isakov (1987), Theorem 1. *)
Theorem santilli_2_12_isakov_integer_jet :
  (forall x, A x -> jet zero x = f x) ->
  (forall b, (symmetric_multi_degree b <= r)%N ->
    is_measure_measurable_function (measure_restrict L A) (partial_function_total (jet b))) ->
  measure_almost_everywhere_on L A [set x |
    @santilli_2_3_polynomial_candidate R m l A f x r 0 (P x) /\
    forall b, (symmetric_multi_degree b <= r)%N -> jet b x = santilli_taylor_coordinate (P x) x b] ->
  @isakov_1_jet_approximately_differentiable R m l r A jet.
Proof.
move=> value measurable ready; split; first exact: measurable.
apply: (measure_null_subset LM _ ready)=> x [Ax fails]; split; first exact: Ax.
move=> [[degree_P [_ [remainder _]]] coordinates]; apply: fails.
move=> epsilon epsilon0.
apply: (@metric_restricted_density_zero_subset R X m L _ _ x LM _ (remainder erefl epsilon epsilon0)).
move=> y [[Ay different] above]; split; first exact: (conj Ay different).
have polynomial := @santilli_2_11_coordinate_taylor_polynomial R m l (P x) x y r jet degree_P coordinates.
by move: above; rewrite /mkset (value y Ay) polynomial.
Qed.

End LinearRemainderJet.
