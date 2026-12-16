(** Isakov (1987), proof of Theorem 1, pp. 282–283. The
    coefficient of a multiindex of degree i in the rescaled
    polynomial difference is its divided Taylor coefficient
    at the first centre multiplied by the separation to power i. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates EuclideanCoordinateTopology Hom HomogeneousHom SymmetricForms SymmetricFormExtension
  SymmetricMultiIndices SymmetricIndexBounds SymmetricDividedMonomials HomogeneousPolynomialFunctions
  PolynomialFunctions PolynomialRepresentations PolynomialCoordinates PolynomialTaylor PolynomialTaylorExactExpansion.
From Isakov1987 Require Import ApproximateJet PolynomialSampling JetIndexBounds TwoCentreNormalisation
  DividedCoefficientBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalisedJetCoefficients.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation M := (symmetric_multi_index n).
Local Notation e := (@coordinate_basis R n).
Local Notation degree := (@symmetric_multi_degree n).
Local Notation index_set := (@isakov_lemma_1_degree_indices n r).
Local Notation A := {ffun 'I_n -> 'I_r.+1}.
Local Notation count := (#|index_set|).
Local Notation alpha j := (@isakov_1_multi_index n r (@enum_val [the finType of A] index_set j)).
Local Notation value := (@isakov_lemma_1_polynomial_value R n r).
Variables (P Q : PolynomialFunction E Y) (x y : X).
Local Notation d := (N (y-x)).
Local Notation norm_position := (@isakov_1_normalise R n x y).
Local Notation D i := (polynomial_taylor_coefficient P i x-polynomial_taylor_coefficient Q i x).
Local Notation divided a := (sform_homogeneous (D (degree a)) (symmetric_divided_monomial e a)).

Definition isakov_1_rescaled_polynomial_coefficients (p : 'I_m) : R_n R count :=
  [ffun j => d^+(degree (alpha j)) * (divided (alpha j)) p].
Local Notation c := isakov_1_rescaled_polynomial_coefficients.

Lemma isakov_1_rescaled_polynomial_coefficient_value p j :
  c p j = d^+(degree (alpha j)) * (divided (alpha j)) p.
Proof. by rewrite /c ffunE. Qed.

Theorem isakov_1_rescaled_polynomial_evaluation :
  0 < d -> (polynomial_degree P <= r)%N -> (polynomial_degree Q <= r)%N ->
  forall p z, value (c p) (norm_position z) = (P z-Q z) p.
Proof.
move=> d0 degree_P degree_Q p z.
pose w := norm_position z.
have shift : x+d*:w = z.
  by rewrite /w /isakov_1_normalise scalerA mulfV ?gt_eqF // scale1r addrC subrK.
have scale i (f : S_m E Y i) : sform_polynomial_value f (d*:w) = d^+i *: sform_polynomial_value f w.
  exact: sform_polynomial_scale_argument.
rewrite -[in RHS]shift
  (@polynomial_taylor_formula_any_higher_order R (@pchar_num R) E Y P r x (d*:w) degree_P)
  (@polynomial_taylor_formula_any_higher_order R (@pchar_num R) E Y Q r x (d*:w) degree_Q).
rewrite -sumrB.
have term i : sform_polynomial_value (polynomial_taylor_coefficient P i x) (d*:w)-
    sform_polynomial_value (polynomial_taylor_coefficient Q i x) (d*:w) = sform_polynomial_value (D i) (d*:w).
  have linear_difference := zmod_morphism_linear (@sform_polynomial_linear R E Y i)
    (polynomial_taylor_coefficient P i x) (polynomial_taylor_coefficient Q i x).
  exact: (esym (congr1 (fun g : E -> Y => g (d*:w)) linear_difference)).
under eq_bigr do rewrite term scale.
rewrite sum_ffunE /value.
have term_value (b : A) :
    d^+(degree (@isakov_1_multi_index n r b)) * (divided (@isakov_1_multi_index n r b)) p *
      \prod_(j < n) w j ^+ b j =
    d^+(degree (@isakov_1_multi_index n r b)) *
      (symmetric_scalar_monomial w (@isakov_1_multi_index n r b) *:
        divided (@isakov_1_multi_index n r b)) p.
  have monomial : symmetric_scalar_monomial w (@isakov_1_multi_index n r b) =
      \prod_(j < n) w j ^+ b j.
    rewrite /symmetric_scalar_monomial; apply: eq_bigr=> j _.
    by rewrite /isakov_1_multi_index !ffunE.
  rewrite monomial ffunE.
  by rewrite -mulrA (mulrC ((divided (@isakov_1_multi_index n r b)) p)).
transitivity (\sum_(b : A | index_set b) d^+(degree (@isakov_1_multi_index n r b)) *
  (symmetric_scalar_monomial w (@isakov_1_multi_index n r b) *: divided (@isakov_1_multi_index n r b)) p).
- pose coefficient_term (b : A) := d^+(degree (@isakov_1_multi_index n r b)) *
    (symmetric_scalar_monomial w (@isakov_1_multi_index n r b) *: divided (@isakov_1_multi_index n r b)) p.
  rewrite (big_enum_val (A := index_set) coefficient_term); apply: eq_bigr=> j _.
  by rewrite isakov_1_rescaled_polynomial_coefficient_value; exact: term_value.
- pose coefficient_term (a : M) := d^+(degree a)*(symmetric_scalar_monomial w a *: divided a) p.
  rewrite (@isakov_1_sum_by_degree n r R coefficient_term).
  apply: eq_bigr=> i _.
  have evaluated : sform_polynomial_value (D i) w =
      \sum_(a : symmetric_indices n i) symmetric_scalar_monomial w (symmetric_indices_unbound a) *:
        sform_homogeneous (D i) (symmetric_divided_monomial e (symmetric_indices_unbound a)).
    by rewrite -{1}(euclidean_coordinate_expansion w) (homogeneous_polynomial_coordinates (@pchar_num R)).
  rewrite evaluated ffunE sum_ffunE scaler_sumr; apply: eq_bigr=> a _.
  by rewrite /coefficient_term symmetric_indices_unbound_degree.
Qed.

Lemma isakov_1_divided_coefficient_after_rescaling (i : nat) (b : R) :
  0 < d -> (i <= r)%N -> (forall p j, `|c p j| <= b) ->
  forall a : symmetric_indices n i,
    inner_norm (@euclidean_inner_productP R m)
      (sform_homogeneous (D i) (symmetric_divided_monomial e (symmetric_indices_unbound a))) <=
    m%:R * (b/d^+i).
Proof.
move=> d0 degree_i bound a.
pose a0 := symmetric_indices_unbound a.
have a0_degree : degree a0 = i := symmetric_indices_unbound_degree a.
pose a' := @isakov_1_bound_index n r a0 (ltac:(by rewrite a0_degree)).
have in_range : a' \in index_set.
  change (is_true ((@isakov_lemma_1_degree_indices n r) a')).
  by rewrite isakov_1_degree_indicesE isakov_1_bound_indexK a0_degree.
pose j := enum_rank_in in_range a'.
have index_j : alpha j = a0.
  by rewrite /j (enum_rankK_in in_range) ?isakov_1_bound_indexK.
apply: isakov_1_vector_coefficient_bound=> p.
have estimate := bound p j.
have power0 : 0 < d^+i := exprn_gt0 i d0.
rewrite isakov_1_rescaled_polynomial_coefficient_value index_j /a0 symmetric_indices_unbound_degree
  normrM (ger0_norm (ltW power0)) in estimate.
by rewrite ler_pdivlMr //; move: estimate; rewrite mulrC.
Qed.

End NormalisedJetCoefficients.
