(** Santilli (2019), Definition 2.3 and the proof of Theorem 2.12.
    Removing the highest homogeneous term of an approximate Taylor
    polynomial gives the lower-order approximation with exponent one.
    The removed term is bounded by the corresponding homogeneous power
    of the distance to the centre. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  EuclideanLebesgueDimensions HomogeneousPolynomialFunctions PolynomialDiagonalNorm
  PolynomialFunctions PolynomialRepresentations PolynomialTaylor PolynomialTaylorExactExpansion
  PolynomialTaylorTransform SymmetricPolynomialEvaluation SymmetricPolynomialInjectivity SymmetricFormSum GradedDegree BoundedHom
  FiniteCoordinates SymmetricFormInner SymmetricFormHilbertBounds RealPowerNaturalHausdorff
  MetricDensityZero MetricDensityZeroUnions.
From Santilli2019d Require Import ApproximateFunctionDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateTaylorTruncation.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation X := (inner_metric_space (IP m)).
Local Notation N d := (inner_norm (IP d)).
Local Notation Poly := (PolynomialFunction E Y).

Theorem santilli_2_12_truncated_taylor_coefficients (P : Poly) (k : nat) (a : X) :
  (polynomial_degree P <= k.+1)%N ->
  exists Q : Poly, (polynomial_degree Q <= k)%N /\ Q a = P a /\
    (forall i, (i <= k)%N -> polynomial_taylor_coefficient Q i a = polynomial_taylor_coefficient P i a) /\
    exists C : R, 0 <= C /\ forall x : X, N l (P x-Q x) <= C * (N m (x-a))^+k.+1.
Proof.
move=> degree_P.
pose phi i := polynomial_taylor_coefficient P i a.
pose F := \sum_(i < k.+1) sform_include (phi i).
pose Q := polynomial_from_forms (symmetric_taylor_transform F (-a)).
have degree_Q : (polynomial_degree Q <= k)%N.
  rewrite /Q (polynomial_degree_from_forms (@pchar_num R)).
  apply: graded_degree_le_of_bound.
  have bounded := @sform_finite_sum_bound R E Y k.+1 phi.
  exact (@symmetric_taylor_transform_bound R E Y (@pchar_num R) F k.+1 (-a) bounded).
have coefficients i : (i <= k)%N -> polynomial_taylor_coefficient Q i a = phi i.
  move=> ik.
  rewrite /polynomial_taylor_coefficient /Q (polynomial_from_formsK (@pchar_num R))
    (symmetric_taylor_transform_add (@pchar_num R)) addNr.
  have zero_shift : symmetric_taylor_transform F 0 = F.
    apply: (symmetric_polynomial_injective (@pchar_num R)); apply: funext=> y.
    by rewrite (symmetric_taylor_transform_value (@pchar_num R)) add0r.
  rewrite zero_shift.
  exact: (@sform_finite_sum_component R E Y k.+1 phi i (leq_ltn_trans ik (ltnSn k))).
have value_Q (x : X) : Q x = \sum_(i < k.+1) sform_polynomial_value (phi i) (x-a).
  change (symmetric_polynomial_value (symmetric_taylor_transform F (-a)) x =
    \sum_(i < k.+1) sform_polynomial_value (phi i) (x-a)).
  rewrite (symmetric_taylor_transform_value (@pchar_num R)) addrC /F symmetric_polynomial_value_sum.
  by under eq_bigr do rewrite symmetric_polynomial_value_include.
have remainder (x : X) : P x = Q x + sform_polynomial_value (phi k.+1) (x-a).
  have original := polynomial_taylor_formula_any_higher_order (@pchar_num R) a (x-a) degree_P.
  by move: original; rewrite addrC subrK big_ord_recr /= -(value_Q x).
pose D := symmetric_form_norm (IP m) (IP l) (@coordinate_basisP R m) k.+1 (phi k.+1).
pose C := (Num.sqrt ((k.+1`!)%:R : R))^-1 * D.
have C0 : 0 <= C by rewrite /C /D mulr_ge0 ?invr_ge0 ?sqrtr_ge0 //; exact: inner_norm_nonnegative.
have bound (x : X) : N l (P x-Q x) <= C * (N m (x-a))^+k.+1.
  rewrite {1}(remainder x) addrAC subrr add0r /C [(_ * D) * _]mulrAC.
  exact: (symmetric_form_polynomial_hilbert_bound (IP m) (IP l) (@coordinate_basisP R m) (phi k.+1) (x-a)).
exists Q; split; first exact: degree_Q.
split.
- have h := bound a.
  rewrite subrr inner_norm0 expr0n mulr0 in h.
  have zero : N l (P a-Q a) = 0.
    apply/le_anti/andP; split; first exact: h.
    exact: inner_norm_nonnegative.
  by apply/eqP; rewrite eq_sym -subr_eq0 -(@inner_norm_eq0 R Y _ (IP l) (P a-Q a)) zero.
- split; first exact: coefficients.
  by exists C.
Qed.

Corollary santilli_2_12_truncated_taylor_polynomial (P : Poly) (k : nat) (a : X) :
  (polynomial_degree P <= k.+1)%N ->
  exists Q : Poly, (polynomial_degree Q <= k)%N /\ Q a = P a /\
    exists C : R, 0 <= C /\ forall x : X, N l (P x-Q x) <= C * (N m (x-a))^+k.+1.
Proof.
move=> degree_P.
have [Q [degree_Q [value_Q [_ error]]]] := santilli_2_12_truncated_taylor_coefficients a degree_P.
by exists Q; split=> //; split.
Qed.

Theorem santilli_2_12_approximate_polynomial_truncation (A : set X)
    (f : E -> Y) (a : X) (k : nat) (P : Poly) :
  @santilli_2_3_polynomial_candidate R m l A f a k.+1 0 P ->
  exists Q : Poly, @santilli_2_3_polynomial_candidate R m l A f a k 1 Q /\
    forall i, (i <= k)%N -> polynomial_taylor_coefficient Q i a = polynomial_taylor_coefficient P i a.
Proof.
move=> [degree_P [value_P [error_P _]]].
have [Q [degree_Q [value_Q [coefficients [C [C0 bound]]]]]] :=
  santilli_2_12_truncated_taylor_coefficients a degree_P.
exists Q; split; last exact: coefficients.
split=> //; split.
  by move=> Aa; rewrite value_Q value_P.
split; first by move=> equality; have different := @oner_eq0 R; rewrite equality eqxx in different.
move=> _; exists (1+C).
apply: (@metric_restricted_density_zero_subset R X m (@euclidean_lebesgue_measure R m) _ _ a
  (@euclidean_lebesgue_is_measure R m) _ (error_P erefl 1 (@ltr01 R))).
move=> x [[Ax not_a] above]; split=> //.
change (is_true ((1:R) < N l (f x-P x)/(N m (x-a))^+k.+1)).
case: (ltP (1:R) (N l (f x-P x)/(N m (x-a))^+k.+1))=> // small.
have nonzero : x-a != 0 by rewrite subr_eq0; apply/eqP=> eq; apply: not_a; exact: eq.
have positive : 0 < (N m (x-a))^+k.+1 by rewrite exprn_gt0 // inner_norm_gt0.
have split_error : f x-Q x = (f x-P x)+(P x-Q x).
  by rewrite -addrA [(-P x + (P x - Q x))]addrA addNr add0r.
have upper : N l (f x-Q x) <= (1+C) * (N m (x-a))^+k.+1.
  rewrite split_error; apply: le_trans (inner_norm_triangle (IP l) _ _) _.
  rewrite mulrDl mul1r; apply: lerD _ (bound x).
  by move: small; rewrite ler_pdivrMr // mul1r.
have exponent : (k%:R+1:R) = k.+1%:R by rewrite -addn1 natrD.
move: above; rewrite /mkset /= exponent real_power_natural_exponent ?inner_norm_nonnegative //.
by rewrite ltr_pdivlMr //; move=> above; move: (lt_le_trans above upper); rewrite ltxx.
Qed.

Theorem santilli_2_12_approximate_differentiability_truncation (A : set X)
    (f : E -> Y) (a : X) (k : nat) :
  @santilli_2_3_approximately_differentiable R m l A f a k.+1 0 ->
  @santilli_2_3_approximately_differentiable R m l A f a k 1.
Proof.
move=> [m0 [l0 [_ [density [P candidate]]]]].
have [Q [lower _]] := santilli_2_12_approximate_polynomial_truncation candidate.
split=> //; split=> //; split; first by rewrite ler01 lexx.
by split=> //; exists Q.
Qed.

(** A linear-modulus approximate Taylor polynomial also supplies the
    integer-order jet used for uniqueness in the proof of 2.11. *)
Lemma santilli_2_11_integer_candidate_of_linear (A : set X) (f : E -> Y)
    (a : X) (k : nat) (P : Poly) :
  @santilli_2_3_polynomial_candidate R m l A f a k 1 P ->
  @santilli_2_3_polynomial_candidate R m l A f a k 0 P.
Proof.
move=> [degree_P [value_P [_ remainder]]].
split; first exact: degree_P.
split; first exact: value_P.
split; last by rewrite ltxx.
move=> _ epsilon epsilon0.
have [b sparse] := remainder (@ltr01 R).
pose c := Num.max 1 b.
have c0 : 0 < c by rewrite /c lt_max ltr01.
have b_c : b <= c by rewrite /c le_max lexx orbT.
apply: (@metric_restricted_density_zero_local_mono R X m (@euclidean_lebesgue_measure R m) _ _ a
  (@euclidean_lebesgue_is_measure R m) _ sparse).
exists (epsilon/c); split; first exact: divr_gt0 epsilon0 c0.
move=> x nearby [[Ax not_a] above]; split; first exact: (conj Ax not_a).
have near : N m (x-a) < epsilon/c by move: nearby; rewrite metric_sym inner_metric_distanceE.
have diff : 0 < N m (x-a).
  rewrite inner_norm_gt0 subr_eq0; apply/eqP=> same; apply: not_a; exact: same.
have d_pow : 0 < (N m (x-a))^+k := exprn_gt0 k diff.
have d_next : 0 < (N m (x-a))^+k.+1 := exprn_gt0 k.+1 diff.
have exponent : (k%:R+1:R) = k.+1%:R by rewrite -addn1 natrD.
rewrite /mkset exponent real_power_natural_exponent ?ltW //.
rewrite ltr_pdivlMr //; move: above; rewrite /mkset ltr_pdivlMr // => above.
apply: le_lt_trans _ above.
rewrite exprS mulrA.
apply: (@ler_wpM2r R _ (ltW d_pow)).
apply: le_trans (@ler_wpM2r R _ (ltW diff) _ _ b_c) _.
by apply: ltW; move: near; rewrite ltr_pdivlMr // mulrC.
Qed.

End ApproximateTaylorTruncation.
