(** Whitney (1934), §12, (12.5), p. 72. At their common
    centre the two Taylor polynomials agree through the fixed
    order. Only higher coefficients contribute to a derivative
    of their difference at a nearby point. *)
From mathcomp Require Import all_boot all_order all_algebra reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  RealNormUP Graded GradedDegree SymmetricForms SymmetricFormSum SymmetricOperatorNorm SymmetricOperatorBoundary
  PolynomialFunctions PolynomialRepresentations PolynomialTaylor PolynomialTaylorTerms
  PolynomialTaylorCoefficients PolynomialTaylorTransform WhitneyPolynomialDifferenceBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InfiniteExtensionTaylorTail.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Variables (Y : lmodType R) (NY : Y -> R) (hNY : is_real_norm NY).
Local Notation coefficient := (polynomial_taylor_coefficient (K:=R)).
Local Notation opnorm := (symmetric_operator_norm hN.1 NY).

Theorem whitney_12_polynomial_tail_bound (P Q : PolynomialFunction X Y) (a u : X)
    (p q i : nat) (C : R) :
  (polynomial_degree P <= q)%N -> (polynomial_degree Q <= q)%N ->
  (i <= p <= q)%N -> 0 <= C -> N u <= 1 ->
  (forall j, (j <= p)%N -> coefficient P j a = coefficient Q j a) ->
  (forall j, (p < j <= q)%N -> (opnorm (coefficient P j a-coefficient Q j a)%R <= C%:E)%E) ->
  (opnorm (coefficient P i (a+u)-coefficient Q i (a+u))%R <=
    (q.+1%:R*C*(N u)^+(p.+1-i))%:E)%E.
Proof.
move=> deg_P deg_Q /andP[ip pq] C0 small same coef_bound.
have iq : (i < q.+1)%N by rewrite ltnS; exact: leq_trans ip pq.
have bounded_P : grade_bounded (S_star_grading X Y) (polynomial_to_forms P) q.+1.
  exact: (grade_bounded_mono (deg_P : ((polynomial_degree P).+1<=q.+1)%N)
    (@graded_degree_bound R _ (S_star_grading X Y) (polynomial_to_forms P))).
have bounded_Q : grade_bounded (S_star_grading X Y) (polynomial_to_forms Q) q.+1.
  exact: (grade_bounded_mono (deg_Q : ((polynomial_degree Q).+1<=q.+1)%N)
    (@graded_degree_bound R _ (S_star_grading X Y) (polynomial_to_forms Q))).
rewrite /polynomial_taylor_coefficient
  (symmetric_taylor_coefficient_translation (@pchar_num R) a u bounded_P iq)
  (symmetric_taylor_coefficient_translation (@pchar_num R) a u bounded_Q iq)
  /taylor_coefficient -sumrB.
under eq_bigr do rewrite -symmetric_taylor_term_sub.
pose c := C*(N u)^+(p.+1-i).
have N0 := real_seminorm_nonnegative hN.1 u.
have c0 : 0 <= c := mulr_ge0 C0 (exprn_ge0 _ N0).
have one_term (j : 'I_q.+1) : (i <= j)%N -> (opnorm (symmetric_taylor_term i
    (coefficient P j a-coefficient Q j a)%R u) <= c%:E)%E.
  move=> ij.
  case: (leqP j p)=> jp.
  - rewrite (same j jp) symmetric_taylor_term_sub subrr (symmetric_operator_zero hN.1 hNY.1) lee_fin.
    exact: c0.
  - have jq : (j <= q)%N := ltn_ord j.
    have coefficient_bound := coef_bound j (andb_true_intro (conj jp jq)).
    apply: le_trans (@symmetric_taylor_term_operator_bound R X Y N NY hN hNY j i ij _ u C coefficient_bound) _.
    rewrite lee_fin /c.
    apply: (@ler_wpM2l R C C0).
    have factorial1 : 1 <= (((j-i)`!)%:R : R) by rewrite ler1n fact_gt0.
    have factorial0 : 0 < (((j-i)`!)%:R : R) by rewrite ltr0n fact_gt0.
    apply: le_trans _ (ler_wiXn2l N0 small (leq_sub2r i jp)).
    by rewrite ler_pdivrMr //; exact: ler_peMr (exprn_ge0 _ N0) factorial1.
apply: le_trans (@symmetric_operator_norm_sum_bound R X Y N hN.1 NY hNY.1 i _ _ _
  (fun _ => c) one_term) _.
rewrite lee_fin -mulrA -/c.
have full : \sum_(j < q.+1) c = q.+1%:R*c by rewrite sumr_const card_ord mulr_natl.
rewrite -full [leLHS]big_mkcond.
apply: ler_sum=> j _.
by case: (i <= j)%N=> //; exact: c0.
Qed.

End InfiniteExtensionTaylorTail.
