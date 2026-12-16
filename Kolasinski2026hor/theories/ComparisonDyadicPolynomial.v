(** Kolasiński, Lemma 10.13(1). The finite sum of the limit
    multilinear jets is the intrinsic polynomial with the manuscript's
    factorial normalisation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring fingroup perm topology.
From Federer Require Import Hom RealNormUP ContinuousMultilinearUP MultilinearTupleForm FiniteArgumentPermutation
  ContinuousMultilinearEvaluationBound NormBoundedLinearTopology NormMetric NormHigherDifferentialUP
  NormHigherDifferentialSymmetry
  NormHigherSymmetricFormUP NormTaylorRemainderBound SymmetricForms SymmetricFormSum
  SymmetricPolynomialEvaluation PolynomialDiagonalNorm PolynomialFunctions PolynomialRepresentations PolynomialTaylorTransform
  BoundedHom Graded GradedDegree.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicPolynomial.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Variables (Z : nat -> lmodType R) (ev : forall j, {ffun 'I_j -> X} -> Hom (Z j) Y) (ZN : forall j, Z j -> R).
Hypothesis hZ : forall j, is_continuous_multilinear_space NX NY (@ev j) (@ZN j).
Variables (k : nat) (J : forall j, Z j).

Theorem mk2_10_13_comparison_jet_polynomial :
  (forall j, (j <= k)%N -> forall (s : 'S_j) u,
    @ev j (finite_argument_permutation s u) (J j) = @ev j u (J j)) ->
  exists P : PolynomialFunction X Y,
    (polynomial_degree P <= k)%N /\
    forall x, P x = norm_taylor_value ev (fun j (_ : X) => J j) 0 x k.
Proof.
move=> permutation.
have form j : exists phi : S_m X Y j, (j <= k)%N ->
    forall u, phi u = @ev j [ffun i => tnth u i] (J j).
  case: (boolP (j <= k)%N)=> inside; last by exists 0.
  have [phi representation] := @symmetric_multilinear_tuple_form_exists R X Y j (fun u => @ev j u (J j))
    (continuous_multilinear_evaluation (@hZ j) (J j)) (permutation j inside).
  by exists phi.
pose phi j := projT1 (cid (form j)).
have evaluate j := projT2 (cid (form j)).
pose forms : S_star X Y := \sum_(j < k.+1) sform_include (phi j).
have bound : grade_bounded (S_star_grading X Y) forms k.+1 := sform_finite_sum_bound _.
exists (polynomial_from_forms forms); split.
- rewrite (polynomial_degree_from_forms (@pchar_num R)); exact: graded_degree_le_of_bound bound.
move=> x; rewrite polynomial_from_formsE (symmetric_polynomial_value_bound _ bound) /norm_taylor_value.
apply: eq_bigr=> j _.
have j_k : (j <= k)%N := leq_ord j.
rewrite (@sform_finite_sum_component R X Y k.+1 phi j (ltn_ord j)) sform_polynomial_diagonal_value (evaluate j j_k).
congr (_ *: @ev j _ (J j)).
by apply/ffunP=> i; rewrite !ffunE tnth_mktuple.
Qed.

Theorem mk2_10_13_limit_comparison_jet_symmetry
    (hNX : is_real_norm NX) (hNY : is_real_norm NY)
    (hZN : forall j, is_real_norm (@ZN j)) (A : nat -> set X) (v : nat -> X -> Y) :
  (forall j, (j <= k)%N -> exists D : nat -> Z j,
    (forall b, has_norm_higher_differential NX ev ZN (A b) (v b) j 0 (D b)) /\
    ((fun b => (D b : real_norm_metric_space (hZN j))) @ \oo --> (J j : real_norm_metric_space (hZN j)))) ->
  forall j, (j <= k)%N -> forall (s : 'S_j) u,
    @ev j (finite_argument_permutation s u) (J j) = @ev j u (J j).
Proof.
move=> jets j j_k s u.
have [D [differential limit]] := jets j j_k.
pose S := real_norm_metric_space hNY.
have evaluated (w : {ffun 'I_j -> X}) :
    (fun b => (@ev j w (D b) : S)) @ \oo --> (@ev j w (J j) : S).
  have bound := @continuous_multilinear_evaluation_bounded R j X Y (Z j) NX NY hNX
    (@ev j) (@ZN j) (@hZ j) w.
  have evaluation := @norm_bounded_linear_continuous R (Z j) Y (@ZN j) NY (hZN j) hNY (@ev j w) bound.
  by move=> W near; exact: limit _ (evaluation (J j) W near).
have same (b : nat) : @ev j (finite_argument_permutation s u) (D b) = @ev j u (D b).
  exact: (@norm_higher_differential_symmetric R X Y NX NY hNX hNY Z ev ZN hZ (A b) (v b) j 0 (D b) (differential b) s u).
pose V := fun b => (@ev j u (D b) : S).
have equality : (fun b => (@ev j (finite_argument_permutation s u) (D b) : S)) = V.
  exact: funext same.
have left := evaluated (finite_argument_permutation s u).
rewrite equality in left.
have proper_natural : ProperFilter (\oo : set_system nat) by typeclasses eauto.
have proper_values : ProperFilter (V @ \oo) := @fmap_proper_filter nat S V \oo proper_natural.
exact: (@cvg_unique S (@metric_hausdorff R S) _ proper_values _ _ left (evaluated u)).
Qed.

End ComparisonDyadicPolynomial.
