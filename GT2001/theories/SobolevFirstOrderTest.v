(** Gilbarg and Trudinger (2001), (7.16) and (7.22), pp. 149 and 153.
    The coordinate multiindex of order one evaluates the ordinary
    differential of a smooth test in that coordinate direction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample NormDifferentialUP
  NormDifferentialDirectional NormIteratedDirectionalUP NormIteratedDirectionalLaws
  Distributions SmoothTestEvaluation Hom FiniteCoordinates EuclideanCoordinateMetric
  SymmetricMultiIndices SymmetricIndexBounds SymmetricMonomials SymmetricMonomialTuples
  DistributionIteratedDerivative TestIteratedDerivativeIdentification.
From GT2001 Require Import SobolevTraceGradientApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FirstOrderTest.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation ex := (@coordinate_basis R n).

Lemma gt_7_22_coordinate_word (i : 'I_n) :
  (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i) : seq X) = [:: ex i].
Proof.
pose s := (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i) : seq X).
have hSize : size s = 1%N by rewrite /s size_tuple.
change (s = [:: ex i]).
case e : s hSize => [|y l] //.
case: l e=> [|z l] e //= _.
suff hY : y = ex i by rewrite hY.
have hIn : y \in s by rewrite e inE eqxx.
change (is_true (y \in symmetric_monomial_word ex
  (symmetric_indices_unbound (gt_one_coordinate_multiindex i)))) in hIn.
rewrite /symmetric_monomial_word in hIn.
move/flattenP: hIn=> [l /mapP [j _ ->]].
rewrite mem_nseq /symmetric_indices_unbound ffunE /gt_one_coordinate_multiindex /= ffunE.
case: (eqVneq j i)=> [->|hj]; last by [].
by move/andP=> [_ /eqP].
Qed.

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS
  U hU E ev hE D hD).

Theorem gt_7_22_first_test_derivative (theta : DT) (i : 'I_n) x (P : Hom X R^o) :
  U x -> has_norm_differential NX NS U (tv theta) x P ->
  tv (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta) x = P (ex i).
Proof.
move=> hx hP.
have hGraph := @test_iterated_derivative_graph R X R^o NX NS GX GS U hU E ev hE D hD
  (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta x hx.
rewrite gt_7_22_coordinate_word in hGraph *.
apply: (@norm_iterated_directional_unique R X R^o NS GS U (tv theta)
  [:: ex i] x _ _ hGraph).
exists (tv theta); split.
- by move=> y z [_ ->].
split.
- have [r [hr hInside]] := @hU x hx.
  exists r; split=> // s hs.
  exists (tv theta (x+s*:ex i)); split=> //.
  apply: hInside.
  by rewrite inner_normZ euclidean_coordinate_unit_norm mulr1.
exact: (@norm_differential_directional_limit R X R^o NX NS GX GS U (tv theta) x P hP (ex i)).
Qed.
End FirstOrderTest.
