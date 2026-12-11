(** Gilbarg and Trudinger (2001), (7.16) and (7.22), pp. 149 and 153.
    The second-order Sobolev entries are first weak derivatives of
    the corresponding first-order entries. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions FiniteCoordinates
  NormDifferentialUP ContinuousMultilinearSealed NormIteratedDirectionalLaws
  SymmetricMultiIndices SymmetricIndexBounds SymmetricExponentWords SymmetricWordFibres
  SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  TestIteratedDerivativeIdentification TestMultiindexDerivativeIdentification
  MultiPartialOrderedIdentification MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral
  RealSubsetIntegralAgreement SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative SobolevSpaces SobolevTraceGradientApproximation SobolevFirstOrderTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Derivative.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation ex := (@coordinate_basis R n).
Local Notation Z := (fun i => @ContinuousMultilinear.space R i X R^o NX NS GX GS).
Local Notation ez := (fun i => @ContinuousMultilinear.evaluation R i X R^o NX NS GX GS).
Local Notation ZN := (fun i => @ContinuousMultilinear.norm R i X R^o NX NS GX GS).
Local Notation hZ := (fun i => @ContinuousMultilinear.laws R i X R^o NX NS GX GS).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation J a := (symmetric_monomial_tuple ex a : seq X).
Local Notation oi := (@gt_one_coordinate_multiindex n).
Local Notation Int f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).

Definition gt_7_22_two_coordinate_multiindex (i j : 'I_n) : symmetric_indices n 2 :=
  symmetric_indices_bound (@Sub (symmetric_multi_index n) (fun a => symmetric_multi_degree a == 2%N)
    (symmetric_degree_indices n 2) (symmetric_exponent_word_count [:: i; j])
    (introT eqP (symmetric_exponent_word_degree [:: i; j]))).
Local Notation tij := gt_7_22_two_coordinate_multiindex.

Lemma gt_7_22_two_test_derivatives (i j : 'I_n) (theta : DT) x :
  U x -> tv (Q (J (oi i)) (Q (J (oi j)) theta)) x = tv (Q (J (tij i j)) theta) x.
Proof.
move=> hx.
have hMulti := @test_multiindex_derivative_graph R n R^o NX NS GX GS U hU E ev hE D hD
  2%N (tij i j) theta x hx.
have hCount l : count_mem l [:: i; j] = symmetric_indices_unbound (tij i j) l.
  pose a := @Sub (symmetric_multi_index n) (fun d => symmetric_multi_degree d == 2%N)
    (symmetric_degree_indices n 2) (symmetric_exponent_word_count [:: i; j])
    (introT eqP (symmetric_exponent_word_degree [:: i; j])).
  have he := congr1 (fun d : symmetric_degree_indices n 2 => val d l)
    (symmetric_indices_boundK a).
  change (symmetric_indices_unbound (tij i j) l = symmetric_exponent_word_count [:: i; j] l) in he.
  by rewrite he /symmetric_exponent_word_count ffunE.
have hOrdered := @norm_multi_partial_to_ordered R n R^o NS GS Z ez ZN hZ U (tv theta)
  2%N (tij i j) [:: i; j] x _ erefl hCount hMulti.
have hGraph := @test_iterated_derivative_graph R X R^o NX NS GX GS U hU E ev hE D hD
  [:: ex i; ex j] theta x hx.
have hEq := norm_iterated_directional_unique GS hGraph hOrdered.
rewrite !gt_7_22_coordinate_word.
exact: hEq.
Qed.

Theorem gt_7_22_first_weak_derivative_has_first_weak_derivative
    (f a b : X -> R) (i j : 'I_n) :
  has_weak_derivative hU (oi i) f a -> has_weak_derivative hU (tij i j) f b ->
  has_weak_derivative hU (oi j) a b.
Proof.
move=> [_ ha hA] [_ hb hB]; split=> // theta.
have [r [hr hTestA]] := hA (Q (J (oi j)) theta).
have [s [hs hTestB]] := hB theta.
have hR : Int (fun x : T => f x * tv (Q (J (tij i j)) theta) x) r.
  apply: (real_subset_integral_agreement _ hr)=> x hx.
  by rewrite gt_7_22_two_test_derivatives.
have hEq : r=s := EFin_inj (measure_integral_unique hR hs).
subst s.
exists (-r); split.
- by rewrite expr1 mulN1r in hTestA.
rewrite expr1 mulN1r opprK.
by move: hTestB; rewrite expr2 mulrNN !mul1r.
Qed.
(** Source for [gt_7_22_iterated_first_weak_derivative]: (7.16)
    and (7.22), where two applications of the first-order weak
    derivative identity give the degree-two identity. *)
Theorem gt_7_22_iterated_first_weak_derivative
    (f a b : X -> R) (i j : 'I_n) :
  has_weak_derivative hU (oi i) f a -> has_weak_derivative hU (oi j) a b ->
  has_weak_derivative hU (tij i j) f b.
Proof.
move=> [hf _ hA] [_ hb hB]; split=> // theta.
have [r [hr hTestA]] := hA (Q (J (oi j)) theta).
have [s [hs hTestB]] := hB theta.
have hR : Int (fun x : T => f x * tv (Q (J (tij i j)) theta) x) r.
  apply: (real_subset_integral_agreement _ hr)=> x hx.
  by rewrite gt_7_22_two_test_derivatives.
have hEq : -r=s.
  apply: EFin_inj.
  apply: (measure_integral_unique _ hs).
  by move: hTestA; rewrite expr1 mulN1r.
subst s.
exists r; split; first exact hR.
by move: hTestB; rewrite expr1 mulN1r opprK expr2 mulrNN !mul1r.
Qed.
End Derivative.
