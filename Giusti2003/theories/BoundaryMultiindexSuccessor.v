(** Giusti (2003), section 10.2, equations (10.21)–(10.22).
    Weak multiindex derivatives of successive orders form a first
    weak derivative pair when the indices differ by a coordinate unit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP Distributions DistributionIteratedDerivative SmoothFunctionDerivativesUP SmoothTestSpaces
  SmoothTestEvaluation TestIteratedDerivativeIdentification IteratedDirectionalAlgebra
  SymmetricMultiIndices SymmetricMonomials SymmetricMonomialTuples SymmetricMonomialProducts
  SymmetricIndexBounds SymmetricMultiIndexAddition SymmetricUnitMultiIndices EuclideanLebesgueDimensions MeasureSubsetIntegral MeasureIntegralUniqueness
  SummableRealFunctionUP ConjugateExponents LpConjugatePair TotalLpPairingBound TotalScalarLpUP
  MeasureUP MeasureRestriction RestrictedIntegralIdentity.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevFirstOrderTest SobolevCompactTestLp.
From Giusti2003 Require Import BoundaryIteratedWeakPartial.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryMultiindexSuccessor.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation Loc := (@locally_integrable R m U).
Local Notation Int f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).


Local Lemma giusti_10_22_iterated_test_cat (s t : seq X) (phi : DT) :
  Q (s++t) phi = Q s (Q t phi).
Proof.
elim: s=> [|v s ih] /=.
- by rewrite hom_of_linearE.
by rewrite ih.
Qed.

Theorem giusti_10_22_multiindex_successor q (a : symmetric_indices m q)
    (b : symmetric_indices m q.+1) (i : 'I_m) (u v w : X -> R) :
  symmetric_multi_add (symmetric_indices_unbound a) (symmetric_multi_unit i) =
    symmetric_indices_unbound b ->
  has_weak_derivative hU a u v -> has_weak_derivative hU b u w -> Weak i v w.
Proof.
move=> hb [_ hv hA] [_ hw hB].
pose sa := (symmetric_monomial_tuple e a : seq X).
pose sb := (symmetric_monomial_tuple e b : seq X).
have hPerm : perm_eq (sa++[:: e i]) sb.
  have h := perm_map e (symmetric_monomial_word_add
    (symmetric_indices_unbound a) (symmetric_multi_unit i)).
  rewrite map_cat !symmetric_monomial_word_map symmetric_monomial_word_unit hb in h.
  exact: h.
split=> // phi.
have [r [hr hV]] := hA (Q [:: e i] phi).
have [t [ht hW]] := hB phi.
have eQ := @giusti_10_21_iterated_test_permutation R m U hU _ _ phi hPerm.
rewrite giusti_10_22_iterated_test_cat in eQ.
change (Q sa (Q [:: e i] phi) = Q sb phi) in eQ.
rewrite eQ in hr.
have eT : t=r := EFin_inj (measure_integral_unique ht hr).
exists ((-1)^+q*r); split.
- by rewrite gt_7_22_coordinate_word.
by rewrite eT exprS expr1 mulrA in hW *.
Qed.

Lemma giusti_10_22_zero_weak_derivative (alpha : symmetric_indices m 0) (u : X -> R) :
  measure_measurable Leb (U : set T) -> Loc u ->
  total_scalar_lp (measure_restrict Leb (U : set T)) (2:R)%:E u ->
  has_weak_derivative hU alpha u u.
Proof.
move=> hUM hu hLp; split=> // phi.
pose s := (symmetric_monomial_tuple e alpha : seq X).
have es : s = [::] by apply/eqP; rewrite -size_eq0 /s size_tuple.
have ePhi : Q s phi = phi by rewrite es /= ?hom_of_linearE.
have h2 : (1:R) <= 2 by rewrite ler1n.
have hP : is_lp_conjugate_pair (2:R)%:E (2:R)%:E.
  left; exists (2:R); split.
  - by change (is_true ((1%:R : R) < 2%:R)); rewrite ltr_nat.
  split=> //.
  have e : (2:R)-1 = 1 by change ((1:R) + 1 - 1 = 1); rewrite addrK.
  by rewrite /finite_conjugate_exponent e divr1.
have hPhi := @gt_7_24_smooth_test_lp R m U hU phi 2 h2.
have hm := @euclidean_lebesgue_is_measure R m.
have [r [hr _]] := @total_lp_pairing_integral_bound R T (measure_restrict Leb (U : set T))
  (measure_restrict_is_measure hm (U : set T)) (2:R)%:E (2:R)%:E u (tv phi) hP hLp hPhi.
have hI : Int (fun x => u x*tv phi x) r.
  exact: (@restricted_integral_zero_extension_iff R T Leb hm U _ _ hUM).1 hr.
exists r; rewrite expr0 mul1r.
change (Int (fun x => u x*tv (Q s phi) x) r /\ Int (fun x => u x*tv phi x) r).
by rewrite ePhi.
Qed.
End BoundaryMultiindexSuccessor.

Section BoundaryMultiindexSuccessorIndex.
Variables (m q : nat) (a : symmetric_indices m q) (i : 'I_m).
Local Notation b := (symmetric_multi_add (symmetric_indices_unbound a) (symmetric_multi_unit i)).

Local Lemma giusti_10_22_successor_degree : symmetric_multi_degree b = q.+1.
Proof.
by rewrite symmetric_multi_degree_add symmetric_indices_unbound_degree symmetric_multi_unit_degree addn1.
Qed.

Definition giusti_10_22_successor_multiindex : symmetric_indices m q.+1 :=
  symmetric_indices_bound (Sub b (introT eqP giusti_10_22_successor_degree)).

Lemma giusti_10_22_successor_multiindexE :
  symmetric_indices_unbound giusti_10_22_successor_multiindex = b.
Proof.
change (val (symmetric_indices_forget giusti_10_22_successor_multiindex)=b).
by rewrite /giusti_10_22_successor_multiindex symmetric_indices_boundK.
Qed.
End BoundaryMultiindexSuccessorIndex.
