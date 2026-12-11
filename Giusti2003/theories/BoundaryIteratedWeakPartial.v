(** Giusti (2003), section 10.2, equation (10.21). The successive
    first partials in the differentiated equation represent the
    weak multiindex derivative, by repeated integration by parts.
    Changing the order of the test directions uses Federer 3.1.11. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP Distributions DistributionIteratedDerivative SmoothFunctionDerivativesUP SmoothTestSpaces
  SmoothTestEvaluation TestIteratedDerivativeIdentification IteratedDirectionalAlgebra
  SymmetricMultiIndices SymmetricMonomialTuples EuclideanLebesgueDimensions MeasureSubsetIntegral MeasureIntegralUniqueness
  SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevFirstOrderTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryIteratedWeakPartial.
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

Fixpoint giusti_10_21_weak_partial_chain (s : seq 'I_m) (u v : X -> R) : Prop :=
  if s is i::w then exists g, Weak i u g /\ giusti_10_21_weak_partial_chain w g v
  else u=v /\ Loc u.
Local Notation Chain := giusti_10_21_weak_partial_chain.

Lemma giusti_10_21_weak_partial_chain_cat s t u v w :
  Chain s u v -> Chain t v w -> Chain (s++t) u w.
Proof.
elim: s u=> [|i s ih] u /=.
- by move=> [-> _].
move=> [z [hz hChain]] hTail.
by exists z; split=> //; exact: ih hChain hTail.
Qed.

Lemma giusti_10_21_iterated_test_permutation (s t : seq X) (phi : DT) :
  perm_eq s t -> Q s phi = Q t phi.
Proof.
move=> hPerm.
apply: (@smooth_test_values_extensional R X R^o NX NS GX GS U E ev hE)=> x hx.
have hS := @test_iterated_derivative_graph R X R^o NX NS GX GS U hU E ev hE D hD s phi x hx.
have hT := @test_iterated_derivative_graph R X R^o NX NS GX GS U hU E ev hE D hD t phi x hx.
apply: (@iterated_directional_symmetric R X R^o NX NS GX GS U _ (size s) s t x _ _
  (@smooth_test_value_smooth R X R^o NX NS GX GS U E ev hE phi (size s))
  erefl hPerm hS hT).
Qed.

Lemma giusti_10_21_weak_partial_chain_integral s u v :
  s <> [::] -> Chain s u v -> Loc u /\ Loc v /\
  forall phi : DT, exists a : R, Int (fun x => u x*tv (Q (map e s) phi) x) a /\
    Int (fun x => v x*tv phi x) ((-1)^+size s*a).
Proof.
elim: s u=> [|i s ih] u //= _ [g [[hu hg hFirst] hRest]].
case: s hRest ih=> [|j s] hRest ih.
- have [<- _] := hRest.
  split=> //; split=> // phi.
  have [a [ha hb]] := hFirst phi.
  rewrite gt_7_22_coordinate_word in ha.
  by exists a.
have hNonempty : (j::s) <> [::] by [].
have [_ [hv hTail]] := ih g hNonempty hRest.
split=> //; split=> // phi.
have [a [ha hb]] := hTail phi.
have [b [hc hd]] := hFirst (Q (map e (j::s)) phi).
rewrite gt_7_22_coordinate_word in hc.
have eb : a=(-1)*b.
  apply: EFin_inj; exact: (measure_integral_unique ha hd).
exists b; split.
- exact: hc.
have eSign : (-1:R)^+(size (i::j::s))*b = (-1)^+(size (j::s))*((-1)*b).
  by rewrite /= exprS; ring.
by rewrite eSign -eb.
Qed.

Theorem giusti_10_21_weak_multiindex_of_partial_chain q (alpha : symmetric_indices m q) s u v :
  s <> [::] -> Chain s u v -> perm_eq (map e s) (symmetric_monomial_tuple e alpha) ->
  has_weak_derivative hU alpha u v.
Proof.
move=> hN hChain hPerm.
have [hu [hv hEq]] := giusti_10_21_weak_partial_chain_integral hN hChain.
split=> // phi.
have eTest := @giusti_10_21_iterated_test_permutation (map e s) (symmetric_monomial_tuple e alpha) phi hPerm.
have hLen := perm_size hPerm.
rewrite size_map size_tuple in hLen.
have [a [ha hb]] := hEq phi.
by exists a; rewrite -eTest -hLen.
Qed.
End BoundaryIteratedWeakPartial.
