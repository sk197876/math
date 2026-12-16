(** MK2, Lemma 6.11, p. 18. Extract compact scalar tests
    from the zero-trace hypothesis with control of the value
    and each prescribed first weak derivative. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP FiniteCoordinates
  Hom Distributions SymmetricMultiIndices SymmetricMonomialTuples DistributionIteratedDerivative
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic TotalScalarLpUP
  TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality
  FunctionLatticeSeminormUP ExtendedRealOrderLimit.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevDerivativeUniqueness SobolevOrderZero
  SobolevFirstOrderCoordinateTrace SobolevTraceGradientApproximation SobolevTracePoincare
  SobolevCompactTestDerivative SobolevCompactTestLp SobolevComponentNorm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletScalarTraceTests.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hUM : measure_measurable Leb U).
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass : 0 <= mass).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Hypothesis hVol : mu setT=mass%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation c i := (gt_one_coordinate_multiindex i).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation diff := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation d i phi := (tv (diff (symmetric_monomial_tuple (@coordinate_basis R m) (c i)) phi)).
Local Notation Weak a := (has_weak_derivative hU a).
Local Notation Tr := (@in_zero_trace_sobolev_space R m U hU 1%N p).

Theorem mk2_6_11_scalar_compact_tests_of_trace (u : X -> R) (w : 'I_m -> X -> R) :
  Tr u -> (forall i, L (w i) /\ Weak (c i) u (w i)) ->
  forall eps : R, 0 < eps -> exists phi : DT,
    L (tv phi) /\ (forall i, L (d i phi)) /\
    N (fun x => tv phi x-u x) < eps /\ (forall i, N (fun x => d i phi x-w i x) < eps).
Proof.
move=> [D [hD0 hApprox]] hw eps he.
have [phi [A [hA hApp]]] := hApprox eps he.
have hV := @gt_7_24_smooth_test_lp R m U hU phi p (ltW hp).
have hF i := @gt_7_24_smooth_test_lp R m U hU (diff (symmetric_monomial_tuple (@coordinate_basis R m) (c i)) phi) p (ltW hp).
exists phi; split=> //; split=> //.
have hN (i : 'I_2) (a : symmetric_indices m i) (f g : X -> R) :
    L f -> L g -> Weak a u f -> Weak a (tv phi) g -> N (fun x => g x-f x) < eps.
  move=> hf hg hWf hWg.
  have subLP (f0 g0 : X -> R) := @total_scalar_lp_subtract R E mu hm p%:E f0 g0.
  have hD1 := (hD0.2 i a).2.
  have hA1 := (hA.2 i a).2.
  have hEqF := @gt_7_22_weak_derivative_unique_lp R m i U hU hUM p mass a u _ _
    hp hMass hVol hWf (hD0.2 i a).1 hf hD1.
  have hEqG := @gt_7_22_weak_derivative_unique_lp R m i U hU hUM p mass a (tv phi) _ _
    hp hMass hVol hWg (hA.2 i a).1 hg hA1.
  have hBoth := @measure_almost_everywhere_and R E mu hm _ _ hEqF hEqG.
  have hEq : measure_almost_everywhere mu [set x : E | g x-f x=A i a x-D i a x].
    apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hBoth)=> x [ef eg].
    change (f x=D i a x) in ef.
    change (g x=A i a x) in eg.
    by change (g x-f x=A i a x-D i a x); rewrite ef eg.
  have eN : N (fun x => g x-f x)=N (fun x => A i a x-D i a x).
    by rewrite /finite_total_scalar_lp_norm (total_scalar_lp_norm_almost_equal hm (subLP _ _ hg hf) (subLP _ _ hA1 hD1) hEq).
  have e : (fun x => A i a x-D i a x) = fun x => (-1)*(D i a x-A i a x).
    by apply: funext=> x; rewrite mulN1r opprB.
  rewrite eN e (@function_seminorm_scale R E L N (@finite_total_scalar_lp_norm_laws R E mu hm p%:E) _ _
    (subLP _ _ hD1 hA1)) normrN normr1 mul1r.
  have hPart := @gt_7_22_component_norm R m 1 U p (ltW hp) (fun j b x => D j b x-A j b x)
    (fun j b => subLP _ _ (hD0.2 j b).2 (hA.2 j b).2) i a.
  have h := le_lt_trans hPart hApp.
  by move: h; rewrite -(@finite_total_scalar_lp_norm_exact R E mu hm p%:E _ (subLP _ _ hD1 hA1)) lte_fin.
split.
- pose a0 := @gt_zero_coordinate_multiindex m.
  apply: (@hN ord0 a0 u (tv phi) hD0.1 hV).
  + exact: (@gt_7_22_order_zero_test R m U hU a0 u (D ord0 a0) (hD0.2 ord0 a0).1).
  exact: (@gt_7_22_order_zero_test R m U hU a0 (tv phi) (A ord0 a0) (hA.2 ord0 a0).1).
move=> i.
apply: (@hN ord_max (c i) (w i) (d i phi) (hw i).1 (hF i) (hw i).2).
exact: (@gt_7_22_compact_test_coordinate_weak_derivative_lone R m U hU phi i).
Qed.
End DirichletScalarTraceTests.
