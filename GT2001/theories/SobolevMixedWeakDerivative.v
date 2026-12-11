(** Gilbarg and Trudinger (2001), Problem 7.3, p. 174.
    Interchange the two first coordinate partials in (7.16)
    by testing with the corresponding differentiated smooth tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP Distributions DistributionIteratedDerivative DistributionDirectionalDerivative
  SmoothFunctionDerivativesUP SmoothDirectionalDerivativeSealed SmoothTestSpaces SmoothTestEvaluation
  TestIteratedDerivativeIdentification TestDirectionalOperator
  ContinuousMultilinearSealed MultilinearArguments MultilinearArgumentSequence
  SmoothDirectionalHigherFormula NormHigherDifferentialSymmetricForm SymmetricForms
  SymmetricMonomialTuples EuclideanLebesgueDimensions MeasureSubsetIntegral MeasureIntegralUniqueness
  RealSubsetIntegralAgreement SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevFirstOrderTest.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMixedWeakDerivative.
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
Local Notation Z := (fun k => @ContinuousMultilinear.space R k X R^o NX NS GX GS).
Local Notation evZ := (fun k => @ContinuousMultilinear.evaluation R k X R^o NX NS GX GS).
Local Notation ZN := (fun k => @ContinuousMultilinear.norm R k X R^o NX NS GX GS).
Local Notation hZ := (fun k => @ContinuousMultilinear.laws R k X R^o NX NS GX GS).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation P v := (@SmoothDirectionalDerivative.operator R X R^o NX NS GX GS U E ev hE D hD v).
Local Notation hP v := (@SmoothDirectionalDerivative.laws R X R^o NX NS GX GS U E ev hE D hD v).
Local Notation inc := (smooth_test_inclusion hE).
Local Notation test i f := (Q (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)) f).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).

(** Problem 7.3, p. 174, on compact tests. The equality is also
    used to differentiate the homogeneous flux equation in Giusti 10.5. *)
Lemma gt_7_3_mixed_test_differentials (i j : 'I_m) (theta : DT) x :
  U x -> tv (test i (test j theta)) x = tv (test j (test i theta)) x.
Proof.
move=> hx; rewrite !gt_7_22_coordinate_word.
have QOne v f : inc (Q [::v] f) = P v (inc f).
  exact: (@test_iterated_derivative_inclusion R X R^o NX NS GX GS U hU E ev hE D hD [::v] f).
change (ev (inc (Q [::e i] (Q [::e j] theta))) x =
  ev (inc (Q [::e j] (Q [::e i] theta))) x).
rewrite !QOne (hP (e i) _ hx) (hP (e j) _ hx).
rewrite !(@smooth_directional_higher_derivative_formula R X R^o NX NS GX GS U hU
  E ev D hD _ _ (hP _) 1%N _ x hx).
pose I := [ffun _ : 'I_1 => e i].
pose J := [ffun _ : 'I_1 => e j].
pose ij := multilinear_arguments_join I J.
pose ji := multilinear_arguments_join J I.
change (@evZ 2%N ji (D 2%N x (inc theta)) = @evZ 2%N ij (D 2%N x (inc theta))).
have hActual := @smooth_derivative_exact R X R^o NX NS GX GS U E ev D hD 2%N (inc theta) x hx.
have [phi [hPhi _]] := @norm_higher_differential_symmetric_form_exists R 2%N X R^o NX NS GX GS
  Z evZ ZN hZ U (ev (inc theta)) x (D 2%N x (inc theta)) hActual.
pose tij := [tuple ij l | l < 2].
pose tji := [tuple ji l | l < 2].
have hPerm : perm_eq tji tij.
  change (perm_eq (multilinear_argument_sequence ji) (multilinear_argument_sequence ij)).
  by rewrite /ji /ij !multilinear_argument_sequence_join perm_catC.
have hEq := @sform_tuple_symmetric R X R^o 2%N phi tji tij hPerm.
rewrite !hPhi in hEq.
have eij : [ffun l => tnth tij l] = ij by apply/ffunP=> l; rewrite ffunE tnth_mktuple.
have eji : [ffun l => tnth tji l] = ji by apply/ffunP=> l; rewrite ffunE tnth_mktuple.
by rewrite eij eji in hEq.
Qed.

Theorem gt_7_3_mixed_coordinate_weak_derivative (i j : 'I_m) (u vi vj w : X -> R) :
  Weak i u vi -> Weak j u vj -> Weak j vi w -> Weak i vj w.
Proof.
move=> [_ hVi hUi] [_ hVj hUj] [_ hW hVij].
split=> // theta.
have [a [hA hIA]] := hUi (test j theta).
have [b [hB hIB]] := hUj (test i theta).
have hC : Sub (fun x => u x*tv (test j (test i theta)) x) a.
  apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ hA).
  by move=> x hx; rewrite (@gt_7_3_mixed_test_differentials i j theta x hx).
have eC : a=b := EFin_inj (measure_integral_unique hC hB).
have [d [hD0 hID]] := hVij theta.
rewrite expr1 mulN1r in hIA.
rewrite expr1 mulN1r in hIB.
rewrite expr1 mulN1r in hID.
have eD : d = -a := EFin_inj (measure_integral_unique hD0 hIA).
exists d; split.
- rewrite eD eC; exact hIB.
rewrite expr1 mulN1r; exact hID.
Qed.
End SobolevMixedWeakDerivative.
