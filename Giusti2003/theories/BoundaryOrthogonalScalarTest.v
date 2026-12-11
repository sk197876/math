(** Giusti (2003), section 8.5 and Theorem 10.3. In the
    signed weak derivative identity, an orthogonal coordinate
    change rotates the direction of differentiation of the test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanOrthogonalAdjointInverse EuclideanRectangularAdjoint OrthogonalMaps
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology Bilinear
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormDifferentialLocal NormDifferentialChain NormClassOneUP NormClassOneLinear
  NormRegularity NormRegularityOperations Distributions
  SmoothCompactSet SmoothTestEvaluation SymmetricMonomialTuples DistributionIteratedDerivative
  MetricLipschitzCompactImage LipschitzUP EuclideanDistributionMeasureContext.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevFirstOrderTest SobolevClassicalDerivative.
From Giusti2003 Require Import BoundaryScalarTestRealization.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalScalarTest.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation e := (@coordinate_basis R m).
Local Notation dot := (@euclidean_inner_product R m).
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dot dot (hom_as_linear Q).
Local Notation inv := (euclidean_rectangular_adjoint Q).
Variable P : set T.
Hypothesis hP : forall x, P x -> norm_domain_interior NX P x.
Local Notation U := ((Q : T -> T) @` P).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation D W hW := (@distribution_smooth_derivatives R X R^o NX NS GX GS W hW).
Local Notation hD W hW := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS W hW).
Local Notation iter W hW := (@distribution_test_iterated_derivative R X R^o NX NS GX GS W hW
  (E W hW) (ev W hW) (hE W hW) (D W hW) (hD W hW)).
Local Notation deriv W hW i theta := (tv W hW
  (iter W hW (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)) theta)).

Theorem giusti_10_3_orthogonal_scalar_test (theta : DT P hP) :
  exists psi : DT U hU, tv U hU psi = (fun x => tv P hP theta (inv x)) /\
    forall x i, P x ->
      deriv P hP i theta x = \sum_j Q (e i) j * deriv U hU j psi (Q x).
Proof.
have hInvQ := @euclidean_orthogonal_adjoint_cancel R m Q hQ.
have hQInv := @euclidean_orthogonal_adjoint_cancel_reverse R m Q hQ.
have hInvO := @euclidean_orthogonal_adjoint_orthogonal R m Q hQ.
have hUP x (hx : U x) : P (inv x) by move: hx=> [y hy <-]; rewrite hInvQ.
have hInvN x : NX (inv x) = NX x :=
  @orthogonal_map_norm R X X dot dot hX hX (hom_as_linear inv) hInvO x.
have hIB : norm_bounded_linear NX NX inv.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite mul1r hInvN.
pose phi x := tv P hP theta (inv x).
have hPhi : norm_class_all_orders GX GS U phi.
  move=> j.
  have hi := @norm_class_linear R X X NX NX GX GX U inv j hU hIB.
  have hp := @norm_class_composition R X X R^o NX NX NS GX GX GS U P inv
    (tv P hP theta) j hi (smooth_test_value_smooth (hE P hP) theta j).
  exact: (@norm_class_open_restriction R X R^o NX NS GX GS _ U phi j
    (fun x hx => conj hx (@hUP x hx)) hU hp).
have [K [G0 [hKP [hOff _]]]] := @gt_7_22_smooth_test_whole_extension R m P hP theta.
pose K0 := (smooth_compact_carrier K : set T).
have hK0 : compact K0.
  have hC := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m))
    (smooth_compact_is_compact K).
  change (compact ((fun x : X => (x : T)) @` K0)) in hC.
  by rewrite image_id in hC.
have hQL : is_metric_lipschitz K0 (Q : T -> T).
  exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  move=> x y _ _; rewrite !inner_metric_distanceE mul1r.
  have e0 : Q x-Q y=Q (x-y) := esym (linearB (hom_as_linear Q) x y).
  rewrite e0.
  change (is_true (NX (hom_as_linear Q (x-y)) <= NX (x-y))).
  by rewrite (@orthogonal_map_norm R X X dot dot hX hX (hom_as_linear Q) hQ).
pose K1 := (Q : T -> T) @` K0.
have hK1 := @metric_lipschitz_compact_image R T T K0 Q hK0 hQL.
have hKU : K1 `<=` U by move=> x [y hy <-]; exists y; first exact: @hKP y hy.
have hOut x (hx : ~ K1 x) : phi x = 0.
  apply: hOff=> hKx; apply: hx.
  by exists (inv x); [exact: hKx | exact: hQInv x].
have [psi ePsi] := @giusti_10_3_scalar_test_representation R m U hU phi K1 hPhi hK1 hKU hOut.
exists psi; split=> // x i hx.
have hQx : U (Q x) by exists x.
have hQN y : NX (Q y) = NX y :=
  @orthogonal_map_norm R X X dot dot hX hX (hom_as_linear Q) hQ y.
have hQB : norm_bounded_linear NX NX Q.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite mul1r hQN.
have hQC := @norm_class_one_linear_field R X X NX NX GX GX P Q hP hQB.
have [G hG] := (@norm_class_firstP R X R^o NX NS GX GS U (tv U hU psi)).1
  (smooth_test_value_smooth (hE U hU) psi 1%N).
have hdG := norm_class_one_differential hG hQx.
have hd0 := @norm_differential_chain R X X R^o NX NX NS GX GX GS P U Q
  (tv U hU psi) x Q (G (Q x)) (norm_class_one_differential hQC hx) hdG.
have eF : (fun y => tv U hU psi (Q y)) = tv P hP theta.
  by apply: funext=> y; rewrite ePsi /phi hInvQ.
rewrite eF in hd0.
have hd := @norm_differential_restrict R X R^o NX NS (fun y => P y /\ U (Q y))
  P (tv P hP theta) x (hom_comp (G (Q x)) Q) ltac:(by move=> y hy; split; first exact: hy; exists y)
  (@hP x hx) hd0.
rewrite (@gt_7_22_first_test_derivative R m P hP theta i x _ hx hd) hom_compE.
have eG j := @gt_7_22_first_test_derivative R m U hU psi j (Q x) _ hQx hdG.
rewrite -{1}(@euclidean_coordinate_expansion R m (Q (e i))) (linear_sum (hom_as_linear (G (Q x)))).
apply: eq_bigr=> j _.
change (G (Q x) (Q (e i) j*:e j) = Q (e i) j * deriv U hU j psi (Q x)).
by rewrite (linZ (hom_linear (G (Q x)))) eG.
Qed.
End BoundaryOrthogonalScalarTest.
