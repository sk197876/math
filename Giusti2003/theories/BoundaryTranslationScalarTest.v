(** Giusti (2003), Proposition 10.1 and Theorem 10.3. A
    scalar compact test and its coordinate derivative translate
    together when the origin of the interior patch changes. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormClassOneUP NormClassOneNormalization NormRegularity
  Distributions SmoothCompactSet SmoothTestEvaluation SymmetricMonomialTuples DistributionIteratedDerivative
  MetricLipschitzCompactImage LipschitzUP EuclideanDistributionMeasureContext.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevFirstOrderTest SobolevClassicalDerivative.
From Giusti2003 Require Import BoundaryScalarTestRealization.
From Giusti2003 Require Import BoundaryTranslationTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTranslationScalarTest.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation e := (@coordinate_basis R m).
Variable z : X.
Local Notation tau := (fun x : X => z+x).
Local Notation inv := (fun x : X => -z+x).
Variable P : set T.
Hypothesis hP : forall x, P x -> norm_domain_interior NX P x.
Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUeq : (tau : T -> T) @` P = U).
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

Theorem giusti_10_1_translated_scalar_test (theta : DT P hP) :
  exists psi : DT U hU, tv U hU psi = (fun x => tv P hP theta (inv x)) /\
    forall x i, P x -> deriv P hP i theta x = deriv U hU i psi (tau x).
Proof.
have eU : [set x : T | P (inv x)] = U.
  rewrite -hUeq; apply/seteqP; split=> x.
  - by move=> hx; exists (inv x); [exact: hx | rewrite addNKr].
  by move=> [y hy <-]; change (P (-z+(z+y))); rewrite addKr.
have eP : [set x : T | U (tau x)] = P.
  rewrite -hUeq; apply/seteqP; split=> x.
  - by move=> [y hy he]; rewrite -(addrI z he).
  by move=> hx; exists x.
pose phi x := tv P hP theta (inv x).
have hUse x (hx : P (inv x)) : norm_domain_interior NX [set x : T | P (inv x)] x.
  rewrite eU; apply: hU.
  by change ([set x : T | P (inv x)] x) in hx; rewrite eU in hx.
have hPhi := @giusti_10_1_translate_smooth_field R X R^o NX NS GX GS P (-z)%R hUse
  (tv P hP theta) (smooth_test_value_smooth (hE P hP) theta).
rewrite eU in hPhi.
have [K [G0 [hKP [hOff _]]]] := @gt_7_22_smooth_test_whole_extension R m P hP theta.
pose K0 := (smooth_compact_carrier K : set T).
have hK0 : compact K0.
  have hC := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m))
    (smooth_compact_is_compact K).
  change (compact ((fun x : X => (x : T)) @` K0)) in hC.
  by rewrite image_id in hC.
have hL : is_metric_lipschitz K0 (tau : T -> T).
  exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  move=> x y _ _; rewrite !inner_metric_distanceE mul1r.
  by rewrite opprD addrACA addrN add0r.
pose K1 := (tau : T -> T) @` K0.
have hK1 := @metric_lipschitz_compact_image R T T K0 tau hK0 hL.
have hKU : K1 `<=` U by rewrite -hUeq; move=> x [y hy <-]; exists y; first exact: @hKP y hy.
have hOut x (hx : ~ K1 x) : phi x = 0.
  apply: hOff=> hKx; apply: hx.
  by exists (inv x); [exact: hKx | rewrite addNKr].
have [psi ePsi] := @giusti_10_3_scalar_test_representation R m U hU phi K1 hPhi hK1 hKU hOut.
exists psi; split=> // x i hx.
have hTx : U (tau x).
  by change ([set x : T | U (tau x)] x); rewrite eP.
have [G hG] := (@norm_class_firstP R X R^o NX NS GX GS U (tv U hU psi)).1
  (smooth_test_value_smooth (hE U hU) psi 1%N).
have hdG := norm_class_one_differential hG hTx.
have hd0 := @norm_differential_translate R X R^o NX NS U (tv U hU psi) z x 0 (G (tau x)) hdG.
have eF : (fun y => tv U hU psi (tau y)-0) = tv P hP theta.
  by apply: funext=> y; rewrite ePsi /phi addKr subr0.
have ePU : (fun y : X => U (z+y)) = P := eP.
rewrite ePU eF in hd0.
rewrite (@gt_7_22_first_test_derivative R m P hP theta i x _ hx hd0).
by rewrite (@gt_7_22_first_test_derivative R m U hU psi i (tau x) _ hTx hdG).
Qed.
End BoundaryTranslationScalarTest.
