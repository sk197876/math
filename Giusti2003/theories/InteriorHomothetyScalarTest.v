(** Giusti (2003), section 10.2, (10.35).
    The compact tests pulled back by a homothety remain compact
    tests and their coordinate derivatives acquire the inverse
    homothety factor. *)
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
From Federer Require Import NormRegularityOperations NormDifferentialChain NormDifferentialLinear NormDifferentialLocal EllipticSymbolOperator TensorUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHomothetyScalarTest.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation e := (@coordinate_basis R m).
Variable t : R.
Hypothesis ht : 0 < t.
Local Notation tau := (fun x : X => t*:x).
Local Notation inv := (fun x : X => t^-1*:x).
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

Theorem giusti_10_35_dilated_scalar_test (theta : DT P hP) :
  exists psi : DT U hU, tv U hU psi = (fun x => tv P hP theta (inv x)) /\
    forall x i, P x -> deriv P hP i theta x = t * deriv U hU i psi (tau x).
Proof.
have hInv : cancel tau inv by move=> x; rewrite scalerA mulVf ?gt_eqF // scale1r.
have hTau : cancel inv tau by move=> x; rewrite scalerA mulfV ?gt_eqF // scale1r.
have hMap x (hx : U x) : P (inv x).
  move: hx; rewrite -hUeq=> -[y hy <-].
  by rewrite hInv.
have hMap' x (hx : P x) : U (tau x).
  rewrite -hUeq; by exists x.
pose Lin c : Hom X X := c*:hom_of_linear (linear_id X).
have eLin c x : Lin c x=c*:x by rewrite /Lin hom_scaleE hom_of_linearE.
have hLin c (hc : 0 <= c) : norm_bounded_linear NX NX (Lin c).
  exists c; split=> // x.
  by rewrite eLin inner_normZ (ger0_norm hc).
pose phi x := tv P hP theta (inv x).
have hPhi j : norm_class GX GS U phi j.
  have hI0 := @norm_class_linear R X X NX NX GX GX U (Lin t^-1) j hU
    (@hLin t^-1 ltac:(rewrite invr_ge0; exact: ltW ht)).
  have hOn x (hx : U x) : P (Lin t^-1 x) by rewrite eLin; exact: hMap x hx.
  have h := @norm_class_compose_on R X X R^o NX NX NS GX GX GS U P (Lin t^-1) (tv P hP theta) j
    hOn hI0 (smooth_test_value_smooth (hE P hP) theta j).
  have e0 : (fun x => tv P hP theta (Lin t^-1 x))=phi by apply: funext=> x; rewrite eLin.
  by rewrite e0 in h.
have [K [G0 [hKP [hOff _]]]] := @gt_7_22_smooth_test_whole_extension R m P hP theta.
pose K0 := (smooth_compact_carrier K : set T).
have hK0 : compact K0.
  have hC := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m))
    (smooth_compact_is_compact K).
  change (compact ((fun x : X => (x : T)) @` K0)) in hC.
  by rewrite image_id in hC.
have hL : is_metric_lipschitz K0 (tau : T -> T).
  exists t; split=> //; split; first exact: ltW ht.
  move=> x y _ _; rewrite !inner_metric_distanceE -scalerBr inner_normZ (ger0_norm (ltW ht)).
  exact: lexx _.
pose K1 := (tau : T -> T) @` K0.
have hK1 := @metric_lipschitz_compact_image R T T K0 tau hK0 hL.
have hKU : K1 `<=` U.
  by move=> x [y hy <-]; exact: hMap' y (@hKP y hy).
have hOut x (hx : ~ K1 x) : phi x = 0.
  apply: hOff=> hKx; apply: hx.
  by exists (inv x); [exact: hKx | rewrite hTau].
have [psi ePsi] := @giusti_10_3_scalar_test_representation R m U hU phi K1 hPhi hK1 hKU hOut.
exists psi; split=> // x i hx.
have hTx : U (tau x) := hMap' x hx.
have [G hG] := (@norm_class_firstP R X R^o NX NS GX GS U (tv U hU psi)).1
  (smooth_test_value_smooth (hE U hU) psi 1%N).
have hdG := norm_class_one_differential hG hTx.
have hd0 := @norm_differential_linear R X X NX NX GX GX P x (Lin t) (@hP x hx) (@hLin t (ltW ht)).
have hG0 : has_norm_differential NX NS U (tv U hU psi) (Lin t x) (G (tau x)) by rewrite eLin.
have hCh := @norm_differential_chain R X X R^o NX NX NS GX GX GS P U
  (Lin t) (tv U hU psi) x (Lin t) (G (tau x)) hd0 hG0.
have hPSub x0 (hx0 : P x0) : P x0 /\ U (Lin t x0).
  by split=> //; rewrite eLin; exact: hMap' x0 hx0.
have hD := @norm_differential_restrict R X R^o NX NS _ P _ x _ hPSub (@hP x hx) hCh.
have eF : (fun y => tv U hU psi (Lin t y))=tv P hP theta.
  by apply: funext=> y; rewrite eLin ePsi /phi hInv.
rewrite eF in hD.
rewrite (@gt_7_22_first_test_derivative R m P hP theta i x _ hx hD).
by rewrite (@gt_7_22_first_test_derivative R m U hU psi i (tau x) _ hTx hdG)
  hom_compE eLin linearZ.
Qed.
End InteriorHomothetyScalarTest.
