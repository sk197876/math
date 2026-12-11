(** Giusti (2003), section 8.5 and the regular-boundary argument
    in section 10.3. Identify the coefficient derivative in the
    weak product rule with the actual chart derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP
  NormMetric Hom NormDifferentialUP NormDifferentialDirectional MeasureLpAlmostEquality
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP AdmissibleDeformationRectifiableRestriction.
From GT2001 Require Import WeakDerivative SobolevLipschitzProduct SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryWeakDerivativeAgreement.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryActualCoefficientProduct.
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
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation LP := (total_scalar_lp mu (2:R)%:E).
Variable i : 'I_m.
Local Notation e := (@coordinate_basis R m).
Local Notation wd := (@has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i)).

Theorem giusti_10_13_actual_coefficient_weak_product (a u w : X -> R^o) (Da : X -> Hom X R^o) B C mass :
  0 <= B -> 0 <= C -> 0 <= mass -> mu setT=mass%:E ->
  (forall x, U x -> `|a x| <= B) ->
  (forall x y, U x -> U y -> `|a x-a y| <= C*NX (x-y)) ->
  (forall x, U x -> has_norm_differential NX NS U a x (Da x)) ->
  LP u -> LP w -> wd u w ->
  let grad x := a x*w x+Da x (e i)*u x in
  LP (fun x => a x*u x) /\ LP grad /\ wd (fun x => a x*u x) grad.
Proof.
move=> hB hC hm0 hmE hA hL hDiff hu hw hWeak grad.
have [b [_ [_ [hAE hP]]]] := @gt_7_18_weak_lipschitz_coefficient_product R m U hU hUM i a B C hB hC hA hL.
pose w0 x := a x*w x+b x*u x.
have [hV [hW hDer]] := @hP 2 mass u w ltac:(by rewrite ltr1n) hm0 hmE hu hw hWeak.
have hEq : measure_almost_everywhere mu [set x : E | w0 x=grad x].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x [hx [d [hd he]]].
  have e0 := @norm_differential_unique R X R^o NX NS GX GS U a x d (Da x) hd (@hDiff x hx).
  change (a x*w x+b x*u x=a x*w x+Da x (e i)*u x).
  by rewrite he e0.
split; first exact hV.
split.
- have hE : measure_almost_equal mu (total_scalar_function w0) (total_scalar_function grad).
    apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hEq)=> x hx.
    by exists (grad x); split.
  apply: (@total_scalar_lp_finite_equivalence R E mu hm 2 _).2.
  exact: (@measure_lp_function_almost_equal R E R^o NS GS mu hm 2 _ _
    ((@total_scalar_lp_finite_equivalence R E mu hm 2 _).1 hW) hE).
apply: (@giusti_10_3_weak_derivative_almost_agreement R m U hU hUM 1%N
  (gt_one_coordinate_multiindex i) _ _ _ _ hDer); last exact hEq.
by apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ (@measure_almost_everywhere_true R E mu hm))=> x _.
Qed.
End BoundaryActualCoefficientProduct.
