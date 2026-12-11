(** Giusti (2003), section 8.5 and the regular-boundary argument
    in section 10.3. Give the physical weak Hessian by the
    product and chain rules, with the actual chart derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  TotalScalarLpUP MeasureLpAlmostEquality AdmissibleDeformationRectifiableRestriction.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevWeakFiniteSum.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BoundaryChartEnergyIntegral BoundaryChartGradientReconstruction BoundaryChartScalarChainRule
  BoundaryChartScalarWeakGlobal BoundaryWeakDerivativeAgreement.
From Giusti2003 Require Import BoundaryActualCoefficientProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryActualPhysicalHessian.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation D := (@current_map_differential R m m strip chart).
Local Notation push F := (@giusti_8_5_chart_gradient R n k r D F).
Variables (U P : set E).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hUM : measure_measurable Leb U)
  (hP : forall x, P x -> norm_domain_interior NX P x) (hPM : measure_measurable Leb P)
  (hPS : P `<=` small) (hStrip : small `<=` strip) (hV : chart @` P `<=` U).
Local Notation mu Q := (measure_restrict Leb Q).
Local Notation hm Q := (measure_restrict_is_measure hLeb Q).
Local Notation LP Q := (total_scalar_lp (mu Q) (2:R)%:E).
Local Notation wd Q hQ i f w := (@has_weak_derivative R m Q hQ 1%N (gt_one_coordinate_multiindex i) f w).
Variable mass : R.
Hypotheses (hm0 : 0 <= mass) (hmE : mu P setT=mass%:E).
Variable F : X -> H.
Variable W : 'I_m -> 'I_m -> 'I_k -> X -> R.
Local Notation f q j := (fun x => push F x (e q) j).
Local Notation u q j := (fun x => f q j (chart x)).
Local Notation v i q j := (fun x => @euclidean_inner_product R m
  ([ffun d => W d q j (chart x)] : X) (@giusti_10_3_chart_direction R n r i x)).
Local Notation a l q x := (D x (e l) q).
Variables (Da : 'I_m -> 'I_m -> X -> Hom X R^o) (B C : R).
Hypotheses (hB : 0 <= B) (hC : 0 <= C)
  (hAb : forall l q x, P x -> `|a l q x| <= B)
  (hAl : forall l q x y, P x -> P y -> `|a l q x-a l q y| <= C*NX (x-y))
  (hDa : forall l q x, P x -> has_norm_differential NX NS P (fun z => a l q z) x (Da l q x)).
Hypotheses (hF : forall q j, LP U (f q j))
  (hW : forall i q j, LP U (W i q j) /\ wd U hU i (f q j) (W i q j)).
Local Notation H0 i l j := (fun x => \sum_q (a l q x*v i q j x+Da l q x (e i)*u q j x)).

Theorem giusti_10_13_actual_physical_hessian i l j :
  LP P (H0 i l j) /\ wd P hP i (fun x => F x (e l) j) (H0 i l j) /\
  forall x, P x -> H0 i l j x =
    \sum_q (a l q x*(\sum_d W d q j (chart x)*a i d x)+Da l q x (e i)*u q j x).
Proof.
have hLocal q : LP P (u q j) /\ LP P (v i q j) /\ wd P hP i (u q j) (v i q j).
  have [hU0 [hV0 [_ hW0]]] := @giusti_10_3_chart_weak_scalar_pullback R n r hr U P
    hU hUM hP hPS hStrip hPM hV mass hm0 hmE (f q j) (fun d => W d q j)
    (hF q j) (fun d => hW d q j) i.
  exact (conj hU0 (conj hV0 hW0)).
pose G q x := a l q x*u q j x.
pose V q x := a l q x*v i q j x+Da l q x (e i)*u q j x.
have hTerm q : LP P (G q) /\ LP P (V q) /\ wd P hP i (G q) (V q).
  exact: (@giusti_10_13_actual_coefficient_weak_product R m P hP hPM i
    (fun x => a l q x) (u q j) (v i q j) (Da l q) B C mass hB hC hm0 hmE
      (@hAb l q) (@hAl l q) (@hDa l q) (hLocal q).1 (hLocal q).2.1 (hLocal q).2.2).
have [_ [hLP hDer]] := @gt_7_3_finite_weak_sum R m P hP 2 mass ltac:(by rewrite ltr1n)
  hm0 hmE i 'I_m G V hTerm.
split; first exact hLP.
split.
- apply: (@giusti_10_3_weak_derivative_almost_agreement R m P hP hPM 1%N
    (gt_one_coordinate_multiindex i) _ _ _ _ hDer).
  + apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hLeb P))=> x hx.
    change ((\sum_q G q x)=F x (e l) j).
    symmetry; exact: (@giusti_10_3_physical_gradient_coordinate R n k r hr F x l j (@hStrip x (@hPS x hx))).
  by apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb P))=> x _.
move=> x hx; apply: eq_bigr=> q _.
rewrite (@giusti_10_3_chart_direction_on R n r P hPS i x hx) /euclidean_inner_product.
congr (_*_+_).
by apply: eq_bigr=> d _; rewrite ffunE.
Qed.
Theorem giusti_10_13_actual_physical_hessian_formula i l j :
  let H1 x := \sum_q (a l q x*(\sum_d W d q j (chart x)*a i d x)+Da l q x (e i)*u q j x) in
  LP P H1 /\ wd P hP i (fun x => F x (e l) j) H1.
Proof.
move=> H1.
have [hLp [hD hEq]] := @giusti_10_13_actual_physical_hessian i l j.
have hEq0 : measure_almost_everywhere (mu P) [set x : E | H0 i l j x=H1 x].
  apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb P))=> x hx.
  exact: hEq x hx.
split.
- have hE : measure_almost_equal (mu P) (total_scalar_function (H0 i l j)) (total_scalar_function H1).
    apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _ hEq0)=> x hx.
    by exists (H1 x); split.
  apply: (@total_scalar_lp_finite_equivalence R E (mu P) (hm P) 2 _).2.
  exact: (@measure_lp_function_almost_equal R E R^o NS (@scalar_absolute_value_norm R) (mu P) (hm P)
    2 _ _ ((@total_scalar_lp_finite_equivalence R E (mu P) (hm P) 2 _).1 hLp) hE).
apply: (@giusti_10_3_weak_derivative_almost_agreement R m P hP hPM 1%N
  (gt_one_coordinate_multiindex i) _ _ _ _ hD); last exact hEq0.
by apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _
  (@measure_restrict_almost_everywhere_set R E Leb hLeb P))=> x _.
Qed.
End BoundaryActualPhysicalHessian.
