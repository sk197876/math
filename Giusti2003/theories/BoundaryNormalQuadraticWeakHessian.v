(** Giusti (2003), section 10.2, proof of (10.39). The
    Hessian of the normal quadratic is constant on the comparison
    cube. Identify it with the weak derivative of the localized
    quadratic gradient used in the signed equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerProductUP InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP Hom Bilinear
  NormDifferentialUP NormDifferentialLinear NormOpenDomainLaws NormRegularity NormRegularityOperations
  NormPartialDerivative NormFiniteLinearBound CurrentMapDifferential
  EllipticSystemForms EllipticTestExtension EllipticSymbolOperator EllipticSymbolProfile EllipticIntegrationByParts
  SymmetricForms MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness SummableRealFunctionUP LatticeL1ApproximationLaws RestrictedTotalLone MeasureSplit
  TotalScalarCutoff RealSubsetIntegralGraph.
From Giusti2003 Require Import BoundaryRoundPatchMeasure BoundaryNormalQuadratic BoundaryHalfCube
  BoundaryHalfCubeCutoff.
From Giusti2003 Require Import BoundaryMatchingTraceSubtraction BoundaryGradientCoordinateLtwo.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  SobolevClassicalDerivative SobolevLocalIntegrability.
From Giusti2003 Require Import BoundarySquareRestriction BoundaryWeakDerivativeAgreement BoundarySummedDerivativeLp.
From Federer Require Import TotalScalarLpUP FiniteMeasureBoundedNorm
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  FiniteCoordinates FieldCoordinateFunctional NormDifferentialLocal NormDifferentialDirectional RealMetricBackground NormMetric
  MeasurableFunctionUP MeasurableTotalBasic PartialFunctionBasic.
From Federer Require Import NormClassOneUP NormRegularityBilinear NormHigherCurveDerivativeUP NormDifferentialChain NormDifferentialFiniteCalculus
  EuclideanRankOneInner EuclideanHomInnerCharts EuclideanCoordinateMetric FieldCoordinateFunctional
  MeasureSubsetIntegral SummableRealArithmetic.
From Giusti2003 Require Import BoundaryChartZeroTraceTest.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalQuadraticWeakHessian.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu := (measure_restrict Leb half).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation e := (@coordinate_basis R m).


Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation p := (@field_coordinate_functional R m ord0).
Local Notation L b := (rank (e ord0) b).
Local Notation YT := (inner_metric_space hY).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation quad := (@giusti_10_9_normal_quadratic R n k).
Local Notation grad := (@giusti_10_9_normal_gradient R n k).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).


Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation muR r := (measure_restrict Leb (Q r)).
Local Notation hmR r := (measure_restrict_is_measure hm (Q r)).
Local Notation Qi r := (@giusti_10_7_half_cube_interior R n r).
Local Notation mass r := (r*(2*r)^+n).
Local Notation ST := (real_norm_metric_space GS).
Local Notation weak r i := (has_weak_derivative (Qi r) (gt_one_coordinate_multiindex i)).

Theorem giusti_10_39_normal_quadratic_weak_hessian (b : Y) (v : X -> Y) r :
  0 < r -> @giusti_10_32_flat_trace R n k v (D v) ->
  (forall x, Q r x -> D v x = grad b x) ->
  forall i l j, weak r i (fun x => D v x (e l) j) (fun _ => grad b (e i) (e l) j).
Proof.
move=> hr hTrace hQ i l j.
have [hUM hVol] := @giusti_10_7_half_cube_volume R n r hr.
have hMass : 0 < mass r := mulr_gt0 hr (exprn_gt0 n (mulr_gt0 (ltr0n R 2) hr)).
have hmE : muR r setT=(mass r)%:E by rewrite /measure_restrict setIT hVol.
have eCube := @giusti_10_20_full_cube_half R n r hr.
have hSub : Q r `<=` half by rewrite -eCube=> x hx; exact: hx.1.
have [z hZ] : exists z, is_measure_measurable_function mu (partial_function_total
    (D v : E -> inner_metric_space hH)) /\ I (fun x => (NH (D v x))^+2) z.
  destruct hTrace as (theta & b0 & d0 & a_j & b_j & _ & hS & _).
  by exists d0.
have [hIn [z0 [hz0 _]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hm
  half (Q r) hSub hUM (D v) z hZ.1 hZ.2.
have hlp := @giusti_10_26_gradient_coordinate_ltwo R m k E (muR r) (hmR r) (D v) z0 hIn hz0 l j.
have hl0 := @gt_7_22_lp_locally_integrable R m (Q r) 2 (mass r) (fun x => D v x (e l) j)
  (ltr1n R 2) (ltW hMass) hmE hlp.
have hE := @measure_restrict_almost_everywhere_set R E Leb hm (Q r).
have eLoc : measure_almost_everywhere (muR r) [set x : E | D v x (e l) j = grad b x (e l) j].
  apply: (@measure_almost_everywhere_mono R E (muR r) (hmR r) _ _ _ hE)=> x hx.
  change (D v x (e l) j=grad b x (e l) j).
  by rewrite hQ.
have hl1 := @giusti_10_3_local_integrability_almost_agreement R m (Q r)
  (fun x => D v x (e l) j) (fun x => grad b x (e l) j) hl0 eLoc.
pose T0 := hom_comp (@field_coordinate_functional R k j) (hom_comp (@hom_evaluation R m k (e l)) (grad b)).
have eT x : T0 x = grad b x (e l) j by rewrite /T0 !hom_compE hom_evaluationE.
have hL := @norm_finite_linear_bounded R X R^o NX NS GX GS m e (@coordinate_basisP R m) T0.
have hP : is_norm_class_one_field NX NS (Q r) T0 (fun _ => T0).
  constructor.
  - exact: (norm_class_continuous (@norm_class_linear R X R^o NX NS GX GS (Q r) T0 0%N (Qi r) hL)).
  - move=> x hx.
    have d := @norm_differential_linear R X R^o NX NS GX GS (Q r) x T0 (@giusti_10_7_half_cube_interior R n r x hx) hL.
    exact d.
  move=> x hx epsilon he.
  exists 1; split; first exact: ltr01.
  move=> y _ _ w; rewrite subrr hom_zeroE normr0.
  exact: mulr_ge0 (ltW he) (inner_norm_nonnegative hX w).
pose B := T0 (e i).
have hMeas : is_measure_measurable_function (muR r) (total_scalar_function (fun _ : E => B)).
  exact: (@measurable_total_constant R E ST (muR r) (hmR r) B).
have hBI := @finite_measure_constant_integral R E (muR r) (hmR r) (mass r) (B^+2) hmE.
have hB0 : is_measure_integral (muR r) (real_total_integrand (fun _ => B^+2)) (B^+2*mass r)%:E.
  by apply: (measure_integral_graph_equivalent _ hBI)=> x q; rewrite real_total_integrand_graph.
have [hBlp _] := @giusti_10_22_ltwo_of_dominating_moment R E (muR r) (hmR r)
  (fun _ => B) (fun _ => B^+2) (B^+2*mass r) hMeas hB0 (fun _ => lexx _).
have hBl := @gt_7_22_lp_locally_integrable R m (Q r) 2 (mass r) _ (ltr1n R 2) (ltW hMass) hmE hBlp.
have hUL : @locally_integrable R m (Q r) T0.
  have e : (fun x => grad b x (e l) j) = T0 by apply: funext=> x; rewrite eT.
  by rewrite e in hl1.
have hweak := @gt_7_22_classical_first_weak_derivative R m (Q r) (Qi r) T0 (fun _ => T0) i
  hP hUL hBl.
have eW : (fun _ : X => grad b (e i) (e l) j) = fun _ => B by apply: funext=> x; rewrite /B eT.
rewrite eW.
have hAg : measure_almost_everywhere (muR r) [set x : E | T0 x = D v x (e l) j].
  apply: (@measure_almost_everywhere_mono R E (muR r) (hmR r) _ _ _ eLoc)=> x hx.
  change (T0 x=D v x (e l) j).
  by rewrite eT -hx.
have hRef : measure_almost_everywhere (muR r) [set x : E | (fun _ : X => T0 (e i)) x = (fun _ : X => B) x].
  apply: (@measure_almost_everywhere_mono R E (muR r) (hmR r) _ _ _
    (@measure_almost_everywhere_true R E _ (hmR r))).
  by move=> x _.
exact (@giusti_10_3_weak_derivative_almost_agreement R m (Q r) (Qi r) hUM 1%N
  (gt_one_coordinate_multiindex i) T0 _ _ _ hweak hAg hRef).
Qed.
End BoundaryNormalQuadraticWeakHessian.
