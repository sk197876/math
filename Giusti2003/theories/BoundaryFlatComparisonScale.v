(** Giusti (2003), section 10.2, equations (10.29) and (10.31).
    The half-cube homothety transfers the trace projection bound
    without changing its constant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanRankOneOperatorPairing FiniteCoordinates CoordinateProjection EuclideanScalarCoordinateMaps
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext InnerNorm InnerMetric InnerProductUP
  HilbertFormCompactness RealMetricBackground RealNormUP NormMetric Hom
  NormDifferentialUP NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormOpenDomainLaws NormDirectionalClassLoss CurrentMapDifferential
  EllipticSystemForms EllipticSymbolOperator EllipticTestExtension EllipticCompactMinor EllipticMixedDirectionals
  SmoothCompactSet MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity RealSubsetIntegralGraph SummableRealFunctionUP
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness Bilinear
  HomCompositionDeterminant PartialFunctionBasic MeasurableFunctionUP RadialHolderExtensionPolar
  ExtendedRealOrderLimit RealErrorOrderLimit
  EllipticRadiusCutoff CompactSupportFunctionUP NormClassOneDirectionalField NormClassZeroTopology
  EuclideanCoordinateMetric NormMetricScaleContinuity EuclideanCoordinateSplit EuclideanBallVolume
  InnerNormedTopology BorelFunctionBasic BorelFunctionUP BorelRegularMeasureUP TopologicalBorel
  MeasurableIdentityCriterion MeasurableTotalBasic MeasureRestriction BorelFunctionUP
  EllipticL2SquaredIntegral EllipticGradientTestBound VectorDaniellPairingMeasurability
  FiniteMeasureBoundedNorm FiniteNormMetricPolish TotalScalarCutoff RestrictedTotalLone
  SobolevTaylorMeasurability FieldCoordinateFunctional NormHigherCurveDerivativeUP
  AdmissibleDeformationRectifiableRestriction MeasureIntegralAlmostEquality SymmetricForms LatticeL1ApproximationLaws
  SummableRealArithmetic.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundarySquareRestriction DirichletVolumeLoadPassage BoundaryMeasurableScalarProduct
  DirichletFieldMeasurability BoundaryVolumeLoad BoundaryScaledHomogeneousTrace
  BoundaryHomothetyMeasure BoundaryHalfCubeDilation BoundaryTangentialDerivativeIteration.
From Giusti2003 Require Import BoundaryFlatMinorTestIdentity BoundaryMatchingTraceSubtraction BoundaryNormalCutoffIntegral
  BoundaryFlatMinorTraceLimit BoundaryFlatMinorCutoffMoments BoundaryNormalComparisonProjection
  BoundaryNormalAffineTrace BoundaryNormalAffineTests BoundaryFlatComparisonUnitCube.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFlatComparisonScale.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation e := (@coordinate_basis R m).
Local Notation d := (@coordinate_basis R k).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation cube := (@giusti_10_20_full_cube R n).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation I W g b := (is_measure_integral (measure_restrict Leb W) (real_total_integrand g) b%:E).
Local Notation C1 f D := (is_norm_class_one_field NX NS setT f D).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation coord := (@euclidean_scalar_coordinate_map R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation rank := (@euclidean_rank_one_hom R m k).

Local Notation NH := (inner_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation mh W f := (is_measure_measurable_function (measure_restrict Leb W)
  (partial_function_total (f : E -> HT))).
Local Notation sq f := (fun x => (NH (f x))^+2).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation trace := (@giusti_10_32_flat_trace R n k).
Local Notation Lim z := (extended_order_limit (fun a => (z a)%:E) 0).
Local Notation field := (@giusti_10_29_flat_minor_field R n k).

Local Notation ST := (real_norm_metric_space GS).
Local Notation B := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G := (inner_norm_real_norm hH).
Local Notation mass := ((2:R)^+n).
Local Notation Q1 := (Q 1).
Local Notation mu := (measure_restrict Leb Q1).
Local Notation hmu := (hm Q1).
Local Notation join y := (@euclidean_join R n (y,0)).
Local Notation Meas T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).

Local Notation normal := (@giusti_10_25_normal_affine_gradient R n k).
Local Notation basisH := (@hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m) d (@coordinate_basisP R k)).
Local Notation vol := (@giusti_10_7_half_cube_volume R n 1 ltr01).

Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k (0 : S_m H R^o 2)
  (fun j => cube ((1:R)^+j*s)) 0%N u F).

Theorem giusti_10_29_flat_trace_comparison :
  exists C : R, 0 <= C /\ forall r (u : X -> Y) (F : X -> H) (L : H) b,
    0 < r -> trace u F -> mh (Q r) (fun x => F x-L) -> I (Q r) (sq (fun x => F x-L)) b ->
    exists d0, I (Q r) (sq (fun x => F x-normal (L (e ord0)))) d0 /\ d0 <= C*b.
Proof.
have [C [hC hComp]] := @giusti_10_29_unit_flat_trace_comparison R n k.
exists C; split=> // r u F L b hr hTrace hM hI.
have hRi : 0 < r^-1 by rewrite invr_gt0.
have hR : r != 0 by rewrite gt_eqF.
have hTD : TD r u F.
  split; last exact hTrace.
  move=> phi hPhi.
  apply: (measure_integral_graph_equivalent _ (@real_total_zero_integral R E (measure_restrict Leb half) (hm half)))=> x z.
  by rewrite !real_total_integrand_graph.
have [hUM _] := @giusti_10_7_half_cube_volume R n r hr.
have hSub : Q r `<=` half.
  rewrite -(@giusti_10_20_full_cube_half R n r hr).
  by move=> x [hx _].
have hFglob : exists a0, mh half F /\ I half (sq F) a0.
  destruct hTrace as (theta & p & q & ps & qs & _ & hF & _).
  by exists q.
have [z hz] := hFglob.
have [_ [w [hw _]]] := @giusti_10_3_square_moment_restrict R E H dot hH Leb hLeb half
  (Q r) hSub hUM F z hz.1 hz.2.
have hNorm := @giusti_10_7_normalize_homogeneous_trace R n k (0 : S_m H R^o 2) 1 r hr u F w
  hTD hw.
have hT : trace (fun x => r^-1*:u (r*:x)) (fun x => F (r*:x)) := hNorm.1.2.
pose T (x : E) : E := r*:x.
pose S (x : E) : E := r^-1*:x.
have eQ : T @^-1` (Q r) = Q1.
  by move: (@giusti_10_7_inverse_dilation_half_cube R n r^-1 hRi r); rewrite invrK mulVf.
have hM0 := @giusti_10_7_dilation_measurable R n r^-1 hRi (Q r) HT (fun x => F x-L) hM.
rewrite invrK -/T eQ in hM0.
have hI0 := @giusti_10_7_normalization_integral R n r hr (Q r) _ b hI.
rewrite -/T eQ in hI0.
have [d0 [hD hCap]] := @hComp (fun x => r^-1*:u (T x)) (fun x => F (T x)) L ((r^-1)^+m*b)
  hT hM0 hI0.
have hD0 := @giusti_10_7_dilation_integral R n r hr Q1 _ d0 hD.
have eQ0 : S @^-1` Q1 = Q r.
  by rewrite (@giusti_10_7_inverse_dilation_half_cube R n r hr 1) mulr1.
rewrite -/S eQ0 in hD0.
have eTS x : T (S x) = x by rewrite /T /S scalerA mulfV ?scale1r.
exists (r^+m*d0); split.
- by apply: (measure_integral_graph_equivalent _ hD0)=> x v; rewrite !real_total_integrand_graph eTS.
have h := ler_wpM2l (exprn_ge0 m (ltW hr)) hCap.
have e0 : r^+m*(C*((r^-1)^+m*b)) = C*b.
  have eP : r^+m*(r^-1)^+m = 1 by rewrite -exprMn mulfV // expr1n.
  have eF : r^+m*(C*((r^-1)^+m*b)) = (r^+m*(r^-1)^+m)*(C*b) by ring.
  by rewrite eF eP mul1r.
by rewrite e0 in h.
Qed.
End BoundaryFlatComparisonScale.
