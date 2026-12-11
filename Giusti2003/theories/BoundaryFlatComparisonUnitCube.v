(** Giusti (2003), section 10.2, equations (10.29) and (10.31).
    An arbitrary constant gradient comparison can be projected to
    its normal slope, with a bound in the original comparison error.
    The flat trace annihilates the compact minor pairings. *)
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
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic Bilinear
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
  DirichletFieldMeasurability BoundaryVolumeLoad.
From Giusti2003 Require Import BoundaryFlatMinorTestIdentity BoundaryMatchingTraceSubtraction BoundaryNormalCutoffIntegral
  BoundaryFlatMinorTraceLimit BoundaryFlatMinorCutoffMoments BoundaryNormalComparisonProjection
  BoundaryNormalAffineTrace BoundaryNormalAffineTests.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFlatComparisonUnitCube.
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

Local Lemma giusti_10_29_normal_comparison_only_normal (y : Y) i :
  normal y (e i) = if i == ord0 then y else 0.
Proof.
rewrite /giusti_10_25_normal_affine_gradient hom_compE /field_coordinate_functional
  /scalar_coefficient_linear_map /= /coordinate_basis ffunE [ord0 == i]eq_sym.
by case: (i == ord0); rewrite ?scale1r ?scale0r.
Qed.

Local Lemma giusti_10_29_flat_tangential_cutoff_integral
    (psi : X -> R^o) (P : X -> Hom X R^o) (i : 'I_n) (j : 'I_k) v0 :
  C1 psi P -> norm_class GX GS setT psi 2%N ->
  (forall x, ~ (cube 1) x -> P x = 0) ->
  mh Q1 (field P i j) -> I Q1 (sq (field P i j)) v0 ->
  I Q1 (fun x => P x (e (lift ord0 i))) 0.
Proof.
move=> hPsi hPsi2 hOff hM hI.
have [v [[_ hTrace] hD]] := @giusti_10_25_normal_affine_trace R n k
  (0 : S_m H R^o 2) 1 1 ltr01 (d j).
have h := @giusti_10_29_flat_minor_trace_limit R n k psi P 1 i j v (D v) v0
  ltr01 hPsi hPsi2 hOff hTrace hM hI.
have hNeg := @real_total_integral_scale R E mu hmu _ 0 (-1) h.
rewrite mulr0 in hNeg.
apply: (@measure_integral_almost_equal R E mu hmu _ _ _ hNeg).
apply: (@measure_almost_everywhere_mono R E mu hmu _ _ _
  (@measure_restrict_almost_everywhere_set R E Leb hLeb Q1))=> x hx.
exists ((P x (e (lift ord0 i)))%:E).
rewrite !real_total_integrand_graph giusti_10_29_flat_minor_pairing
  (hD x hx).2 !giusti_10_29_normal_comparison_only_normal lift_eqF eqxx !ffunE eqxx.
by rewrite mul0r mul1r sub0r mulrN mulN1r opprK.
Qed.

Theorem giusti_10_29_unit_flat_trace_comparison :
  exists C : R, 0 <= C /\ forall (u : X -> Y) (F : X -> H) (L : H) b,
    trace u F -> mh Q1 (fun x => F x-L) -> I Q1 (sq (fun x => F x-L)) b ->
    exists d0, I Q1 (sq (fun x => F x-normal (L (e ord0)))) d0 /\ d0 <= C*b.
Proof.
have [psi [P [s [B0 [hPsi [hPsi2 [hOff [hs [hS [hB0 hMoment]]]]]]]]]] :=
  @giusti_10_29_flat_minor_cutoff_moments R n k.
pose K := (mass*B0)/(s^+2).
have hMass : mu setT = mass%:E by rewrite /measure_restrict setIT vol.2 mul1r mulr1.
have hm0 : 0 <= mass by rewrite exprn_ge0 ?ler0n.
have hsN : s != 0 by rewrite lt_eqF.
have hs0 : 0 < s^+2 by rewrite exprn_even_gt0 // hsN orbT.
have hK : 0 <= K := divr_ge0 (mulr_ge0 hm0 hB0) (ltW hs0).
exists (2*(1+(m*k)%:R*K)); split.
- exact: mulr_ge0 (ler0n R 2) (addr_ge0 ler01 (mulr_ge0 (ler0n R (m*k)) hK)).
move=> u F L b hTrace hM hI.
apply: (@giusti_10_29_normal_projection_moment R n k E mu hmu mass hMass F L K b hK hM hI)=> i j.
have [hW [d0 [hD hD0]]] := hMoment i j.
have [hd0 hdB] := andP hD0.
have hT := @giusti_10_29_flat_tangential_cutoff_integral psi P i j d0 hPsi hPsi2 hOff hW hD.
have hZ := @giusti_10_29_flat_minor_trace_limit R n k psi P 1 i j u F d0
  ltr01 hPsi hPsi2 hOff hTrace hW hD.
pose ell := L (e (lift ord0 i)) j.
pose ell0 := L (e ord0) j.
have hLC := @real_total_integral_scale R E mu hmu _ s ell hS.
have hLN := @real_total_integral_scale R E mu hmu _ 0 ell0 hT.
have hL := real_total_integral_subtract hmu hLC hLN.
rewrite mulr0 subr0 in hL.
have hLC0 : I Q1 (fun x => dot (field P i j x) L) (ell*s).
  apply: (measure_integral_graph_equivalent _ hL)=> x z.
  by rewrite !real_total_integrand_graph giusti_10_29_flat_minor_pairing.
have hEq := real_total_integral_subtract hmu hZ hLC0.
rewrite sub0r in hEq.
have hI1 : I Q1 (fun x => dot (field P i j x) (F x-L)) (-(ell*s)).
  apply: (measure_integral_graph_equivalent _ hEq)=> x z.
  by rewrite !real_total_integrand_graph (bilBr (inner_bilinear hH)).
have [a [ha hA]] := @giusti_10_1_volume_load_of_square_bound R E H dot hH _ _ basisH
  mu hmu (field P i j) (fun x => F x-L) d0 b b hW hM hD hI (lexx _).
have eA := EFin_inj (measure_integral_unique ha hI1).
have hb := @total_integral_nonnegative R E mu _ _ hmu (fun x => sqr_ge0 (NH (F x-L))) hI.
rewrite lee_fin in hb.
rewrite eA normrN -(ler_sqr (normr_ge0 _) (mulr_ge0 (sqrtr_ge0 _) (sqrtr_ge0 _)))
  -normrX (ger0_norm (sqr_ge0 _)) !exprMn !sqr_sqrtr // in hA.
have h1 := le_trans hA (ler_wpM2r hb hdB).
have eRight : K*b = (mass*(B0*b))/s^+2 by rewrite /K; ring.
rewrite eRight (ler_pdivlMr _ _ hs0).
have eLeft : mass*ell^+2*s^+2 = mass*(ell^+2*s^+2) by ring.
rewrite eLeft.
exact: (@ler_wpM2l R mass hm0 _ _ h1).
Qed.
End BoundaryFlatComparisonUnitCube.
