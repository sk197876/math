(** OpenAI (2026), Lemma 7.1. Energy comparison on the support of the restricted measure *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra Hom InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws NormDifferentialBilinearProduct
  NormDifferentialSubtraction NormDifferentialFiniteCalculus
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialScalarProduct
  NormDifferentialLocal
  NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import MeanCutoff MeanPrimitive RadiusSquare.
From Federer Require Import InnerNormTopologyAdapters.

From Federer Require Import MetricSubsetBackground FiniteCoordinates HomInner
  HomInnerCoordinates SmoothCompactSet EuclideanClosedSupportTubeNorm NormRegularityBilinear
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits LatticeL1ApproximationLaws.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardOrthogonalProjectors AllardFirstVariation AllardFirstVariationScalarProduct
  AllardLocalVarifolds AllardLocalFirstVariation AllardRadialTranslation
  AllardLocalVarifoldSimilarity AllardCompactnessStatement.
From MK2 Require Import HeightClassOneStationarity.
From OpenAI2026aer Require Import StationaryTests WeightedStationarity ProjectionMass MassLinear.
From Federer Require Import MeasureIntegralAlmostEquality MeasureRestriction RestrictedIntegralIdentity
  MeasureSubsetIntegral MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  NormRegularityLocal NormClassOneRestriction NormLinearDomainLaws NormOpenDomainLaws.
From Allard Require Import AllardRadialSmoothLocalisation.

From OpenAI2026aer Require Import FitStationaryCut.
From Federer Require Import NormFiniteLinearBound.
From OpenAI2026aer Require Import FitStationaryScalar.
From OpenAI2026aer Require Import FitStationaryCoordinates.
From OpenAI2026aer Require Import FitStationaryBase.
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import EuclideanHomOperator EuclideanHomRegularity ContinuousOperatorUP
  NormOperatorNormUP HomSpaceNormTopology LinearBasis HomInner HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth.
From OpenAI2026aer Require Import GluedOperator GluedProduct GluedJetPair
  GluedJetSubstitution OperatorCalculus.
From Federer Require Import NormRegularityFiniteSum.
From OpenAI2026aer Require Import GluedProjection.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
From Allard Require Import AllardOrthogonalProjectors.
From OpenAI2026aer Require Import FitProjectionMatrix.
From Federer Require Import EuclideanCoordinateMetric EuclideanHomCompositionBound.
From OpenAI2026aer Require Import FitBlockCoordinates.
From Allard Require Import AllardOrthogonalComplement.
From Federer Require Import MetricSubsetBackground InnerProductLaws HomInnerCoordinates.
From OpenAI2026aer Require Import RadialProjection TiltBlock.
From OpenAI2026aer Require Import FitGapEnergy FitBlockGap.
From OpenAI2026aer Require Import FitProjectedNormals FitProjectionTrace.
From OpenAI2026aer Require Import FitRowCurvature FitRowEstimate.
From OpenAI2026aer Require Import FitEnergyIntegrand FitGraphDisplacement FitHessianCoordinates
  FitRowTests FitRowAlgebra.
From OpenAI2026aer Require Import FitEnergyStationarity FitDominated FitEnergyDominated.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitEnergyCarrier.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).
Variables m l : nat.
Local Notation n := (m+l)%N.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation H := (Hom E R^o).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation var0 := (@allard_local_total_first_variation R n m U V U = 0%E).
Variable W : set X.
Variables (G K : set X).
Local Notation cut := (pos @^-1` G).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation field := (@is_norm_class_one_field R E E N N).
Hypotheses (ou : open U) (var : allard_local_varifold V) (stationary : var0)
  (ow : open W) (wg : W `<=` G) (gu : G `<=` U)
  (mg : measure_measurable V cut) (ck : compact K) (kw : K `<=` W).
Local Notation scalar := (@norm_class R E R^o N abs GN GA W).
Local Notation ds := (@has_norm_differential R E R^o N abs W).
Local Notation vanish f F := (forall x, measure_support mu x -> G x ->
  ~ K x -> f x = 0 /\ F x = 0).
Local Notation rhs f := (is_measure_integral (measure_restrict V cut)
  (real_total_integrand f) 0%E).
Local Notation Y := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation gE := (inner_norm_real_norm ip).
Local Notation Q := (Hom Y R^o).
Variables (p : Hom E Y) (a : E) (y : Y) (s : R).
Local Notation h x := (s^-1 *: (p (x-a)-y)).
Local Notation U1 := (@norm_class R Y R^o NO abs gE GA setT).
Local Notation du := (@has_norm_differential R Y R^o NO abs setT).
Local Notation low u F := (forall x, measure_support mu x -> G x ->
  ~ K x -> u (h x) = 0 /\ F (h x) = 0).
Local Notation P z b := (p (T z b)).
Hypothesis sp : 0 < s.
Local Notation Z := (R_n R l).
Local Notation ipz := (@euclidean_inner_productP R l).
Local Notation NZ := (inner_norm ipz).
Local Notation gz := (inner_norm_real_norm ipz).
Local Notation slope := (Hom Y Z).
Local Notation hess := (Hom Y slope).
Local Notation ON := (@euclidean_operator_norm R m l).
Local Notation GO := (@euclidean_operator_norm_is_norm R m l).
Variables (q : Hom E Z) (b : Z) (f : Y -> Z) (F : Y -> slope) (M : Y -> hess).
Variables (T0 : projection_grassmann R n m) (frame : mk2_8_2_projections T0 p q).
Variables (c : Y -> R) (dc : Y -> Q).
Hypotheses (cc : U1 c 1%N) (dcut : forall t, du c t (dc t)) (off : low c dc)
  (cf : norm_class gE gz setT f 1%N)
  (df : forall t, has_norm_differential NO NZ setT f t (F t))
  (cF : norm_class gE GO setT F 1%N)
  (dF : forall t, has_norm_differential NO ON setT F t (M t)).
Local Notation delta := (@aer_fit_displacement R n m p a y s l q b f).
Local Notation normal := (@aer_fit_normal_row R n m p a y s l q F).
Local Notation J r x := (hom_comp (@aer_fit_row R l r) (normal x)).
Local Notation jet x := (F (h x), M (h x)).
Local Notation plane z := (inc z).2.
Local Notation energy z := (@aer_fit_energy_row R m l p q (plane z)
  (jet (pos z)) (delta (pos z)) (dc (h (pos z))) (c (h (pos z)))).
Local Notation em := (@coordinate_basis R m).
Local Notation el := (@coordinate_basis R l).
Local Notation horiz i := (euclidean_rectangular_adjoint p (em i)).
Local Notation vert r := (euclidean_rectangular_adjoint q (el r)).
Local Notation entry := (@aer_fit_slope_entry R m l).
Local Notation carrier := [set z : L | measure_support mu (pos z) /\ G (pos z)].
Local Notation restricted := (measure_restrict V cut).
Local Notation dom := (@aer_fit_dominated R L restricted carrier).
Local Notation reference := (@aer_glued_projection R m l T0 p q frame).
Local Notation gap z := (inner_norm (@euclidean_hom_inner_productP R n n)
  (T z-reference (jet (pos z)))).
Local Notation metric z := (@aer_fit_projected_matrix R m l T0 p q frame (jet (pos z))).
Local Notation hess0 z := (@aer_fit_hessian_matrix R m l (jet (pos z))).


(** Source for [aer_fit_support_carrier]: blueprint eq:ce:moment.
    The ambient support is sufficient for all pointwise estimates
    on the restricted bundle. *)
Lemma aer_fit_support_carrier : measure_almost_everywhere restricted carrier.
Proof.
apply: (measure_null_subset var.1 _ (radon_support_complement_null var.1 var.2))
  => z [gz bad] sz.
exact (bad (conj (aer_bundle_support var sz).2 gz)).
Qed.

Variables (mass A0 K0 B0 : R) (chi : Y -> R).
Local Notation cost := (@aer_fit_energy_price R l K0 (m%:R*(m%:R*B0))).
Local Notation weight z := (chi (h (pos z))*gap z).

(** Source for [aer_fit_energy_carrier]: blueprint eq:ce:moment.
    Use the stationarity identity as a majorant for the square
    of the weighted tilt. Height, slope and curvature are only
    tested on the restricted support. *)
Theorem aer_fit_energy_carrier :
  restricted setT = mass%:E -> 0 < A0 -> 0 <= K0 ->
  (forall z, carrier z -> 0 <= chi (h (pos z)) <= 1) ->
  (forall z, carrier z -> c (h (pos z)) = chi (h (pos z))^+2) ->
  (forall z, carrier z -> NZ (delta (pos z)) <= A0) ->
  (forall z, carrier z -> forall t, `|dc (h (pos z)) t| <= 2*chi (h (pos z))*K0*NO t) ->
  (forall z, carrier z -> forall r, \tr (metric z *m hess0 z r) = 0) ->
  (forall z, carrier z -> forall r i j, `|hess0 z r i j| <= B0) ->
  dom (fun z => weight z) ((cost+1)*A0*mass) /\
  dom (fun z => (weight z)^+2) (cost*A0^+2*mass).
Proof.
move=> total ap kp bound square height cutoff minimal bd.
have zero := @aer_fit_energy_stationary R m l U V W G K ou var stationary
  ow wg gu mg ck kw p a y s sp q b f F M c dc cc dcut off cf df cF dF.
apply: (@aer_fit_energy_control R L restricted carrier (measure_restrict_is_measure var.1 cut)
  mass total (fun z => weight z) _ cost A0 ap zero)=> z cz.
rewrite exprMn (square z cz).
have [cp ca] := andP (bound z cz).
exact (@aer_fit_energy_bound R m l T0 p q frame (plane z) (jet (pos z))
  (delta (pos z)) (dc (h (pos z))) _ _ _ _ cp ca kp
  (height z cz) (cutoff z cz) (minimal z cz) (bd z cz)).
Qed.
End FitEnergyCarrier.
