(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    The signed mass, the corrected height and the two energies
    as functions of the logarithmic scale. *)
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
From OpenAI2026aer Require Import StationaryTests.
From OpenAI2026aer Require Import LocalStationarity ProjectionMass.
From OpenAI2026aer Require Import RadialKernel RadialWeights PositivePower.
From Federer Require Import NormClassZeroTopology ScalarNormExtendedEmbedding
  EuclideanDistributionMeasureContext InnerNormedTopology RadonBorelRegularity
  MeasureSupport TopologicalProductMaps FiniteInnerPairingMeasurable.
From Allard Require Import AllardLocalLimitStationary AllardImageVarifoldMaps.
From OpenAI2026aer Require Import ProjectionMass BundleIntegrals BorelJacobian VariationContinuity.
From OpenAI2026aer Require Import WeightedStationarity.
From OpenAI2026aer Require Import BundleCut.
From OpenAI2026aer Require Import RadialField TubeStationarity.
From OpenAI2026aer Require Import TubeRadialIntegral.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.
From OpenAI2026aer Require Import NearestTube NearestDifferential TangentTensor
  OperatorCalculus TangentRegularity ShapeTrace LiftField LiftNormal
  TensorDerivative MeanField RelativeDerivative LiftCurvature TiltBlock
  ShapeInverse LiftBlocks LiftEstimate LiftPointwise.

From mathcomp Require Import realfun normedtype.
From Federer Require Import MetricSubsetBackground InnerNormedTopology RealMetricBackground
  MeasureUP MeasureBasic MeasureSupport MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic MeasurePushforward
  HausdorffMeasure HomSpaceTopology.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardProjectionContinuity AllardImageVarifoldMaps.
From OpenAI2026aer Require Import TubeTilt CountIntegral ProjectionMass
  ReferenceWeight TubeJacobian ChartLocal BorelJacobian.
From OpenAI2026aer Require Import VariationContinuity ScaledVariation BundleIntegrals.
From Allard Require Import AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import RadialProjection NormalFlux NormalTrace IntegralCauchy
  WeightIdentity WeightComparison NormalError.
From OpenAI2026aer Require Import NormalTest ProjectedRadius BaseDistance RadialShape.
From Federer Require Import RadonSupport.
From OpenAI2026aer Require Import TubeMoments.
From Federer Require Import CompactSubmanifoldRectifiable RectifiableSetUP
  HausdorffClosedCoverAgreement BorelRegularMeasureUP BorelFunctionUP
  BorelFunctionBasic TopologicalBorel MeasureFiniteClosure RealExponentialUP
  RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import RadialDifferentiation MassExcess MassLinear
  RateIntegral HeightRate CutHeightRate CutMassRate SignedMassRate CutMoments.
From OpenAI2026aer Require Import MassMoments HeightMeasure TubeEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeRates.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation H := (Hom E R^o).
Variable m : nat.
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
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).
Variables (S K : set X) (k : R).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation disp := (fun x : X => x-P x).
Local Notation dz := (fun z : L => disp (pos z)).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Variables (W : set X) (s rho : X -> R) (u : X -> E).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Local Notation surface := (aer_tube_manifold tube).
Variable F : E -> Hom E E.
Hypothesis dp : is_norm_class_one_field N N U P F.
Local Notation t := (fun x : X => s (P x)).
Local Notation bdist := (fun x : X => rho (P x)).
Local Notation v := (fun x : X => F x (u (P x))).
Hypotheses (var : allard_local_varifold V)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S).
Variable p : nat.
Hypotheses (p4 : (4 <= p)%N) (kw : K `<=` W).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation Z := (base @^-1` K).
Local Notation cut := (aer_restricted_real K).
Local Notation pre := (aer_restricted_real Z).
Local Notation T0 := (fun z : L => t (pos z)).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation A0 := (fun x : X => bdist x *: v x).
Variable Y : E -> Hom E E.
Hypothesis dy : is_norm_class_one_field N N U A0 Y.
Local Notation h := (fun z : L => aer_radial_factor (inc z).2 (v (pos z))).
Local Notation z0 := (pre (fun z : L => N (dz z))).
Local Notation weight := (fun z => 2 * p%:R*(z0 z)^+2*h z).
Variable q : R.
Local Notation mass := (aer_mass_excess S (measure_pushforward P mu) Ha q).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation b z := (aer_radial_defect (inc z).2 (v (pos z))).
Local Notation r w := (exp (-w)).
Local Notation a w := (exp (m%:R*w)).
Local Notation outside w := (forall y, S y -> ~ K y -> (r w)^+2 <= s y).
Local Notation f w z := (a w*aer_phi p (r w) (T0 z)).
Local Notation g w z := (a w*aer_psi p (r w) (T0 z)).
Local Notation rr z := ((bdist (pos z))^+2).
Local Notation rate w z := (a w*(2 * p%:R)/(r w)^+2*aer_psi p.-1 (r w) (T0 z)).

(** Source for [aer_tube_values]: blueprint in:new-variables,
    eq:in:variables, and in:frequency, eq:in:horizontalidentity and
    eq:in:heightidentity. The last two values enter the derivatives
    of the mass and the height. *)
Definition aer_tube_values (w A H0 E0 R0 M J0 : R) :=
  [ /\ 0 <= E0, 0 <= R0,
    mass (fun y => (r w)^+2*(a w*aer_phi p (r w) (s y))) A,
    mass (fun y => a w*aer_psi p (r w) (s y)*(rho y)^+2) M &
    [ /\ int (fun z => (r w)^+2*(f w z * tilt z)) E0,
      int (fun z => g w z * (N (dz z))^+2 * h z) H0,
      int (fun z => g w z * rr z * b z) R0 &
      int (fun z => rate w z*T0 z*(N (dz z))^+2*h z) J0 ] ].

(** Source for [aer_tube_energies]: blueprint in:new-variables,
    eq:in:variables. Both energies are nonnegative on every scale
    at which the cutoff is supported in K. *)
Lemma aer_tube_energies :
  exists E0 R0 : R -> R, forall w, outside w ->
    [ /\ 0 <= E0 w, 0 <= R0 w,
      int (fun z => (r w)^+2*(f w z * tilt z)) (E0 w) &
      int (fun z => g w z * rr z * b z) (R0 w) ].
Proof.
have sel w : exists pair : R * R, outside w ->
    [ /\ 0 <= pair.1, 0 <= pair.2,
      int (fun z => (r w)^+2*(f w z * tilt z)) pair.1 &
      int (fun z => g w z * rr z * b z) pair.2 ].
  case: (pselect (outside w))=> out; last by exists (0,0).
  have away : forall x, U x -> ~ K (P x) -> (r w)^+2 <= t x.
    move=> x ux; exact: (out (P x) (aer_tube_range tube ux)).
  have r0 := real_exponential_positive laws (-w).
  have a0 := ltW (real_exponential_positive laws (m%:R*w)).
  have [e [e0 ei]] := aer_tube_tilt_energy tube dist dp var proper ck ks p4 r0 away a0.
  have [d [d0 di]] := aer_tube_radial_energy tube dist dp var proper ck ks p4 r0 away dy a0.
  by exists (e,d).
have [pair value] := choice sel.
by exists (fun w => (pair w).1), (fun w => (pair w).2).
Qed.

(** Source for [aer_tube_rates]: blueprint in:frequency,
    eq:in:horizontalidentity and eq:in:heightidentity. Construct one
    family of moments for the whole interval of logarithmic scales.
    The signs below correspond to increasing logarithmic scale. *)
Theorem aer_tube_rates :
  exists I J A E0 R0 M J0 : R -> R,
    aer_radial_integrals V p.-1 T0 weight I J /\
    let H0 := aer_normalised_moment m%:R I in
    forall w, outside w ->
      [ /\ aer_tube_values w (A w) (H0 w) (E0 w) (R0 w) (M w) (J0 w),
        D A w (-((2-m%:R)*A w+M w)) &
        D H0 w (-(J0 w-m%:R*H0 w)) ].
Proof.
have p3 := leq_trans (erefl true : (3 <= 4)%N) p4.
have p2 := leq_trans (erefl true : (2 <= 3)%N) p3.
have [I [J height]] := aer_tube_height_moments tube dist dp var proper ck ks p3 dy.
have [A [M sizes]] := aer_tube_mass_rate tube dist dp var proper ck ks p2 kw q.
have [E0 [R0 energy]] := aer_tube_energies.
exists I, J, A, E0, R0, M, (fun w => 2*exp (2*w)*a w*J (exp (2*w))).
split=> // H0 w out.
have [e0 d0 ei di] := energy w out.
have [ai mi da] := sizes w out.
have away : forall z, ~ Z z -> (r w)^+2 <= T0 z.
  move=> z; exact: (out (base z) (aer_tube_range tube (set_valP z))).
have [hi ji dh] := @aer_cut_height_rate R L V var.1 m p T0
  (fun z => N (dz z)) h I J w Z p3 away height.
by split=> //; split=> //; split.
Qed.
End TubeRates.
