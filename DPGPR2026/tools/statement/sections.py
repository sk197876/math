SECTIONS = [
    ('intro', 'Introduction'),
    ('theorem', 'The theorem'),
    ('dpgpr', 'Declarations of the subproject DPGPR2026'),
    ('dpdrg', 'Declarations of the subproject DPDRG2018'),
    ('allard', 'Declarations of the subproject Allard1972'),
    ('linear', 'Federer library: linear maps, inner products and norms'),
    ('multilinear', 'Federer library: tensor products, graded algebras, exterior algebra and the trace'),
    ('metric', 'Federer library: metric spaces and extended real numbers'),
    ('measure', 'Federer library: measures and integrals'),
    ('hausdorff', 'Federer library: Lebesgue measure, Hausdorff measure, densities and special functions'),
    ('calculus', 'Federer library: differentials, smooth maps, test functions and distributions'),
    ('rectifiable', 'Federer library: tangent cones and rectifiable sets'),
    ('external', 'Symbols of Rocq and MathComp'),
    ('tree', 'The dependency tree'),
]
_FED = {
 'linear': '''Hom HomInner HomInnerSealed HomInnerUP InnerProductUP InnerNorm InnerNormSealed InnerNormUP
   InnerNormInequalities RealNormUP Adjoint AdjointSealed AdjointUP EuclideanInnerProduct GrassmannAbbreviations
   HilbertFormCompactness LinearRankAtLeast LinearSubspaceRepresentationSealed LinearSubspaceRepresentationUP
   FiniteCoordinates FiniteIndependence LinearBasis ConvexHull ConvexHullSealed ConvexHullUP InnerConvex
   GrassmannSubspaces SubspaceCarrier ModuleQuotient FreeVector EuclideanRectangularAdjoint EuclideanCoordinateSplit
   EuclideanOneCoordinate EuclideanLinearMaps FiniteDualDimension FiniteOrdinalBasis OperatorNorm OperatorNormSealed
   OperatorNormUP LinearGroupSealed LinearGroupTopology InnerDual InnerDualSealed InnerDualUP InnerPolarity
   BilinearPolarity NumericalSum FamilyUpdate ContinuousMultilinearSealed ContinuousMultilinearUP
   MultilinearSuccessorArguments MultilinearArguments''',
 'multilinear': '''TensorUP TraceDefinition TraceAlgebra AlternatingSum AlternatingUnit ExteriorSealed ScalarCoefficients
   AlgebraTensor AlgebraUP AlternatingForms AlternatingProduct BoundedHom DiagonalAlgebra ExteriorAlgebraUP
   ExteriorGrading ExteriorPowers GradedAlgebra TensorFamilyUP TensorProduct ExteriorAlgebra ExteriorDiagonal
   ExteriorDirectSum GradedComponents TensorAlgebraUP UnitalGradedTensor AlternatingZero DiagonalTensor Gamma
   GradedConvolution GradedTensor GradedTensorProduct OneFormIdentification PowerWords TensorInner
   AlternatingExtension AlternatingIsomorphism Convolution GradedTensorFunctor GradedTensorLaws HomTensor
   HomogeneousSum TensorInnerSealed TensorMaps WordEvaluation ConcatenatedFamilies HomogeneousHom TensorBilinear
   TensorInnerUP TensorSealed AlternatingWords ExteriorOperatorNorm InnerExteriorPositivity TensorFamilyBinary
   TensorPowers ExteriorMaps FiniteExteriorPowers InnerExterior TensorFamilyConstruction AlternatingPairing
   GradedSums Koszul ExteriorIndices InnerExteriorSealed InnerExteriorUP EuclideanLinearJacobian''',
 'metric': '''InnerMetric InnerNormedTopology NormMetric MetricProductBackground MetricSubsetBackground
   RealMetricBackground ExtendedRealOrderTopology ExtendedSupremumUP ExtendedRealBounds ExtendedRealBoundsSealed
   ExtendedRealBoundsUP ExtendedRealPartial MetricClosedBalls MetricDiameter MetricDiameterSealed MetricDiameterUP
   PositiveRadiusLimits CoveringFamilyUP PartialMetricLipschitz ProperMapUP PartialFunctionUP PartialFunctionBasic
   PartialFunctionPostcomposition TopologicalBorel''',
 'measure': '''MeasureUP MeasureAlmostUP MeasureIntegralUP MeasurableFunctionUP MeasurePushforward
   MeasureStepIntegralIdentification MeasureStepFunctionUP MeasureRestriction RadonMeasureUP SummableRealFunctionUP
   NonnegativeSum NonnegativeSumSealed NonnegativeSumUP CaratheodoryLimitUP GeneratedBorel GeneratedBorelSealed
   BorelFamilyUP BorelFunctionUP BorelRegularMeasureUP PointMassMeasure ProductMeasureUP FunctionLatticeUP
   CompactSupportFunctionUP''',
 'hausdorff': '''HausdorffMeasure HausdorffMeasureSealed HausdorffMeasureUP HausdorffDiameterCost HausdorffLengthUP
   MetricScaleEnvelopeUP MetricDensities EuclideanBallVolume EuclideanLebesgueDimensions EuclideanLebesgue
   EuclideanLebesgueSealed EuclideanLebesgueUP LebesgueScalarMeasure LebesgueLineSealed LebesgueLineUP RealPower
   RealExponentialSealed RealExponentialUP CircularTrigonometrySealed CircularTrigonometryUP RealTrigonometryUP''',
 'calculus': '''NormRegularity RelativeClassUP NormClassHigherUP NormDifferentialUP NormClassOneUP
   NormHigherDifferentialUP RealCurveDerivativeUP RelativeDifferentialUP SmoothFunctionSpaceUP SmoothTestEvaluation
   SmoothTestSpaces SmoothFunctionSpaceLaws SmoothFunctionSupport SmoothTestSubspaces SmoothCompactSet
   DistributionVariationUP''',
 'rectifiable': '''RectifiableSetUP MeasureApproximateTangentUP TangentConeUP''',
}
_FEDMAP = {}
for _k, _v in _FED.items():
    for _n in _v.split():
        assert _n not in _FEDMAP, _n
        _FEDMAP[_n] = _k
def section_of(mp):
    lib, name = mp.split('.', 1)
    if mp == 'DPGPR.DgprTheorem16': return 'theorem'
    if lib == 'DPGPR': return 'dpgpr'
    if lib == 'DPDRG': return 'dpdrg'
    if lib == 'Allard': return 'allard'
    return _FEDMAP.get(name, 'UNASSIGNED:' + name)
