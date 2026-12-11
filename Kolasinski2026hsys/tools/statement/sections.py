SECTIONS = [
    ('intro', 'Introduction'),
    ('theorem', 'The theorem'),
    ('hsys', 'Declarations of the subproject Kolasinski2026hsys'),
    ('gt', 'Declarations of the subproject GT2001'),
    ('linear', 'Federer library: linear maps, exterior algebra and tensors'),
    ('measure', 'Federer library: measures, integrals and norms of functions'),
    ('calculus', 'Federer library: derivatives of smooth functions, test functions and distributions'),
    ('external', 'Symbols of Rocq and MathComp'),
    ('tree', 'The dependency tree'),
]
_FED = {
 'linear': '''DualityMaps EuclideanHomInnerCharts ExteriorDeterminant ExteriorHomogeneousProducts HodgeMaps
   LeftInterior LeftInteriorDegree LeftInteriorHom LinearSubspaceLiftSealed ScalarTensorContraction''',
 'measure': '''CountablyMeasurableUP MeasureAlmostUP MeasureEssentialNorm MeasureEssentialNormSealed
   MeasureEssentialNormUP MeasureExponentDomain MeasureGauge MeasureIntegralUP MeasureLpNorm MeasureLpNormSealed
   MeasureLpNormUP MeasureSubsetIntegral PartialNormPower PartialZeroExtension PartialZeroExtensionSealed
   PartialZeroExtensionUP SummableRealFunctionUP TotalScalarLpUP ExtendedPositivePower''',
 'calculus': '''DistributionDirectionalDerivative DistributionIteratedDerivative Distributions
   SmoothDirectionalDerivativeSealed SmoothDirectionalDerivativeUP SmoothFunctionDerivativesSealed
   SmoothFunctionDerivativesUP SmoothFunctionSpaceSealed SmoothTestSpaces SymmetricIndexBounds
   SymmetricMonomialTuples SymmetricMonomials SymmetricMultiIndices TestDirectionalOperator''',
}
_FEDMAP = {}
for _k, _v in _FED.items():
    for _n in _v.split():
        assert _n not in _FEDMAP, _n
        _FEDMAP[_n] = _k
def section_of(mp):
    lib, name = mp.split('.', 1)
    if mp in ('Kolasinski2026.HsysTheorem47', 'Kolasinski2026.HsysWeakSolution'): return 'theorem'
    if lib == 'Kolasinski2026': return 'hsys'
    if lib == 'GT2001': return 'gt'
    if lib == 'Federer': return _FEDMAP.get(name, 'UNASSIGNED:' + name)
    return 'UNASSIGNED:' + mp
