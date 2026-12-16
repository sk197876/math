# Simon, Lectures on Geometric Measure Theory (1983)

Leon Simon, *Lectures on Geometric Measure Theory*, Proceedings of the
Centre for Mathematical Analysis, Australian National University, vol. 3,
1983.

## Section 7

The chart calculation for 7.1 splits the trace into the coordinate
divergence and the term from the chart volume. The two summands of the
Gram differential give the same trace against the symmetric inverse
Gram matrix. [TangentialChartTrace.v](theories/TangentialChartTrace.v)
The tangent projector in regular chart coordinates is determined by
the chart differential and the inverse of its Gram matrix.
[ChartTangentProjection.v](theories/ChartTangentProjection.v)

Formula (7.5′) and the pointwise split in the proof of (7.6) use Allard’s
intrinsic characterization of the mean curvature. Restriction to the
tangent projector identifies the tangential divergence of the normal
part with its negative pairing with the mean curvature.
[TangentialNormalDivergence.v](theories/TangentialNormalDivergence.v)

The chart area pullback uses Federer 3.2.5(2) with unit multiplicity.
[ChartAreaPullback.v](theories/ChartAreaPullback.v)
The compactly supported coordinate divergence in 7.2(2) integrates to
zero by the scalar directional derivative identity. Integrating the
pointwise splitting in (7.6) then gives the signed curvature term once
the tangent integral vanishes.
[TangentialDivergenceIntegral.v](theories/TangentialDivergenceIntegral.v)
On an injective chart, the tangent integral vanishes given the
pointwise identity expressing its Jacobian-weighted divergence as a
coordinate divergence. [ChartDivergenceFormula.v](theories/ChartDivergenceFormula.v)
The chart differential of the tangent part follows from the chain and
product rules. Its projected trace splits into a coordinate part and
the derivative of the chart differential in the field direction.
[ChartTangentDifferential.v](theories/ChartTangentDifferential.v) ·
[ProjectedChartDivergence.v](theories/ProjectedChartDivergence.v)
The weighted coordinate differential uses the scalar product rule
and the trace of the rank-one term.
[WeightedCoordinateDivergence.v](theories/WeightedCoordinateDivergence.v)

A field supported compactly inside the chart can be extended by zero.
Taking its coordinate derivatives proves the zero tangent integral in
the vector-field form of the weighted divergence identity. If the
first variation also vanishes, the curvature pairing integrates to
zero by subtraction.
[CompactChartFieldExtension.v](theories/CompactChartFieldExtension.v) ·
[ChartVectorDivergenceIntegral.v](theories/ChartVectorDivergenceIntegral.v) ·
[ChartMeanCurvatureIntegral.v](theories/ChartMeanCurvatureIntegral.v)

`make` builds with the Chapter 5 Federer and Allard libraries.
`make check` also runs the recursive Rocq kernel checker.
