# Kolasiński, MK2

This subproject develops the reach estimates in §3, the height
estimates in §§4–5 and the elliptic estimates in §§6–7 of Sławomir Kolasiński's *Rectifiability of every
finite order for stationary integral varifolds*. Item numbers and pages
refer to the manuscript `hor.tex`.

The [higher-order rectifiability atlas](https://sk197876.github.io/math/Kolasinski2026hor/atlas/)
maps the declarations formalising the numbered items of the paper and the results it cites,
with the statements to which they refer.

## Section 3

Lemma 3.2 uses the class-one osculating normal frame of Federer 5.4.11
and 5.4.12 and the class-two second fundamental form from Allard 2.5(1).
The derivative of the normal parametrisation is the sum of the frame
value on the varying coefficient and the frame derivative on the
fixed coefficient. The signed Allard pairing identifies the latter
with the negative of the shape endomorphism. The normal-bundle
dimension from Federer 3.1.21 gives the tangent-space equality.
[Federer 5.4](../Federer1969/docs/chapter5/5.4.md) ·
[Allard 2.5](../Allard1972/docs/section2.md) ·
[NormalBundleTangent.v](theories/NormalBundleTangent.v)

The proof applies the pairing to the fixed-coefficient normal field as
one field, which is the sum of the basis fields in the manuscript. The
ambient product is represented by two coordinate blocks, and the model
linear map is restricted to the tangent-normal product. The supremum
norm includes zero to cover the zero-dimensional tangent space. The
shape-operator estimate follows by testing the defining pairing in the
direction of its normalised output. The strict contraction gives the
injectivity of the relative differential of addition on the bundle
tangent.
[ShapeOperatorContraction.v](theories/ShapeOperatorContraction.v) ·
[NormalBundleAddition.v](theories/NormalBundleAddition.v)

The registered build checked the six new theories. The assumption audit
of their thirteen declarations reported the three permitted MathComp
assumptions. Recursive kernel checking passed for the addition theorem
and its dependencies.

Definition 3.3 uses the infimum of the positive cosine zeros. The
quarter-turn is a zero, and strict decrease on the upper semicircle
excludes every earlier positive value. The infimum is finite and twice
its value is the trigonometric half-period.
[PositiveCosineZero.v](theories/PositiveCosineZero.v)

Definition 3.4 constructs the derivative of a curve on a subset of the
real line as a partial function. Its domain requires closure membership,
a tangent cone spanning the line, and a differentiable extension on an
open neighbourhood. Federer 3.1.22 gives agreement of two extensions on
the tangent cone. The span condition then gives agreement on the line,
so the derivatives have the same value at the scalar direction one.
[DerivativeOnSubsets.v](theories/DerivativeOnSubsets.v)

Remark 3.5 identifies that derivative with Federer's relative differential
on the tangent cone. The latter sends a scalar tangent direction to that
scalar times the derivative vector. The spanning condition recovers the
vector from the relative differential.
[DerivativeOnSubsetsRelative.v](theories/DerivativeOnSubsetsRelative.v)

Definition 3.6 takes the infimum of the length integrals over Lipschitz
curves on nondegenerate compact intervals. At each interior point, the
derivative of Definition 3.4 agrees with the ordinary two-sided derivative.
Deleting the two null endpoints gives agreement almost everywhere with the
Euclidean tensor speed of Federer 3.2.46 and proves that the integral is
finite for every admissible curve. A constant curve on `[0,1]` gives zero
length for the point pairs joined by a degenerate Federer interval. This
identifies the two infima.
[IntervalDerivative.v](theories/IntervalDerivative.v) ·
[IntrinsicCurveLength.v](theories/IntrinsicCurveLength.v) ·
[IntrinsicDistance.v](theories/IntrinsicDistance.v)

Remark 3.7 proves that the intrinsic distance is finite on a connected
class-one submanifold and induces the inherited Euclidean topology.
The Euclidean chord gives the lower bound. Near each point the
class-one neighbourhood retraction sends a straight segment to an
admissible curve and supplies the upper bound.
[IntrinsicDistanceLocalComparison.v](theories/IntrinsicDistanceLocalComparison.v) ·
[IntrinsicDistanceFiniteness.v](theories/IntrinsicDistanceFiniteness.v)

The class-one approximation follows Federer 3.1.11, 3.1.20 and 4.1.2.
Regularise a Lipschitz representative on the parameter line, adjust both
endpoints by an affine term, and retract the result onto the manifold.
The velocity converges almost everywhere, and a common Lipschitz bound
allows the length integrals to converge by bounded convergence.
The resulting infimum agrees with the class-one interpretation of
do Carmo’s piecewise-curve distance for the induced Euclidean metric.
[IntrinsicCurveRetractionApproximation.v](theories/IntrinsicCurveRetractionApproximation.v) ·
[IntrinsicCurveLengthConvergence.v](theories/IntrinsicCurveLengthConvergence.v) ·
[IntrinsicDistanceClassOne.v](theories/IntrinsicDistanceClassOne.v) ·
[IntrinsicDistanceCarmo.v](theories/IntrinsicDistanceCarmo.v) ·
[Do Carmo, Chapter 7](../Carmo1992/README.md#chapter-7)

Example 3.8 identifies the intrinsic distance on the unit sphere, in
ambient dimension at least two, with the shorter central angle. The
distance is finite and at most the manuscript's \(\pi\). Its cosine is
the endpoint dot product. The do Carmo development proves the spherical
minimizing-arc conclusion by bounding the lengths of all competitors
with fine chord sums and evaluating the explicit great-circle arc.
[SphericalIntrinsicDistance.v](theories/SphericalIntrinsicDistance.v) ·
[Do Carmo, Chapters 3 and 7](../Carmo1992/README.md)

Lemma 3.9 proves all four bending estimates for a unit-speed curve of
class two relative to a compact interval. An inward tangent gives the
span required by Definition 3.4 at each endpoint. The two derivatives
are the iterates of that actual partial function. In dimension at least
two the length integral of the velocity curve places it in the spherical
cap from Example 3.8. The unit velocity is constant in dimension one.
Orthogonal decomposition bounds the transverse velocity, and the
tagged-sum fundamental theorem integrates both velocity bounds.
[CompactCurveExtension.v](theories/CompactCurveExtension.v) ·
[BendingCurveVelocity.v](theories/BendingCurveVelocity.v) ·
[BendingCurves.v](theories/BendingCurves.v)

Remark 3.10 gives the open unit-ball exclusion for a normal centre of
norm at least one. If its norm is greater than one, the strict transverse
estimate excludes the closed ball as well.
[BendingTangentBall.v](theories/BendingTangentBall.v)

Item 3.11 applies these estimates along the original curve up to
parameter \(\pi/2\). The point lies outside the open tangent unit ball
and its distance to the centre is at least one. The position bounds
also apply after recentering at the last maximum in the full bending
theorem. [BendingHalfScale.v](theories/BendingHalfScale.v)

Theorem 3.12 excludes the tangent open unit ball through parameter
\(\pi\). At the last parameter maximizing distance to the centre, the
derivative of squared distance vanishes. The translated and reflected
curves supply the two half-scale estimates with their actual
derivatives. The open and strict closed ball exclusions give the
contradiction. [BendingMaximisingParameter.v](theories/BendingMaximisingParameter.v) ·
[BendingParameterChange.v](theories/BendingParameterChange.v) ·
[BendingFullScale.v](theories/BendingFullScale.v)

Remark 3.13 is a standalone sharpness example, outside the scope of
the later arguments.

Definition 3.14 uses the actual first and second derivatives of
Definition 3.4 on a nondegenerate interval, with any choice of endpoints.
The velocity lies in the tangent plane, so Allard 2.5(1) makes the
acceleration equation independent of the local representative of the
second fundamental form. [RelativeIntervalCurve.v](theories/RelativeIntervalCurve.v) ·
[GeodesicCurves.v](theories/GeodesicCurves.v) ·
[Allard 2.5(1)](../Allard1972/theories/AllardFiniteSecondFundamentalFormUnique.v)

Corollary 3.15 excludes the open normal ball through parameter
\(\pi |v|\). For each positive parameter, restrict to the corresponding
compact interval, recenter at the initial point and rescale to unit
radius. The restriction preserves both derivatives at the endpoints.
The scaled second fundamental form gives the geodesic equation and the
unit acceleration bound used in Theorem 3.12.
[GeodesicCompactRestriction.v](theories/GeodesicCompactRestriction.v) ·
[GeodesicSimilarity.v](theories/GeodesicSimilarity.v) ·
[GeodesicTangentBall.v](theories/GeodesicTangentBall.v)

Remark 3.16 previews the proof of 3.17. Its separate codimension-one
comparison and sharpness example are unused later in the manuscript.

Corollary 3.17 bounds the second fundamental form of a graph by the
norm of its Hessian. On a finite closed base ball, local class-two
extensions give the tangent and normal planes at boundary points. The
first and second differentials of these extensions agree by continuity
from the open base ball. The graph projection formula follows from
Allard 2.5(1) and the Pythagorean identity for the graph differential.
[ReachClosedGraphForm.v](theories/ReachClosedGraphForm.v) ·
[ReachGraphCurvature.v](theories/ReachGraphCurvature.v)

For uniqueness of the nearest point, Federer 1959, 4.8(2), gives the
initial normal vector. The straight base segment bounds the shortest
length inside the compact comparison graph. The Rocq proof minimizes the
Lipschitz bound on paths with parameter interval `[0,1]`, using
Arzelà–Ascoli on the compact comparison graph, then reparametrizes by
arclength and rescales to the same unit interval. The resulting speed
is the path length. This yields the manuscript's arclength parameter
by an affine change of variable.
[NearestPointNormal.v](../Federer1959/theories/NearestPointNormal.v) ·
[ReachShortestGraph.v](theories/ReachShortestGraph.v)

The length minimizer minimizes energy by Cauchy–Schwarz. The proof uses
endpoint-fixed Lipschitz variations, which include the manuscript's
compactly supported smooth tests. For each coordinate of the weak
momentum equation, subtract the primitive of its right-hand side and
test with an endpoint-fixed primitive of the centred difference. The
resulting square integral gives the Lipschitz momentum representative.
The inverse graph metric recovers the continuous velocity. The classical
equation and quadratic endpoint extensions give the actual first and
second derivatives on the entire parameter interval. In the interior,
the acceleration is the second fundamental form applied twice to the
velocity. Continuity extends its norm bound to the endpoints. Theorem
3.12 applies to the unit-speed arclength reparametrisation through
`ReachBendingScale.mk2_3_17_bending_unit_speed`, recentering and
rescaling as in the manuscript. This excludes the second nearest point.
For an infinite base radius the graph is closed, and Federer 1959, 4.1,
gives the reach bound.
[ReachGraphWeakEquation.v](theories/ReachGraphWeakEquation.v) ·
[ReachMomentumRepresentative.v](theories/ReachMomentumRepresentative.v) ·
[ReachOfGraph.v](theories/ReachOfGraph.v) ·
[ReachDefinition.v](../Federer1959/theories/ReachDefinition.v)

## Section 4

Remark 4.1 uses the tangent and perpendicular projections on a class-two
submanifold. The tangent projector is of class one relative to the
submanifold, so its relative derivative is defined at every base point
and acts on tangent directions. The supremum defining \(\kappa_M\) uses
its values on pairs of unit directions, with the first direction
restricted to the tangent plane. Including zero gives the usual
nonnegative norm convention when there are no unit tangent vectors.
The setup keeps the assumption that \(\kappa_M\) is finite.
[AllardFiniteTangentProjector.v](../Allard1972/theories/AllardFiniteTangentProjector.v) ·
[HeightCurvatureBound.v](theories/HeightCurvatureBound.v)

Remark 4.2 identifies \(\kappa_M\) with the supremum of the norms
of Allard's second fundamental forms using Kolasiński and Menne's
Lemma 3.1. The tangent projector is self-adjoint. Its relative derivative
is self-adjoint in each differentiation direction, and its values on two
tangent directions are normal and symmetric in those directions.
[HeightCurvatureSecondForm.v](theories/HeightCurvatureSecondForm.v) ·
[HeightProjectorPairings.v](theories/HeightProjectorPairings.v) ·
[Kolasiński and Menne, Lemma 3.1](../KolasinskiMenne2017/README.md#lemma-31)

The nearest point and displacement are the two blocks of Federer's
normal graph. Near a submanifold point, nearest points on the closure
lie in the submanifold by local closedness. Addition is locally
injective on the normal bundle at the zero normal vector, giving
uniqueness there even when the global reach vanishes. The local
inverse in normal-bundle coordinates gives the class-one graph.
The first differential of the nearest-point map at a submanifold
point is the tangent projector. Differentiating its first differential
at that point gives a symmetric second differential, and on a tangent
direction it agrees with the actual relative projector differential.
The calculation differentiates the normality identity and uses that
the normal displacement vanishes at the base point.
[HeightLocalNearest.v](theories/HeightLocalNearest.v) ·
[HeightNormalGraphClass.v](theories/HeightNormalGraphClass.v) ·
[HeightNearestProjector.v](theories/HeightNearestProjector.v)

Lemma 4.4 constructs the open tube from the strict distance bounds
given by the reach and the reciprocal curvature. The reciprocal is
infinite when the curvature bound is zero. Inside the tube, the
continuous normal graph agrees locally with the class-one inverse of
normal-bundle addition. Differentiating normality yields the displayed
normal-displacement differential. The ambient inverse of identity
minus the shape operator restricts to the inverse of \(\beta\)
on the tangent plane, where the shape operator takes its values.
[HeightTube.v](theories/HeightTube.v) ·
[HeightDisplacementDifferential.v](theories/HeightDisplacementDifferential.v) ·
[Federer 1959, 4.8(4) and (13)](../Federer1959/README.md#section-4)

Remark 4.5 proves operator-norm convergence of the partial sums of the
strictly positive powers of the shape operator to the inverse-beta
correction in Lemma 4.4. The proof uses the ambient Neumann series and
restricts the inverse identity to tangent vectors after multiplication
by the shape operator.
[HeightNeumannSeries.v](theories/HeightNeumannSeries.v) ·
[HeightDisplacementSeries.v](theories/HeightDisplacementSeries.v)

Lemma 4.7 proves the printed pointwise inequality for the actual
differential of \(g=\varphi^2\alpha\) and every test-plane projector.
The proof retains the mean-curvature trace, the factor \(2A+n\kappa_M\)
and the tail \(m\kappa_M^2|\alpha|^2/(1-\kappa_M|\alpha|)\). It takes
an eigenbasis on the tangent plane in orthonormal coordinates and
passes the scalar pairing to the limit of Remark 4.5 in operator norm.
The cutoff differential bound is written by homogeneous evaluation on
vectors.
[HeightTestVectorEstimate.v](theories/HeightTestVectorEstimate.v) ·
[HeightShapeEigenbasis.v](theories/HeightShapeEigenbasis.v) ·
[HeightShapeSeriesBound.v](theories/HeightShapeSeriesBound.v) ·
[Allard 2.5 and 8.9](../Allard1972/docs/regularity.md)

Corollary 4.8 gives the stationary tilt–height inequality with the
printed constant \(2(2A+n\kappa_M)\). Convolution approximates the
actual test \(\varphi^2\alpha\) by smooth tests supported in a common
compact subset of \(G\). Uniform convergence of the derivatives and
finite mass on that compact set give vanishing of the first variation
on the class-one test. Lemma 4.7, Hölder's inequality and the two
absorption cases give the bound. The weight integral uses the
pushforward to the base and the nearest-point distance identity.

The open-domain integrals use zero extensions to the ambient bundle
and base. The theorem lists the Borel measurability and local
compact-finiteness properties of the measure on \(G\) that the proof
uses. The tilt integral is finite by compact support. The height
integral is extended real, including the case of infinite height.
[HeightTiltCorollary.v](theories/HeightTiltCorollary.v) ·
[HeightClassOneStationarity.v](theories/HeightClassOneStationarity.v) ·
[HeightTiltIntegrated.v](theories/HeightTiltIntegrated.v) ·
[HeightDistanceWeightIntegral.v](theories/HeightDistanceWeightIntegral.v)

Remark 4.9 proves the half-reach radius bound and the cylindrical
tilt–height inequality with the printed constant \((4+n)/r\).
In finite reach the normal ray through the centre of the cylinder
gives \(4r\leq\operatorname{reach}(M)\). The reach–curvature comparison
uses Federer's 4.18 on two opposite secants of the nearest-point map
and the centred second difference of its jet. Polarisation gives the
bound on the bilinear norm. The manuscript obtains the comparison
from a local graph expansion.

The cutoff is constructed by smoothing a Lipschitz ramp between
buffered cylinders. Its differential is bounded by \(r^{-1}+\varepsilon\),
which is the part of the cutoff comparison used in the estimate.
The compactly supported test fields extend by zero to the ambient
stationary varifold domain. The resulting tilt integral is restricted
to the inner closed cylinder and the height integral is enlarged to
the outer closed cylinder. Both are represented on the ambient bundle
or base by zero extension. Nonemptiness of \(M\) is explicit so that
the nearest-point hypothesis is meaningful also at infinite reach.
[HeightCylindricalTilt.v](theories/HeightCylindricalTilt.v) ·
[HeightCylinderRadiusControl.v](theories/HeightCylinderRadiusControl.v) ·
[HeightReachCurvatureBound.v](theories/HeightReachCurvatureBound.v) ·
[HeightCylinderCutoff.v](theories/HeightCylinderCutoff.v) ·
[HeightCylinderIntegrals.v](theories/HeightCylinderIntegrals.v)

## Section 5

Remark 5.2 uses Federer's inverse function theorem to reparametrise the
graph over its tangent plane. The local parameter domains are open, both
inverse-derivative identities hold there, and the derivative of the new
normal component vanishes at the origin. The class-one argument supplies
the inverse and first differentials. The class-two argument differentiates
operator inversion, applies the product rule and identifies the Hessian
at the origin with Allard's second fundamental form. The nested linear
map representing a Hessian takes its differentiation direction first.
[RegraphCoordinates.v](theories/RegraphCoordinates.v) ·
[RegraphInverseDifferential.v](theories/RegraphInverseDifferential.v) ·
[RegraphTangentGraph.v](theories/RegraphTangentGraph.v)

The original angle bound follows from Kolasiński's linear graph formula
and the derivative bound for the original graph. Corollary 4.3 is formalised
in the cited paper's subproject. The slope and curvature calculations
retain the manuscript's constants, including the sharper bound at the
origin. The two supremum formulas for the correction operator include zero
in their index sets so that zero-dimensional spaces have norm zero.
[Kolasinski2017](../Kolasinski2017/README.md) ·
[RegraphBaseAngle.v](theories/RegraphBaseAngle.v) ·
[RegraphCorrectionNorm.v](theories/RegraphCorrectionNorm.v)

The whole-graph reach estimate carries the original base plane to the
first coordinate block and applies Corollary 3.17 with infinite radius.
Distances and unique nearest points transport under the orthogonal map.
The ambient dimension in this argument is written as the sum of the base
and normal dimensions. The illustrative sine graph is omitted.
[RegraphWholeGraph.v](theories/RegraphWholeGraph.v) ·
[RegraphOrthogonalReach.v](theories/RegraphOrthogonalReach.v)

Lemma 5.3 splits squared distance in orthogonal base and normal
coordinates and differentiates it twice along a base segment. Two
applications of the scalar mean-value theorem, followed by one for the
first derivative, justify the strict convexity criterion used in the
manuscript. The result gives at most one nearest point. For the reach
bound, the Lipschitz graph of the compact base is compact. A nearest
point bounds the normal residual on all of the base by the point's
distance plus the Lipschitz constant times the base diameter.
[ConvexGraphUniqueness.v](theories/ConvexGraphUniqueness.v) ·
[ConvexGraphReach.v](theories/ConvexGraphReach.v)

The two proofs use actual jets of a chosen ambient extension. The
relative-class statement obtains an extension through Federer 3.1.22
under a Hessian bound on the local jets, as in Corollary 3.17. On a
lower-dimensional base an ambient jet can depend on the extension. The
finite diameter is obtained from the sealed extended diameter. The
empty base has infinite reach by the same definition.
[ConvexGraphLemma.v](theories/ConvexGraphLemma.v)

Lemma 5.4 compares the vertical height with the distance to the graph.
The differential of squared distance vanishes at the base coordinate of
the nearest point. Cauchy–Schwarz bounds the horizontal displacement by
the same factor as in the manuscript. The normal coordinate is carried
as a vector in the ambient orthogonal complement of the base plane.
This avoids choosing a separate basis of that complement. The two
height comparisons and the horizontal estimate keep their printed
constants.
[GraphHeightComparison.v](theories/GraphHeightComparison.v)

Corollary 5.5 constructs the two tangent projectors from the actual
derivative ranges and uses Allard 8.9(3) to bound their difference. The
operator-norm triangle inequality gives the comparison with any fixed
plane. Lipschitz continuity of the derivative on the prescribed
neighbourhood and Lemma 5.4 give the remaining bounds in the chain.
[GraphTiltProjection.v](theories/GraphTiltProjection.v) ·
[GraphTiltComparison.v](theories/GraphTiltComparison.v)

Corollary 5.6 uses the closed cylinders already defined in Section 4.
The normal slope bound extends the graph containment to the doubled
base radius. Lemma 5.4 bounds the movement from the vertical graph
point to the actual nearest point. The proof retains the intermediate
constants \(\sqrt{17}/16\), \(3/8\), and \(25/16\).
[GraphCylinderNearest.v](theories/GraphCylinderNearest.v)

## Section 6

| Item | Rocq development |
| --- | --- |
| 6.2–6.5 | The signed integral actions on Federer's compact tests are unique and commute with open-domain restriction. The actual differential of the quadratic integrand gives the constant Hilbert coefficient. [EllipticActionContinuity.v](theories/EllipticActionContinuity.v) and [EllipticActionExistence.v](theories/EllipticActionExistence.v) construct both actions on the compact test space from measurable pairings and a locally integrable majorant. [EllipticActionGrowth.v](theories/EllipticActionGrowth.v) supplies the majorant for the nonlinear action from the printed growth bound and the \(L^1\) gradient. [EllipticCoordinates.v](theories/EllipticCoordinates.v) proves the flux expansions. [EllipticDivergenceIntegral.v](theories/EllipticDivergenceIntegral.v) integrates the classical coordinate flux by parts. [EllipticDivergenceAction.v](theories/EllipticDivergenceAction.v) identifies that divergence as a density for both actions on the compact tests. [EllipticActionMeasurability.v](theories/EllipticActionMeasurability.v) proves existence of the nonlinear action from the class-one field and the printed differential growth bound, with the actual measurable weak-gradient representative. [EllipticVariableAction.v](theories/EllipticVariableAction.v) proves existence of the linear action from the measurable, locally bounded coefficient entries and the summable weak gradient. [EllipticDensityUniqueness.v](theories/EllipticDensityUniqueness.v) proves uniqueness of a supplied density up to a null set by testing each coordinate and using GT §7.3. [EllipticDivergenceDensity.v](theories/EllipticDivergenceDensity.v) obtains both almost-everywhere coordinate identities of Remark 6.4 from the classical flux differentials. [EllipticOperators.v](theories/EllipticOperators.v), [EllipticRestriction.v](theories/EllipticRestriction.v) |
| 6.6 | [NegativeNorms.v](theories/NegativeNorms.v) defines the signed supremum with the Hilbert differential length and allows the conjugate exponent to be infinite. The same unit tests bound absolute evaluations. At order minus one and exponent one, continuity of the test gradient makes the essential unit bound pointwise. |
| 6.7–6.9 | The strong ellipticity definitions and the linear and nonlinear perturbation bounds are checked. The quadratic first variation follows from the finite energy integrals. [LipschitzEnergyIntegral.v](theories/LipschitzEnergyIntegral.v) proves that the nonlinear energy has finite signed integrals on a finite-measure domain. [LipschitzEnergyEulerLagrange.v](theories/LipschitzEnergyEulerLagrange.v) constructs the distribution from the Lipschitz bound and proves 6.9(c) for the actual energy variation along each compact test. [Ellipticity.v](theories/Ellipticity.v), [EnergyComparison.v](theories/EnergyComparison.v), [NonlinearEnergyVariation.v](theories/NonlinearEnergyVariation.v) |
| 6.11–6.15 | The absorption inequality gives the uniform second-derivative constant used in 6.11. The Neumann argument proves openness, and convergence with uniformly bounded inverses gives closedness. Connectedness then proves continuation for the abstract path of operators. For 6.14, the segment integral gives an actual symmetric form with the pointwise bound in (6). The distribution identities in (4) follow from the finite actions and the segment identity. [HessianRemainderEstimate.v](theories/HessianRemainderEstimate.v) bounds the negative norm of the remainder by the squared gradient errors and derives the comparison inequality given the 6.11 adjoint estimate. The [Gilbarg–Trudinger development](../GT2001/README.md) gives the zero-trace Poincaré inequality and the essential supremum estimate for the actual weak gradient of each scalar second-order Sobolev component on a ball. [WeakProductTest.v](theories/WeakProductTest.v) and [WeakCoefficientProduct.v](theories/WeakCoefficientProduct.v) prove the weak product rule for smooth bounded coefficient entries with bounded first partials. [SmoothDirichletDensity.v](theories/SmoothDirichletDensity.v) constructs the actual signed \(L^p\) density of the linear distribution from the first and second weak derivatives in this smooth-coefficient case. [CoefficientPath.v](theories/CoefficientPath.v) constructs the printed coefficient path and bounds its entries and classical partials. [DirichletPerturbationEstimate.v](theories/DirichletPerturbationEstimate.v) proves (3) for the corresponding coordinate densities with an explicit dimension factor, from the bounds on the coefficient partials and the first and second weak derivative lengths. [LipschitzDirichletDensity.v](theories/LipschitzDirichletDensity.v) uses Gilbarg–Trudinger (7.18) for Lipschitz coefficient entries to construct the same signed density, with the original Lipschitz bound on their classical partials almost everywhere. It records the finite common representative through the coordinate divergence. [LipschitzPathPerturbation.v](theories/LipschitzPathPerturbation.v) applies (3) to the signed densities of the actual Lipschitz path and the Laplacian. The finite coordinate factor is written explicitly. The boundedness of the coefficient entries follows from the Lipschitz bound and the radius of a containing ball about a point in the domain. [DirichletSobolevSpace.v](theories/DirichletSobolevSpace.v) and [DirichletSobolevCompleteness.v](theories/DirichletSobolevCompleteness.v) construct the complete zero-trace domain with its coordinate weak derivatives. [DirichletLoadSpace.v](theories/DirichletLoadSpace.v) identifies equality of vector load classes with almost-everywhere equality. [DirichletLaplaceRepresentatives.v](theories/DirichletLaplaceRepresentatives.v) puts the solution of Menne (2012), 7.6, in that domain and proves its signed equation and coordinate bounds. [DirichletCoefficientData.v](theories/DirichletCoefficientData.v) fixes the weak coefficient partials before choosing the Sobolev unknown. [DirichletBanachPath.v](theories/DirichletBanachPath.v) applies the continuation theorem to bounded linear maps between the two spaces. [AdjointVariableTestLimit.v](theories/AdjointVariableTestLimit.v) passes both mixed pairings to limits through tests with bounded derivatives or bounded right-hand sides. [DirichletPathRepresentatives.v](theories/DirichletPathRepresentatives.v) derives the signed weak equations along the actual path. [DirichletLoadOperator.v](theories/DirichletLoadOperator.v) and [DirichletAffineOperators.v](theories/DirichletAffineOperators.v) pass the densities and the affine path to the Sobolev and load classes. [DirichletLaplaceTransfer.v](theories/DirichletLaplaceTransfer.v) identifies the solved load by uniqueness of the tested density. [DirichletLaplaceKernel.v](theories/DirichletLaplaceKernel.v) tests a zero load against compact approximants to obtain vanishing of the weak gradient, and [DirichletVanishingJets.v](theories/DirichletVanishingJets.v) obtains vanishing of the remaining coordinates. [DirichletPerturbationOnClasses.v](theories/DirichletPerturbationOnClasses.v) proves (3) for the actual maps. [DirichletMenneGradient.v](theories/DirichletMenneGradient.v) applies Menne (2013), 3.2, to the distribution represented by its signed test functional. [DirichletContinuationBounds.v](theories/DirichletContinuationBounds.v) uses (2)–(4) to obtain the uniform inverse bound and continue the affine family under those estimates. [DirichletLaplaceForwardBound.v](theories/DirichletLaplaceForwardBound.v) and [DirichletLaplaceIsomorphism.v](theories/DirichletLaplaceIsomorphism.v) give the bounded initial isomorphism and (2) on the quotient spaces. [DirichletGradientFromDensity.v](theories/DirichletGradientFromDensity.v) obtains (4) from the signed weak equation and the compact-test Poincaré estimate. [DirichletAdjointRegularity.v](theories/DirichletAdjointRegularity.v) uses Morrey, zero extension and Menne’s contraction to produce compact adjoint tests with the stated limiting gradient bound. [DirichletAdjointPairing.v](theories/DirichletAdjointPairing.v) passes both mixed energies to the limit. [AdjointBoundedDuality.v](theories/AdjointBoundedDuality.v) and [AdjointPolarTests.v](theories/AdjointPolarTests.v) give the Lebesgue duality step for bounded loads. [DirichletAffineTestTransport.v](theories/DirichletAffineTestTransport.v) and [DirichletAffineVolumeTransport.v](theories/DirichletAffineVolumeTransport.v) prove the test derivative and volume formulas for the change of variables to the unit ball. [DirichletActualContinuation.v](theories/DirichletActualContinuation.v) applies (2)–(5) to the concrete path and solves the signed adjoint equation. [DirichletUnitBallLone.v](theories/DirichletUnitBallLone.v) combines the inverse, the uniform adjoint gradient bound and bounded polar tests to obtain the unit-ball estimate. [DirichletAffineTrace.v](theories/DirichletAffineTrace.v) and [DirichletAffineNegativeNorm.v](theories/DirichletAffineNegativeNorm.v) transport the zero trace and the negative norm, giving the original-ball estimate with a nondecreasing constant in [DirichletLoneEstimate.v](theories/DirichletLoneEstimate.v). [DirichletContinuity.v](theories/DirichletContinuity.v), [HessianRemainder.v](theories/HessianRemainder.v) |
| 6.16 | The difference of the integrand differentials equals the segment integral of the Hessian. [EnergyHessianBounded.v](theories/EnergyHessianBounded.v) constructs the averaged form for each segment from the bounded actual Hessian. [EnergyHessianSlotIntegral.v](theories/EnergyHessianSlotIntegral.v) proves measurability and integrability of each slot by taking limits of continuous difference quotients. [EnergyHessianIntegrable.v](theories/EnergyHessianIntegrable.v) assembles the slot integrals into the symmetric form. [EnergyHessianSegment.v](theories/EnergyHessianSegment.v) recovers the first differential by absolute continuity along the segment. [EnergyHessianQuotientBound.v](theories/EnergyHessianQuotientBound.v) and [EnergyHessianLineIntegralContinuity.v](theories/EnergyHessianLineIntegralContinuity.v) give continuous integrals of the bounded difference quotients. [EnergyHessianAverageBorelSlot.v](theories/EnergyHessianAverageBorelSlot.v) passes to their limits, and [EnergyHessianAverageFamily.v](theories/EnergyHessianAverageFamily.v) gives Borel evaluations of the actual averaged forms in the segment parameters. [EnergyL2Passage.v](theories/EnergyL2Passage.v) proves convergence of the actual mixed energies when the comparison test gradients converge in Lebesgue \(L^2\). The reverse triangle inequality passes the gradient norms to the limit, and the pointwise lower bound on the averaged Hessian gives coercivity of the limiting energy. [NegativeNorms.v](theories/NegativeNorms.v) scales the distribution test estimate by its gradient norm, covering zero seminorm as well. [EnergyWeakComparison.v](theories/EnergyWeakComparison.v) combines these results for a sequence of actual tests satisfying the mixed-energy identity and converging in gradient norm. [VectorSobolevTrace.v](theories/VectorSobolevTrace.v) specifies the vector weak gradient and constructs the test sequence from zero trace. [EnergyWeakIdentity.v](theories/EnergyWeakIdentity.v) identifies the tested energies from the Euler–Lagrange actions. [EnergyZeroTraceComparison.v](theories/EnergyZeroTraceComparison.v) proves the comparison for an averaged Hessian with the stated bounds, segment identity and measurable energy pairings. [EnergyHessianMeasuredFields.v](theories/EnergyHessianMeasuredFields.v) proves measurability of these pairings with the actual gradients. [EnergyTestGradient.v](theories/EnergyTestGradient.v) proves square integrability of the test gradients and weak gradient differences. [EnergyBoundedHessianComparison.v](theories/EnergyBoundedHessianComparison.v) proves the comparison with the exact finite negative norm, using the zero-trace hypothesis in the sign used in the proof. [EnergyComparison.v](theories/EnergyComparison.v) |
| 6.18–6.21 | [HigherOrderEstimates.v](theories/HigherOrderEstimates.v) evaluates derivatives on the coordinate word, including the empty word. [LegendreSet.v](theories/LegendreSet.v) proves that the unit rank-one infimum gives the same coefficient set as Federer's strict lower bound. [DifferentiatedLoad.v](theories/DifferentiatedLoad.v) integrates the volume load and the flux by parts in the last coordinate. [FluxRecursion.v](theories/FluxRecursion.v) proves 6.21(a) by induction with the finite differentiability orders of 6.20. For 6.21(b), [CoordinateLeibniz.v](theories/CoordinateLeibniz.v) expands the ordered product rule over Federer’s shuffles. [FluxRecursion.v](theories/FluxRecursion.v) differentiates the coefficient–gradient product minus the flux pairing, then isolates the undifferentiated coefficient term to obtain the explicit formula for each test matrix. |
| 6.22 | Federer's `HoScaledNormLaws.ho_scaled_norm_le` proves monotonicity in the domain and weight. `HoScaledNormProduct.ho_scaled_norm_product` proves the product estimate for finite input norms. The four cited results are in [Federer §5.2](../Federer1969/docs/chapter5/5.2.md). [LegendrePlancherel.v](theories/LegendrePlancherel.v) proves the printed Legendre–Hadamard implication with the same coercivity constant. It applies the compact-smooth Parseval identity in [Grafakos2014](../Grafakos2014/README.md) to the gradient coordinates and uses the Fourier derivative identity to write the frequency energy as the two rank-one energies in the manuscript. |
| 6.24 | Both interior estimates for coefficients in the manuscript’s `W(c,M)` follow from the checked proof of Federer 5.2.14. [HigherOrderEstimates.v](theories/HigherOrderEstimates.v) |
| 6.25 | The supremum of a coordinate partial is bounded by the supremum of the preceding gradient. Applying the interior estimate gives the weighted inequality using the differentiated flux. [HigherOrderEstimates.v](theories/HigherOrderEstimates.v) |
| 6.27 | [FluxRecursion.v](theories/FluxRecursion.v) proves (e) and (f) for open domains using Federer's local difference-quotient step. With `q` the coefficient order, the solution is of class `q+1` and the flux at a word of length `p` has order `q-p`, with the stated local Hölder property and weak equation. [LinearTowerSum.v](theories/LinearTowerSum.v) derives the weighted recurrence from the interior step and binomial flux estimate, then proves its summation in (5). [CoefficientPartials.v](theories/CoefficientPartials.v) constructs the differentiated coefficient forms. [FluxProductBound.v](theories/FluxProductBound.v) proves the flux bound in (g) from scaled bounds on the partial gradients and coefficient derivatives, using the binomial count in [FluxMultiplicity.v](theories/FluxMultiplicity.v). [LinearTowerInterior.v](theories/LinearTowerInterior.v) applies 6.25 to the differentiated equation on a smaller ball. [TowerRadii.v](theories/TowerRadii.v) proves the radius and weight identities, and [TowerWordMax.v](theories/TowerWordMax.v) proves finiteness of the maxima. [LinearTowerBalls.v](theories/LinearTowerBalls.v) applies the recurrence on those balls. [TowerFullDerivative.v](theories/TowerFullDerivative.v) compares each full differential with the coordinate gradients, and [TowerSumFull.v](theories/TowerSumFull.v) restores the outer weight. [LinearTowerEstimate.v](theories/LinearTowerEstimate.v) proves (g) from the class-one solution, with coordinate bounds on the data and the dimension factor absorbed into the constant. [LinearTowerFullData.v](theories/LinearTowerFullData.v) constructs the coefficient derivatives from the class assumptions and derives the coordinate bounds from the full scaled norms specified in (g), including the exact coefficient and Hölder suprema. The smallness threshold depends only on the dimensions, ellipticity bounds and Hölder exponent. The estimate constant also depends on the differentiation order. Both constants are chosen before the domain and equation data. |
| 6.29 | [HigherOrderEstimates.v](theories/HigherOrderEstimates.v) applies the checked quantitative theorem for positive source dimension. Its interface uses upper bounds for the integrand derivatives and the flux recurrence from Federer 5.2.15. [Federer §5.2](../Federer1969/docs/chapter5/5.2.md) describes the recurrence and norm conventions. |
| 6.31 | The diagonal Hessian hypotheses give the coefficient set `W(λ/2, 2/λ)`. The original derivative-only integrand lifts with the same derivative bounds, and the zero Euler–Lagrange distribution gives the equation for 6.29. The estimate uses the original differentiation domain and the quarter-radius evaluation ball. The smallness threshold is independent of derivative order. [HomogeneousEstimate.v](theories/HomogeneousEstimate.v), [HomogeneousIntegrand.v](theories/HomogeneousIntegrand.v) |

Lemma 6.11 uses the zero-trace Poincaré and Morrey estimates of Gilbarg
and Trudinger, the Dirichlet estimates of Giusti and Menne (2012), and
the near-identity estimate in Menne (2013), Theorem 3.2. The latter is
from *Second order rectifiability of integral varifolds of locally bounded
first variation*. The manuscript applies these results to the adjoint
problem on the unit ball, then uses smooth tests with bounded gradients and
duality. The zero-trace Poincaré estimate of (7.44) is checked for
positive finite-measure Borel domains and (1<p<infty). The Morrey
estimate for the adjoint gradient on a ball is checked with a second-order Sobolev family. [DirichletLaplacianLone.v](theories/DirichletLaplacianLone.v) specialises 6.11
to the Laplace form with scaled Lipschitz bound zero, as stated in Remark 6.12.
[ComparisonLoneEstimate.v](theories/ComparisonLoneEstimate.v) proves Lemma 6.14 with the printed radius weights and the nondecreasing constant from 6.11. [ComparisonTraceEmbedding.v](theories/ComparisonTraceEmbedding.v) applies the finite-measure Hölder estimate to the zero-trace approximants. The averaged slot integrals give the pointwise remainder bound in [ComparisonHessianRemainder.v](theories/ComparisonHessianRemainder.v). [ComparisonCoefficientActions.v](theories/ComparisonCoefficientActions.v) constructs the two linear actions. The uniform Hessian bound gives measurable signed nonlinear actions, and a Lipschitz comparison differential is square integrable on the ball. The dependency ledger specifies Menne (2012), Lemmas 7.6 and
7.8, Menne (2013), Theorem 3.2, and Gilbarg–Trudinger, §7.10 and
Theorem 7.26(ii), for the 6.11 route. The two Marcinkiewicz interpolation
estimates in Giusti’s Theorems 2.12 and 2.13 and the weak John–Nirenberg
estimate in Lemma 2.3 are checked. Giusti’s Theorem 2.14 now gives the
centred and full estimates on cubes for a map additive on its
finite-moment domain. The spherical boundary change of variables, the
smooth tangential quotient bound and the geometric decay lemma used
in the Campanato argument are checked. The Dirichlet route now has the whole-ball Laplace \(W^{2,p}\)
bounds and the divergence-data estimate used by Menne (2013) for
finite \(p\ge 2\). [DirichletScalarTraceTests.v](theories/DirichletScalarTraceTests.v)
extracts smooth scalar tests from the prescribed zero-trace
representatives. [DirichletQuadraticApproximation.v](theories/DirichletQuadraticApproximation.v)
passes the finite-exponent Lebesgue error bounds to quadratic moments.
The final duality step uses bounded loads in the direction of the field and the finite Lebesgue duality theorem. The Sobolev norm used for continuation is the sum of the coordinate norms. The resulting dimension factors enter the constants in (2)–(5). The absorption threshold uses `Δ₂ + 1` in the denominator, and the final constant includes an extra unit to ensure positivity. The estimate takes a Lipschitz bound `L` with `r * L ≤ Λ`. Pointwise continuity on the ball upgrades the almost-everywhere smallness and allows the signed actions to use a Borel representative of the coefficient. Lemma 6.16 uses density in the zero-trace
Sobolev space of exponent 2 to test the energy identity.
[Gilbarg–Trudinger](../GT2001/README.md),
[Giusti](../Giusti2003/README.md), [Menne (2012)](../Menne2012/README.md),
[Menne (2013)](../Menne2013/README.md)

## Section 7

[AreaIntegrand.v](theories/AreaIntegrand.v) gives Definition 7.2 as the
square root of the sum of the squared Hilbert exterior norms.
[AreaIntegrandSmooth.v](theories/AreaIntegrandSmooth.v) derives smoothness
using the degree-zero summand and the polynomials from Federer 3.2.33.
[AreaIntegrandGraph.v](theories/AreaIntegrandGraph.v) identifies the definition
with the nonparametric area integrand and the top graph Jacobian using
[Federer 5.1.1 and 5.1.9](../Federer1969/docs/chapter5/5.1.md).
[AreaIntegrandOrigin.v](theories/AreaIntegrandOrigin.v) gives the value
one, the zero first differential, and the Euclidean Hom inner product
as the Hessian at zero in Remark 7.3. The Hessian calculation applies to
positive source dimension, as used in the approximation lemma.

[AreaIntegrandTaylorPolynomial.v](theories/AreaIntegrandTaylorPolynomial.v)
evaluates the second Taylor polynomial at the origin and bounds the
operator norm of the origin Hessian.
[AreaIntegrandModification.v](theories/AreaIntegrandModification.v)
uses [Menne's Lemma 3.21](../Menne2013/README.md) with the actual smooth
area integrand and radius \(2\eta\). It proves equality of the
integrands and their derivatives on the inner ball, the exact
quadratic exterior, and the Hessian inequalities of Lemma 7.4.
The oscillation estimate uses the explicit upper bound
\(\varepsilon/\Gamma\) supplied by continuity at the origin.

[ApproximationNorms.v](theories/ApproximationNorms.v) records the
operator and Hilbert norm comparison in Remark 7.5 directly from
Federer 1.7.9, with the dimension of the source space.


[AreaIntegrandHessianLipschitz.v](theories/AreaIntegrandHessianLipschitz.v)
proves the global Hessian bound at the start of Lemma 7.6. The third
differential vanishes on the quadratic exterior, so compactness bounds
its norm globally.


[ConvexTaylorEnergy.v](theories/ConvexTaylorEnergy.v) derives the lower
and upper quadratic bounds for the integrand's first-order Taylor
remainder.
[DirichletEnergyEstimates.v](theories/DirichletEnergyEstimates.v)
integrates these bounds and proves that a minimum in a tested
direction makes the first variation in that direction vanish.
[AreaDirichletEnergy.v](theories/AreaDirichletEnergy.v) applies the
Taylor bounds to the modified area integrand with its actual first
and second derivatives at the chosen cutoff. The energy at the zero
map is one and its first differential there vanishes. The same choice
also gives the Hessian distance to the unmodified area Hessian at zero
and the measurable differential with linear growth.
[DirichletEnergyIntegrability.v](theories/DirichletEnergyIntegrability.v)
integrates the resulting quadratic bounds for a measurable
square-integrable gradient on the original Dirichlet domain.
[DirichletGradientFields.v](theories/DirichletGradientFields.v) represents
each gradient class by a measurable field of linear maps and identifies
its squared Hilbert norm with the actual integral. The finite coordinate
pairing in [DirichletGradientFlux.v](theories/DirichletGradientFlux.v)
represents the signed first variation under the Borel and growth bounds
for the differential. [DirichletQuotientEnergy.v](theories/DirichletQuotientEnergy.v)
gives the resulting energy on almost-everywhere classes, its coercivity,
and stationarity along a line of admissible variations.
[DirichletAutonomousMinimum.v](theories/DirichletAutonomousMinimum.v)
applies Giusti’s direct method to obtain the minimizing weak gradient
and its zero-trace Sobolev correction. Compact test variations have
zero first variation. [DirichletStationaryDistribution.v](theories/DirichletStationaryDistribution.v)
transfers these scalar-coordinate test equations to the vector
Euler–Lagrange distribution in Definition 6.2.
[LipschitzBoundaryGradient.v](theories/LipschitzBoundaryGradient.v)
identifies the weak gradient of the boundary data with its Rademacher
differential almost everywhere, with Hilbert norm bounded by
`sqrt(m) Lip(g)`. [DirichletWeakGradientCoordinates.v](theories/DirichletWeakGradientCoordinates.v)
and [DirichletVectorTestAssembly.v](theories/DirichletVectorTestAssembly.v)
connect the scalar Sobolev representatives and the vector-valued
weak-gradient tests, including the compact test approximants.
[DirichletVectorTrace.v](theories/DirichletVectorTrace.v) passes
the coordinate approximations to the full vector Sobolev norm.
[AreaWeakDirichletSolution.v](theories/AreaWeakDirichletSolution.v)
chooses the modified area integrand before the ball and boundary
map and proves the weak Euler–Lagrange equation and zero-trace
condition on the original ball.
[AreaHessianFormData.v](theories/AreaHessianFormData.v) identifies
the Hessian at zero with the Laplace form of Remark 6.5 and
retains the operator-norm distance of the actual Hessian from
that form. [DirichletComparisonFactor.v](theories/DirichletComparisonFactor.v)
applies Lemma 6.16 with the printed factor three.
[AreaWeakDirichletComparison.v](theories/AreaWeakDirichletComparison.v)
gives the comparison for the original weak Dirichlet solution and
every stationary Sobolev comparison map.

[DirichletSobolevCoordinateData.v](theories/DirichletSobolevCoordinateData.v)
extracts each signed scalar weak derivative by testing the vector
equation with a single component.
[DirichletSystemStationarity.v](theories/DirichletSystemStationarity.v)
reads the stationary distribution on Menne's compact system tests.
The Hessian forms retain the actual evaluations and norms of the
multilinear slots in addition to the ellipticity bounds.

[DirichletBorelHessianData.v](theories/DirichletBorelHessianData.v)
chooses a Borel version of the weak gradient and preserves the signed first
variation and its quadratic coordinate data.
[AreaLocalWeakHessian.v](theories/AreaLocalWeakHessian.v) applies Menne
(2013), Lemma 3.6, to the actual solution on each strictly interior ball.
[AreaSobolevContinuousCoordinates.v](theories/AreaSobolevContinuousCoordinates.v)
applies Morrey to the value and gradient coordinates with the same weak
representatives. [ContinuousSobolevPlateau.v](theories/ContinuousSobolevPlateau.v)
localises the continuous scalar data and uses Giusti 3.12 to identify the
classical partials. [AreaSobolevContinuousVector.v](theories/AreaSobolevContinuousVector.v)
assembles the coordinates, so [AreaClassicalLocalSolution.v](theories/AreaClassicalLocalSolution.v)
provides class-one representatives on the strict interior balls with the
original trace and comparison conclusions.
[AreaRegularityBootstrap.v](theories/AreaRegularityBootstrap.v) applies
Federer 5.2.15(7) to the lifted integrand in Lemma 6.31 and obtains every
finite differentiability class from the half-Hölder differential and the
stationary test integral.
[AreaMenneDirichletData.v](theories/AreaMenneDirichletData.v) packages
the actual solution, Hessian slots and signed tests for a prescribed
ellipticity parameter. [AreaClassicalRepresentativeGluing.v](theories/AreaClassicalRepresentativeGluing.v)
uses uniqueness of continuous representatives and a countable ball
exhaustion to obtain one class-one representative on the original ball.
[AreaInteriorHolderLocality.v](theories/AreaInteriorHolderLocality.v)
recentres the interior estimates and gives a half-Hölder differential
near each point. [AreaRepresentativeStationarity.v](theories/AreaRepresentativeStationarity.v)
uses the stationary distribution on those smaller open sets.
[AreaSmoothRepresentative.v](theories/AreaSmoothRepresentative.v)
combines these facts with Federer 5.2.15(7) to obtain the smooth
representative on the whole open ball. [AreaDirichletAlmostAgreement.v](theories/AreaDirichletAlmostAgreement.v)
retains the Sobolev and zero-trace data and the weak equation under
these changes of representative.
[AreaRegularityCutoff.v](theories/AreaRegularityCutoff.v) constructs the
scaled cutoff supported strictly inside the half ball. Its plateau
includes the ball of radius \(3r/8\), and its first two differential
bounds use fixed positive constants in place of the printed 16 and 128.
[AreaCutoffDerivatives.v](theories/AreaCutoffDerivatives.v) gives its
actual differentiable scalar multiplier fields.
[AreaCutoffSobolevProduct.v](theories/AreaCutoffSobolevProduct.v) applies
Gilbarg–Trudinger (7.18) twice and bounds the resulting second weak
partials by the four terms in the product formula.
[AreaCutoffMorrey.v](theories/AreaCutoffMorrey.v) applies (7.42) on a
larger ball and identifies the larger-ball norm of each supported row
with its half-ball norm. Summing the coordinates gives the oscillation
estimate in the Hilbert norm on the closed half ball.
[AreaApproximationNormEstimate.v](theories/AreaApproximationNormEstimate.v)
transfers it to the scaled gradient norm on the closed quarter ball
given the mean gradient bound.
[AreaDirichletGradientBound.v](theories/AreaDirichletGradientBound.v)
uses the zero solution in the factor-three comparison, while
[AreaFiniteMassNorms.v](theories/AreaFiniteMassNorms.v) gives the finite
measure estimates used for the affine error and the boundary data.
[AreaOuterAffinePoincare.v](theories/AreaOuterAffinePoincare.v)
uses the weak endpoint of (7.45) on the original ball with the mean
gradient. [AreaDirichletAffineBound.v](theories/AreaDirichletAffineBound.v)
combines it with the original-ball energy and Menne's exact half-ball
Hessian estimate. [AreaInnerScalarAffinePoincare.v](theories/AreaInnerScalarAffinePoincare.v)
applies (7.45) to the classical first partials and then to the affine
error on the half ball. [AreaHalfBallMeanGradient.v](theories/AreaHalfBallMeanGradient.v)
bounds the norm of the mean gradient there using its integral
characterisation and the original-ball energy.
[AreaQuarterBallEstimate.v](theories/AreaQuarterBallEstimate.v)
combines the cutoff oscillation estimate and the mean gradient bound
with the printed radius powers. [AreaSchauderFinalEstimate.v](theories/AreaSchauderFinalEstimate.v)
changes the weights in the Schauder sum to the original radius and
keeps the original-ball jets on the closed sixteenth ball.

[AreaWeakAffineSolution.v](theories/AreaWeakAffineSolution.v) proves the
local regularity and the exact half-ball affine Hessian estimate for
the same Dirichlet minimizer. [AreaSmoothHessianQuantitative.v](theories/AreaSmoothHessianQuantitative.v)
identifies the classical second partials with its weak Hessian almost
everywhere. [AreaCutoffAffineComparison.v](theories/AreaCutoffAffineComparison.v)
applies both scalar Poincaré bounds and assembles the vector cutoff
estimate. [AreaFirstApproximationEstimate.v](theories/AreaFirstApproximationEstimate.v)
gives the scaled first-derivative estimate in the Hilbert and operator
norms and bounds its right-hand side by the Lipschitz bound of the
boundary data, with constants independent of the radius.

[AreaApproximation.v](theories/AreaApproximation.v) proves Lemma 7.6 for
the smooth solution on the original ball. It retains the zero trace and
the factor-three comparison, proves the area equation for tests supported
in the quarter ball, and uses 6.31 at order \(\max\{j,2\}\) for the
sum of the original derivatives on the closed sixteenth ball. The proof
uses a cutoff with a plateau up to radius \(3r/8\) and fixed derivative
bounds in place of the manuscript's numerical values. It takes each
affine intercept as the mean after subtracting the linear part, whose
mean vanishes on the centred ball.

## Section 8

[BadSetGoodScales.v](theories/BadSetGoodScales.v) proves the two strict
ball comparisons in 8.2(q) and the radius replacement by
\(2\min\{s,r\}\). It compares the displaced ball with the centred
balls of radii \(\rho/2\) and \(2\rho\) and retains the factor
\(4^{m+1}\) in the hypotheses. The statement takes the weight,
first variation and integrated tilt as measures finite on the
centred balls used in the proof. [Menne (2012)](../Menne2012/README.md)
provides the bad-set definition and the separate measurability and
covering results used by the rest of Lemma 8.2.

[BadSetBesicovitchCover.v](theories/BadSetBesicovitchCover.v) applies
Federer 2.8.9 and 2.8.14 to the witnessing closed balls in 8.2(r).
It counts the disjoint families and bounds the sum of powers by
factoring out the total available mass to the power \(\beta-1\).
[BadSetCoverMass.v](theories/BadSetCoverMass.v) adds the two covering bounds
for the shortened bad set with the manuscript's constant. It takes the
placement of the witnessing balls and the integrated squared-tilt
comparison as hypotheses. [ProjectionHilbertTilt.v](theories/ProjectionHilbertTilt.v)
proves the pointwise comparison of the Hilbert and operator norms using
Allard's equal-rank cross-projection norm identity and an orthonormal frame.
[SquaredTiltHolder.v](theories/SquaredTiltHolder.v) applies Hölder
to the tilt and the constant one under the restricted measure. It then
integrates the pointwise comparison to give the squared-tilt bound.
[Section8TiltMeasures.v](theories/Section8TiltMeasures.v) constructs the
Hilbert tilt and squared operator tilt as Radon measures.
[Section8TiltBallBound.v](theories/Section8TiltBallBound.v) identifies
their compact-set masses with the restricted integrals used in Hölder.
[Section8BadSetMass.v](theories/Section8BadSetMass.v) combines the good
scales, ball placement and two covering arguments to give the constant
in 8.2(r) for a varifold on the whole Euclidean space.
[Section8LocalBadSetMass.v](theories/Section8LocalBadSetMass.v) proves
the same estimate on the open domain of the manuscript. After (q)
shortens the witnesses, they all lie strictly inside the compact
restriction chosen for the proof. The restriction preserves the
weight, both tilt measures, the total first variation, and the upper
density at the centres. The cover is computed on that restriction and
its right-hand side is bounded by the manuscript's cylinder expression
for \(\Xi(s)\). The proof uses any positive normalization in the centred
mass-ratio hypothesis and uses finiteness of the first variation on
compact subsets, which follows from the manuscript's Radon assumption.
The registered build, source digest, recursive kernel check, and
assumption query passed for the open-domain theorem.

[Section8HoleRegions.v](theories/Section8HoleRegions.v) gives the graph
height bound in 8.2(s) using the matching distance to the repeated zero
from Menne (2010), 2.1. It places the thin cylinder in the ball of
radius \(2s\) and identifies the two inclusions in Menne’s defect
regions used by the proof. The first mass inequality still requires
Menne (2012), 5.7(7). The registered build, source digest, recursive
kernel check, and three assumption queries passed for these steps.

[Section8GraphTangentAngle.v](theories/Section8GraphTangentAngle.v) proves
8.2(u)(a) from Kolasinski (2017), Remark 4.2 and Corollary 4.3, and the
comparison of the Hilbert and operator norms. The projections \(p\),
\(q\) and their adjoints are passed together with the facts that \(T\)
fixes exactly the image of \(p^*\) and annihilates exactly the image of
\(q^*\); the projection onto a tangent plane is the one whose fixed set is
the tangent cone. The hypothesis that \(W\) is open is contained in
Federer's class one, and \(\operatorname{Lip} u\) is stated as the
Lipschitz inequality on \(W\).
[Section8FieldTiltMeasures.v](theories/Section8FieldTiltMeasures.v) extends
the tilt measures of 8.2(r) from a fixed plane to a plane field, with the
Hölder bound and the integral triangle inequality; for a constant field it
returns the earlier definitions.
[Section8GraphTangentField.v](theories/Section8GraphTangentField.v)
defines a continuous field by Federer's radial retraction onto the closed
ball of radius \(8s\); it agrees with \([\xi \mapsto
\operatorname{Tan}(\Sigma, w(p(\xi)))]\) wherever \(|p(\xi)| \le 8s\).
[Section8WitnessCoverMass.v](theories/Section8WitnessCoverMass.v) is the
covering argument of 8.2(r) for arbitrary witnessing balls and an
arbitrary tilt threshold. [Section8GeometricTilt.v](theories/Section8GeometricTilt.v)
proves 8.2(u)(b) and (c). Both statements use the actual tangent planes
of \(\Sigma\); the proofs replace them by the retracted field, which
agrees with them on every ball the proofs use. Part (c) takes
\(\Gamma = 16 m F / \gamma^2\), where \(F\) is the number of disjoint
families of the Besicovitch covering theorem in the ambient space, and
assumes \(\gamma \le 1\), as in 8.2(r); the proof of the lemma chooses
\(\varepsilon \le 1\). In (c) the first-variation alternative keeps the
threshold \(\gamma\) given by (b). The registered build, recursive kernel
check and assumption queries passed for (a), (b) and (c).

The Lipschitz bound and (s) apply the first seven conclusions of
Menne (2012), Lemma 5.7 (`menne2012_5_7`).
[Section8LemmaSetting.v](theories/Section8LemmaSetting.v) states the
hypotheses of 8.2 in the representation of 5.7 (the ambient space is
\(\mathbf R^{m+k}\), (ii) with the adjoints of \(p\) and \(q\)) and
transfers them to \(V \restriction G(U_0)\);
[Section8LipschitzBound.v](theories/Section8LipschitzBound.v) chooses
\(\varepsilon = \min\{\varepsilon_{5.7}, 1\}\) with
\(\delta_1 = \dots = \delta_4 = \delta\) and proves the Lipschitz bound
(`mk2_8_2_lipschitz_of`);
[Section8HoleEstimate.v](theories/Section8HoleEstimate.v) proves both
inequalities of (s) (`mk2_8_2_s_of`), the first from 5.7(7) and the second
from 8.2(r) with radius \(2s\);
[Section8GradientBound.v](theories/Section8GradientBound.v) proves the part
of (t) over \(\mathbf B(0,s) \setminus X\) (`mk2_8_2_t_holes_of`). In
(t), \(|Dg|^2\) is represented by a real function \(G\) with
\(0 \le G \le mL^2\). The bound over \(X \cap \mathbf B(0,s)\) uses the
pointwise estimate and coarea argument below.

[Section8GradientPointwise.v](theories/Section8GradientPointwise.v) derives
the missing pointwise bound from 5.7(5) by Menne's proof of 3.15(7)(c)(d)
(Menne 2010, p. 399, with Allard 8.9(5)): for \(\mathscr L^m\) almost all
\(x \in X\) some \(z\) over \(x\) of density at least \(1\) satisfies
\(\lVert Dg(x)\rVert^2 \le (1 + L^2) \lVert \operatorname{Tan}^m(\lVert V\rVert, z) - T\rVert^2\)
(`mk2_8_2_gradient_pointwise`); \(Dg(x)\) is taken from the linear parts of
the affine model of 5.7(5) instead of the sheets of Menne (2010), 2.5, which
gives \(1 + L^2\) in place of \(Q(1 + L^2)\).
[Section8GradientL2.v](theories/Section8GradientL2.v) proves (t)
(`mk2_8_2_t_of_area`) from 5.7 and from the area-formula step of the proof,
stated in [Section8GradientArea.v](theories/Section8GradientArea.v) as
`mk2_area_tilt_inequality`; the right side of eq:bad:gradient-good is
integrated over \(\mathbf B(0,2s)\).
[Section8GradientAreaFormula.v](theories/Section8GradientAreaFormula.v)
proves that step for every orthogonal projection
(`mk2_area_tilt_inequality_of_projection`), by the coarea formula for Borel
sets with the expansion of Federer 3.2.12 in place of the area formula, and
hence (t) from 5.7 alone (`mk2_8_2_t_of`).
[Section8Lemma.v](theories/Section8Lemma.v) proves Lemma 8.2
(`mk2_8_2`) by applying the assembly `mk2_8_2_of` to the checked Menne
(2012) approximation theorem. It chooses \(\beta\) and the constants
\(\Gamma\) of (t) and (u) so that for all \(Q\), \(L\), \(M\),
\(\delta\) some \(0 < \varepsilon \le 1\) gives the Lipschitz bound and
(q)–(u). There \(\Gamma\) in (t) is \(1 + \Gamma_t^2\) with the explicit
\(\Gamma_t^2\) of (t), \(\Gamma\) in (u)(c) is \(16 m N \gamma^{-2}\) as above,
(u)(b) uses finite values, and the proof of (u) applies with its stated
conditions on the map over \(W\) for general \(W\).

## Section 9

[DecayRadialCutoff.v](theories/DecayRadialCutoff.v) constructs the radial
cutoff of 9.2 by scaling Federer 3.1.23. Its support is contained in the
closed ball of radius \(7/4\), and the first two differential norms
have finite suprema as required for \(c_\chi\).
[DecaySetupScalars.v](theories/DecaySetupScalars.v) defines the numerical
constants of 9.2 and derives the slope and error bounds from their
defining minima.

[DecayStationaryMass.v](theories/DecayStationaryMass.v) proves
9.6(4)–(5). Allard's monotonicity formula gives the density lower
bound on every admissible closed ball. A smaller ball centred at a
point of positive integer density gives the lower bound at any
support point, by continuity in the radius and then the limit
defining the density. The theorem gives the resulting lower mass
bound for balls centred in the support.

[DecayDensityStratumPoints.v](theories/DecayDensityStratumPoints.v)
gives the density assertion in 9.6(2) for the finite compact cuts in
the proof. The density on the positive integer strata defines a partial
measurable function. Apply Federer 2.9.13 to obtain its approximate
continuity almost everywhere.
The relative mass outside the stratum tends to zero at almost every
point of the stratum. The bound on the normalised mass of the ball
then gives the convergence in (9).

[DecayTangentLebesguePoints.v](theories/DecayTangentLebesguePoints.v)
gives the tangent Lebesgue points of 9.6(8) on finite rectifiable cuts.
Use the Borel tangent representative of Allard 3.5(1)(b) and apply
Federer 2.9.9 to its distances in the compact Grassmannian.

[DecayTangentQuadraticTilt.v](theories/DecayTangentQuadraticTilt.v)
converts the Grassmannian Lebesgue-point condition to the normalised
quadratic tilt limit of 9.6. It integrates the squared projector gap
against the rectifiable varifold on the same balls. The finite-cut
statement combines this limit with the integer density stratum and
approximate tangent plane. [DecayLocalGoodPoints.v](theories/DecayLocalGoodPoints.v)
transfers these properties back to the original local varifold using
relatively compact open cuts and a countable exhaustion of the domain.

[DecayCylinderBounds.v](theories/DecayCylinderBounds.v) gives the
cylinder inclusions in 9.6 and 9.7. The squared norm splits into
its two orthogonal coordinate parts. The support height bound
gives the sharper enclosing radius in 9.6, the annulus nullity in
9.7(c), and the inclusion in 9.7(1). The concentric ball estimates
then give the mass bounds in 9.7(b), (d), and (e).

[DecayCylinderTilt.v](theories/DecayCylinderTilt.v) proves the squared
tilt comparison of 9.7(g) for the ambient varifold. The tilt measure
is carried by the support of the weight, so the support inclusion
compares it with the tilt on the ball of radius \(2s\). The module also
gives the numerical step of the first-moment estimate in 9.7(f).

[DecayTangentConeHeight.v](theories/DecayTangentConeHeight.v) proves
the cone density and support height steps of 9.6(11)–(12). Apply
Federer 3.2.16 to the compact set of directions separated from the
tangent plane. A support point outside the smaller height cone would
give a ball of positive lower mass in the larger cone, contradicting
its small density.

[DecayTranslation.v](theories/DecayTranslation.v) translates the
stationary integral varifold in 9.6. Scale-one similarity preserves
the weight, stationarity and density. The directional cone criterion
gives the equality of the approximate tangent cones.

[DecayOriginFibre.v](theories/DecayOriginFibre.v) gives the origin
conclusions of 9.10(1). Once the origin belongs to the good cylinder
and has density \(Q\), the height bound leaves only that point in the
support over zero. All other points in the fibre have zero density.
The multiplicity condition therefore gives \(0\in X\) and
\(f(0)=Q[0]\).

[DecayBarycentreExtension.v](theories/DecayBarycentreExtension.v)
proves the centred Lipschitz extension in 9.11(1) from the
approximation and origin conditions in 9.10(1). The sharp
multiple-point mean bound and Federer 2.10.43 give the extension
with Lipschitz constant at most \(Q^{-1/2}\Lambda\). Applying the
extension theorem with the least constant of the mean preserves
every Lipschitz bound on the base set, as required in 8.2(k).

[DecayLipschitzSobolev.v](theories/DecayLipschitzSobolev.v)
proves the assertion of 9.11 that the restriction of the Lipschitzian
map g to an open ball U(0, ρ) belongs to W^{1,1}. The weak gradient
of 7.6 places it in W^{1,2}, and the finite measure of the ball gives
the exponent 1 (Giusti 2003, section 3.4).

[DecayLipschitzApproximation.v](theories/DecayLipschitzApproximation.v)
assembles the common fibre map, its centred Lipschitz mean extension,
and the Menne approximation on the inner open set in 9.10. The
base set is Lebesgue measurable and the thin-cylinder mass gives
the extra hypotheses of 8.2(s). Its hole estimate yields the
(6^karepsilon
ho^k) bound from the squared tilt at (2
ho).

[DecayApproximationSetting.v](theories/DecayApproximationSetting.v)
derives the mass and domain data of 8.2 from stationary monotonicity
and the cylinder geometry. The same ball lower bound gives the
mass of the thin cylinders when the support height is at most
their relative height.

[DecayOpenRestriction.v](theories/DecayOpenRestriction.v) transfers
stationarity and preserves the weight, density and squared tilt on
the interior of the ball used in 9.10. The support of the restriction
lies in the original support and the closed ball.
[DecayCentredTilt.v](theories/DecayCentredTilt.v) uses the local mass
bound and the Cauchy–Schwarz inequality to obtain the strict centred
first-tilt condition in 8.2. Stationarity also removes the first variation
term from the hole estimate. [DecayTiltCalibration.v](theories/DecayTiltCalibration.v)
checks the numerical bounds separately for the inner and outer ranges
of radii. [DecayApproximationAssembly.v](theories/DecayApproximationAssembly.v)
collects the approximation and hole estimates under these centred
hypotheses, with constants uniform over radii and approximations.
[DecayApproximationSetup.v](theories/DecayApproximationSetup.v) derives
those centred hypotheses and the thin-cylinder mass from the standing
stationary assumptions. It bounds \(\Xi(2\rho)\) using the enclosing
ball of radius \(12\rho\) and the squared tilt assumption of 9.2.
[DecayStationaryApproximation.v](theories/DecayStationaryApproximation.v)
combines these data to give the Lipschitz approximation, measurability,
and hole bound of Lemma 9.10 for the stationary setup of 9.2. The
restriction to \(U_0\) agrees with the direct restriction of the
original varifold, as in the manuscript.

[DecayExcess.v](theories/DecayExcess.v) gives the two integration domains
and the four excesses of Definition 9.8. The total extended-real definitions
use upper integrals and accept the graph tangent field as a parameter.
For finite measurable integrands the upper integral is the ordinary
integral. The module recovers the squared tilt from the normalised
excess, and proves the monotonicity step for the height comparison of
9.14 from the domain inclusion and the pointwise distance bound.
[DecayComparisonFrame.v](theories/DecayComparisonFrame.v) identifies
the two frame isometries of 9.2 with the canonical adjoints of the
projections. [DecayComparisonHeightExcess.v](theories/DecayComparisonHeightExcess.v)
proves the domain inclusion and pointwise distance bound used for
\(\beta(M_s,T,0,s)\le\phi(s)\) in 9.14. It tests the point of the
comparison graph on the same projection fibre.
[DecayComparisonPlaneGap.v](theories/DecayComparisonPlaneGap.v) uses
Kolasiński (2017), Remark 4.2, to bound the projection gap from the
base plane by the slope of the graph tangent in 9.14.
[DecayComparisonTiltNorms.v](theories/DecayComparisonTiltNorms.v) gives
the two square-root estimates used in 9.14.
[DecayComparisonCylinderTilt.v](theories/DecayComparisonCylinderTilt.v)
applies the triangle inequality to the three plane gaps on a compact
cylinder. [DecayComparisonTiltSmall.v](theories/DecayComparisonTiltSmall.v)
evaluates it on the half-size cylinder and obtains the printed
\(c_\psi\varepsilon\) bound given the small slope of the comparison field.
[DecayComparisonHeightTiltScale.v](theories/DecayComparisonHeightTiltScale.v)
normalises the geometric tilt estimate at \(s/2\) and the height integral
at \(s\) with the constant \(C_{HT}\) in 9.2.
[DecayComparisonTiltDistance.v](theories/DecayComparisonTiltDistance.v)
uses Corollary 5.5 to bound the change in tilt between the nearest
point and the graph point on the same projection fibre.
[DecayComparisonHeightTiltIntegral.v](theories/DecayComparisonHeightTiltIntegral.v)
integrates that comparison with the geometric tilt estimate as input
and gives the scaled bound by \(C_{HT}\) times the height excess.
[DecayComparisonGeometricTilt.v](theories/DecayComparisonGeometricTilt.v)
applies Remark 4.9 at radius \(s/2\), using the reach, curvature and
nearest-point bounds of 9.13. Its tilt integral uses the tangent at the
nearest point of the cutoff graph, and its height integral uses the
outer cylinder at radius \(s\).
[DecayComparisonHeightTiltCylinder.v](theories/DecayComparisonHeightTiltCylinder.v)
uses those actual integrals and the fibrewise comparison from 5.5 to
prove the \(C_{HT}\) bound for the ambient varifold on the two cylinders.
Its hypotheses give the stationary neighbourhood and the regularity,
reach, and curvature of the smooth comparison graph.
[DecayLocalComparisonExcess.v](theories/DecayLocalComparisonExcess.v)
identifies the comparison excesses of the local varifold with the two
ambient integrals over those cylinders. [DecayLocalHeightTilt.v](theories/DecayLocalHeightTilt.v)
uses a stationary compact cut contained in the local domain to obtain
the (C_{HT}) estimate for the actual local excesses of 9.8.

[DecayComparisonGradientEnergy.v](theories/DecayComparisonGradientEnergy.v)
identifies the quadratic boundary-data energy in 9.12 with the
energy of the classical differential used in 8.2(t). Uniqueness
gives agreement almost everywhere. The open comparison ball is
contained in the closed ball of 8.2(t).

[DecayComparisonGradientTilt.v](theories/DecayComparisonGradientTilt.v)
applies this energy identity at radius (32s). The estimate in
8.2(t) bounds the gradient by the comparison tilt at (256s)
once the stationary cylinder bound for (Xi(64s)) is supplied.
[DecayComparisonTiltScale.v](theories/DecayComparisonTiltScale.v) supplies
the latter bound and the upper bound for the normalised tilt used in
9.12. The cylinder of radius \(192s\) lies inside the one defining
\(\tau(256s)\).
[DecayComparisonStationaryEnergy.v](theories/DecayComparisonStationaryEnergy.v)
combines this estimate with 8.2(t) to obtain the quadratic energy bound
for the stationary comparison boundary data at radius \(32s\).

[DecayComparisonCutoff.v](theories/DecayComparisonCutoff.v) proves the
smoothness, agreement, and support assertions for \(\tilde v_s\) in 9.11.
It also computes the differential of each rescaled cutoff derivative
field, with the factor \(s^{-1}\) from the chain rule.
[DecaySolutionPinning.v](theories/DecaySolutionPinning.v) proves the
point selection below the quadratic mean and the exact ball-volume
ratio used in 9.12. The Lipschitz estimate propagates the bound at that
point to the closed ball of radius \(4s\).
[DecaySolutionAnchor.v](theories/DecaySolutionAnchor.v) applies that
point selection and the volume ratio to the quadratic estimate in the
proof of 9.12.
[DecaySolutionDerivativeBounds.v](theories/DecaySolutionDerivativeBounds.v)
extracts the first and second derivative terms from the scaled estimates
of 7.6 on the closed balls of radii \(4s\) and \(2s\).
[DecaySolutionVectorEnergy.v](theories/DecaySolutionVectorEnergy.v)
adds the squared coordinate estimates from Gilbarg and Trudinger
(7.44), retaining the constant and the Hilbert norm of the derivative.
[DecayApproximationSheets.v](theories/DecayApproximationSheets.v) uses
the measurable sheet decomposition cited in 9.11. The number of sheets
through a point equals its multiplicity in the approximation.

The proof of Lemma 9.13 uses the first derivative of the cutoff product
and the derivative of its evaluation on a fixed vector. Both formulas
are in [DecayComparisonProductRule.v](theories/DecayComparisonProductRule.v).
[DecayComparisonProductBounds.v](theories/DecayComparisonProductBounds.v)
derives the height and differential estimates for those product formulas
on the comparison domain using the cutoff bounds and the bounds of 9.12.
[DecayComparisonDifferentialBounds.v](theories/DecayComparisonDifferentialBounds.v)
identifies those formulas with the actual differentials and extends the
estimates over the whole space using the vanishing off the cutoff support.
[DecayComparisonReach.v](theories/DecayComparisonReach.v) applies 3.17
at infinite radius in block coordinates and applies 4.2 to bound the
curvature by the norm of the second form.
[DecayComparisonCurvatureIsometry.v](theories/DecayComparisonCurvatureIsometry.v)
transfers this second-form bound through an orthogonal coordinate change.
[DecayComparisonCoordinates.v](theories/DecayComparisonCoordinates.v)
identifies that coordinate change and turns the block estimates into
the reach and curvature bounds for the comparison graph in 9.13.
[DecayComparisonChart.v](theories/DecayComparisonChart.v) obtains a
smooth tangent projection from the graph chart and its inverse base
projection. [DecayComparisonLocalGraph.v](theories/DecayComparisonLocalGraph.v)
identifies the uncut graph and comparison graph on the inner cylinder
and transfers their pointwise mean curvatures there.
[DecayComparisonWeakCurvature.v](theories/DecayComparisonWeakCurvature.v)
shows that zero integrals against all scalar tests force the vertical
curvature components to vanish where the graph Jacobian is positive.
[DecayComparisonNormal.v](theories/DecayComparisonNormal.v) shows that a
normal mean-curvature vector vanishes when its vertical projection
vanishes. This is the geometric last step of `eq:dc:minimal`.
[DecayComparisonNearest.v](theories/DecayComparisonNearest.v) proves
`eq:np-local` from the height, slope, and reach bounds. It applies
Lemma 5.4 with the point directly over the base coordinate of the given
point and obtains a base radius at most \(11s/10\).

[DecayComparisonFirstVariation.v](theories/DecayComparisonFirstVariation.v)
identifies the vertical graph variation with the area equation on the base.
[DecayComparisonTangentIntegration.v](theories/DecayComparisonTangentIntegration.v)
integrates the tangential contribution in graph coordinates with the area
Jacobian. The comparison solution is extended with a compact smooth cutoff in
[DecayComparisonSolutionExtension.v](theories/DecayComparisonSolutionExtension.v)
for the chart area formula. Its values and derivatives on the inner base
agree with those of the original solution.
[DecayComparisonMeanCurvatureData.v](theories/DecayComparisonMeanCurvatureData.v)
constructs the continuous Jacobian-weighted curvature pairing from the
smooth tangent projection. [DecayComparisonMinimalGraph.v](theories/DecayComparisonMinimalGraph.v)
proves that the area equation makes the graph minimal on the chart.
It uses the scalar compact tests in each vertical direction to recover
the zero vector from the signed divergence identity.
[DecaySolutionTraceCoordinates.v](theories/DecaySolutionTraceCoordinates.v)
projects the zero-trace comparison difference to each scalar target
coordinate for the Poincaré step of 9.12.
[DecaySolutionPoincare.v](theories/DecaySolutionPoincare.v) applies
Gilbarg–Trudinger (7.44) to the scalar coordinates and sums the
squared estimates to give the vector inequality used in 9.12.
[DecaySolutionTiltScaling.v](theories/DecaySolutionTiltScaling.v)
computes the factor (2^{3k/2}) in the derivative estimate.
[DecaySolutionSlopes.v](theories/DecaySolutionSlopes.v) takes the
first and second derivative estimates of 7.6 and the gradient bound
from 8.2 and gives the derivative and Lipschitz bounds of 9.12.
[DecayComparisonSolutionMinimal.v](theories/DecayComparisonSolutionMinimal.v)
applies the area equation to the original comparison solution and
proves its graph minimal on the four-scale ball. Given the derivative
and height bounds, [DecayComparisonCutoffGraphs.v](theories/DecayComparisonCutoffGraphs.v)
forms the cutoff graph and proves the reach, curvature, minimality and
nearest-point conclusions in 9.13.

The zero comparison in 7.6 and the Lipschitz bounds for the centred input
give the two \(L^2\) estimates used by 9.12. Apply vector Poincaré to the
zero-trace difference, restrict the integral to the ball of radius \(2s\),
and select the point used to pin the solution. The derivative estimate
then propagates that bound on the ball of radius \(4s\).
[DecaySolutionLipschitzEnergy.v](theories/DecaySolutionLipschitzEnergy.v) ·
[DecaySolutionPinningFromTrace.v](theories/DecaySolutionPinningFromTrace.v) ·
[DecayComparisonSolutionEstimates.v](theories/DecayComparisonSolutionEstimates.v)

For 9.13 the one- and two-slot evaluations of the higher differentials
give the derivatives of the solution and of the scaled cutoff. The
cutoff product rule gives the fields used in the reach, curvature and
nearest-point proof. The result uses the estimates and area equation of
the same comparison solution.
[DecayComparisonBilinearJet.v](theories/DecayComparisonBilinearJet.v) ·
[DecayComparisonDerivativeFields.v](theories/DecayComparisonDerivativeFields.v)

[DecayComparisonSolution.v](theories/DecayComparisonSolution.v) applies
7.6 to choose the solution at radius \(32s\). The modified and original
area derivatives agree at zero by 7.3 and 7.6, which admits the zero
competitor. Given the gradient estimate of 8.2, the solution satisfies
all the bounds of 9.12 and the original area equation on the ball of
radius \(8s\). The trace version also retains the boundary condition
and modified weak equation on the full comparison ball. It needs the
gradient estimate for the actual square-integrable weak differential of
the boundary value. The Dirichlet version also retains the Sobolev
data, the ordinary gradient of the boundary value almost everywhere,
and the comparison inequality (Du-g) for the later use in 9.22.
[DecayComparisonGraphFromEstimates.v](theories/DecayComparisonGraphFromEstimates.v)
passes from the joint derivative bound to the individual bounds on the
four-scale and two-scale balls and applies the cutoff graph theorem.
[DecayComparisonAtScale.v](theories/DecayComparisonAtScale.v) combines
9.12 and 9.13 at a stationary scale. It uses the actual tilt bound for
the boundary data, retains the weak comparison equation and zero trace,
and obtains the reach, curvature, minimality, and nearest-point bounds
for the cutoff of the same solution.

[DecaySheetCount.v](theories/DecaySheetCount.v) proves that restricting
each sheet to its differentiability domain leaves exactly \(Q\) active
sheets at almost every good base point in 9.15.
[DecaySheetTangent.v](theories/DecaySheetTangent.v) identifies the sheet
tangent with the varifold tangent where both have the printed dimension,
by measure domination. [DecaySheetCarrier.v](theories/DecaySheetCarrier.v)
uses the centred matching-distance estimate to place the sheets over
the base ball in the corresponding ambient cylinder.
[DecaySheetFibreMultiplicity.v](theories/DecaySheetFibreMultiplicity.v)
compares the count through an ambient point with the density on its good
fibre, with equality where all active sheets are differentiable.
[DecaySheetRectifiability.v](theories/DecaySheetRectifiability.v) proves
the measurability and rectifiability of the bounded sheet pieces and
carries null subsets of the base to Hausdorff-null unions of sheets.
[DecaySheetCanonicalCarrier.v](theories/DecaySheetCanonicalCarrier.v)
identifies the carrier of the canonical multiple point map with the
positive-density points of the good fibres. [DecaySheetUnion.v](theories/DecaySheetUnion.v)
represents this carrier by the raw sheets, proves that removal of the
nondifferentiability domains costs zero Hausdorff measure, and transfers
null base sets to null subsets of the carrier.
[DecaySheetSelection.v](theories/DecaySheetSelection.v) chooses the
countable extended selections of Menne 3.15 and removes their
nondifferentiability sets by Federer 3.1.6.
[DecaySheetMultiplicityIntegral.v](theories/DecaySheetMultiplicityIntegral.v)
integrates the count through each ambient point.
[DecaySheetVarifoldLift.v](theories/DecaySheetVarifoldLift.v) lifts the
sheet weights and the original weight through a common Borel tangent
field, so the multiplicity bound gives varifold domination.
[DecaySheetComparison.v](theories/DecaySheetComparison.v) obtains
domination by the cylindrical restriction of the original varifold.
It also proves that the good fibres are weight-measurable and that the
sheet sum has the full weight there. The common Borel tangent is used
to compare the outer measures on all sets.
[DecaySheetAtScale.v](theories/DecaySheetAtScale.v) chooses the actual
sheets of the canonical map and gives the almost-everywhere count and
the two weight conclusions for the same family.
[DecaySheetRestrictedComparison.v](theories/DecaySheetRestrictedComparison.v)
compares the carrier over a measurable restriction of the base with the
restricted sum. The carrier and the restricted sheet portions use the
same tangent field. [DecaySheetCanonicalComparison.v](theories/DecaySheetCanonicalComparison.v)
instantiates the comparison with the centred height bound to dominate
the sum over the base ball by the varifold on the matching cylinder.

[ComparisonSheetCarrierMass.v](theories/ComparisonSheetCarrierMass.v)
proves the graph Lipschitz bound in 9.3 and sums the resulting Hausdorff
measure estimates using the count \(Q\) of sheets over each base point.
[ComparisonSheetCarrier.v](theories/ComparisonSheetCarrier.v) proves
Hausdorff measurability and countable rectifiability of the union. Its
restriction over each measurable base set of finite measure is rectifiable.
[ComparisonSheetTangent.v](theories/ComparisonSheetTangent.v) identifies
the tangent of a finite-measure carrier with the graph of the sheet
differential at almost every point of the base of that sheet.
[ComparisonSheetCarrierTangents.v](theories/ComparisonSheetCarrierTangents.v)
uses an open exhaustion through the base projection to identify the
tangents of the whole carrier. [ComparisonMultiplePointCarrier.v](theories/ComparisonMultiplePointCarrier.v)
applies this to the support graph of the multiple point map and proves
rectifiability on compact subsets. [ComparisonSheetAffine.v](theories/ComparisonSheetAffine.v)
enumerates the active sheets in the approximate affine model of the
translated map. [ComparisonSheetDifferentialAgreement.v](theories/ComparisonSheetDifferentialAgreement.v)
identifies an ordinary differential of a Lipschitz extension with the
approximate differential on its sheet domain.
[ComparisonFibreTiltAlmostEverywhere.v](theories/ComparisonFibreTiltAlmostEverywhere.v)
combines the tangent and affine descriptions on the common full-measure
base, proves the squared sheet bound, and projects the high-tilt witness.
Approximate affine uniqueness identifies its slope with the slope of any
approximate affine model at that point.
[ComparisonSheetSlope.v](theories/ComparisonSheetSlope.v) applies Allard
8.9(5) to the two differential graphs. It also bounds the metric slope
of the affine multiple point by the sum of squared sheet slopes, using
the identity matching in the defining metric.
[ComparisonSheetTiltThreshold.v](theories/ComparisonSheetTiltThreshold.v)
shows that an affine slope above a given level forces one of the active
sheets to have rescaled tilt above that level, using the pointwise squared
slope estimates as inputs.
[ComparisonSheetTiltPointwise.v](theories/ComparisonSheetTiltPointwise.v)
applies Allard 8.9(5) at all the active differential graphs and gives both
the squared sum and the high-tilt conclusion on the fibre.
[ComparisonMultiplePointTranslation.v](theories/ComparisonMultiplePointTranslation.v)
translates a multiple point and its approximate affine model by the smooth
height using the matching metric.
[ComparisonDerivativeIdentities.v](theories/ComparisonDerivativeIdentities.v)
gives the identities for the average and the distance to the repeated height
used to apply 9.4 to that translated map.
[ComparisonDerivativeTilt.v](theories/ComparisonDerivativeTilt.v) proves
the two directional derivative bounds of 9.4 for the average and the
distance to zero of the translated multiple point. It uses
Kolasiński–Menne 7.5(2) for the distance and for the scalar components
of the average.
[ComparisonDistributionIntegral.v](theories/ComparisonDistributionIntegral.v)
integrates the superlevel masses by applying Federer 2.6.2 to the
positive subgraph. [ComparisonProjectedIntegral.v](theories/ComparisonProjectedIntegral.v)
compares the positive moments assuming the superlevel inclusion up to
a null set. The projection bounds each Lebesgue superlevel mass by the
corresponding Hausdorff mass of the carrier.
[ComparisonDerivativeSuperlevels.v](theories/ComparisonDerivativeSuperlevels.v)
transfers the inclusion in 9.3 to the ordinary approximate differentials
of the average and distance in 9.4.
[ComparisonVarifoldMoment.v](theories/ComparisonVarifoldMoment.v) identifies
the tangential tilt moment using Allard's set-varifold integral and obtains
the factor \((2Q)^{r/2}\) in the projected estimate. It takes the approximate
tangent agreement and the integrability of the two moments as inputs.

[DecaySheetRemainder.v](theories/DecaySheetRemainder.v) identifies the
omitted weight on measurable sets with restriction to the complement of
the good fibres when the weights agree there and the sheet sum is
supported there. [DecaySheetRemainderAtScale.v](theories/DecaySheetRemainderAtScale.v)
applies this to the actual sum, using the finite mass of the containing
compact cylinder and the measurable good fibres from 9.15.

[DecaySheetBundleRemainder.v](theories/DecaySheetBundleRemainder.v) proves
the corresponding equality on the Grassmann bundle on a finite ambient
cut. It uses domination by the ambient varifold and equality of the
weights over the measurable good fibres.

[DecayOmittedMass.v](theories/DecayOmittedMass.v) proves the splitting and
scale calculation in 9.16. It takes the bad-set and hole estimates of
8.2 and the null remainder over good fibres as inputs. The resulting
constant is the printed \(3\Delta_4\).
[DecayOmittedMassGeometry.v](theories/DecayOmittedMassGeometry.v)
applies both estimates at \(2^6s\) to the comparison graph at
\(2^{10}s\). Stationarity removes the variation term in 8.2(u)(c).
The proof uses the closed-base estimate of 8.2(s) to bound the omitted
mass and the holes over the open base in 9.16. It takes the small slope,
the finite comparison tilt integral, its normalised bound by \(\xi\),
and the good-fibre remainder properties as inputs.
[DecayGradientOutsideGood.v](theories/DecayGradientOutsideGood.v)
proves the bound \(4k\) on the squared Hilbert–Schmidt derivative of the
difference of the two comparison functions over the omitted base. Its
integrated estimate takes a measurable subset of their open common domain.
[DecaySheetTiltIntegral.v](theories/DecaySheetTiltIntegral.v) uses the
degree-zero term in the area integrand to bound the sheet Jacobian from
below by one. It applies the area formula to pass the base derivative
bound to the sheet tilt integral. [DecaySheetIntegralSum.v](theories/DecaySheetIntegralSum.v)
adds nonnegative integrals over a countable sum of sheet measures using
the superlevel identity of 9.4 and Federer 2.4.8.
[DecayGoodBaseGradient.v](theories/DecayGoodBaseGradient.v) applies 9.4 at
exponent two on the good base. It uses Federer's comparison of the Hom
and operator norms and compares the carrier integral with the integral
over the containing varifold cut, giving the factor \(2kQ\).
[DecayGradientErrorsAssembly.v](theories/DecayGradientErrorsAssembly.v)
adds the two good-base bounds, the omitted-base bounds, and the sheet
bound with the printed constant \(2^{9k+3}kQ+8kC_1\). It takes the separate
integral inequalities as inputs.

[DecaySheetVerticalSupport.v](theories/DecaySheetVerticalSupport.v)
confines the supported vertical test to the thin cylinder in 9.18 and
puts the relevant part of each sheet in the plateau of the normal cutoff.
[DecaySheetVerticalIntegrand.v](theories/DecaySheetVerticalIntegrand.v)
bounds the vertical trace by (k) times the operator norm of the base
differential. [DecaySheetFirstVariationIntegral.v](theories/DecaySheetFirstVariationIntegral.v)
uses Federer’s area formula and Menne 2.6 to pull a single measurable
sheet’s first variation back to its base.
[DecaySheetNormalCutoff.v](theories/DecaySheetNormalCutoff.v) chooses the
smooth cutoff of the normal variable with the printed radii.
[DecaySheetVerticalTest.v](theories/DecaySheetVerticalTest.v) and
[DecaySheetAmbientTest.v](theories/DecaySheetAmbientTest.v) extend the
base test by zero and form the actual ambient test. They identify its
differential on the plateau and show it vanishes outside the containing
cylinder. [DecaySheetResidualIntegral.v](theories/DecaySheetResidualIntegral.v)
subtracts the good-fibre integral and gives the omitted-mass bound from
the support and trace estimates on the residual measure.
[DecaySheetSignedIntegralSum.v](theories/DecaySheetSignedIntegralSum.v)
and [DecaySheetCompactIntegral.v](theories/DecaySheetCompactIntegral.v)
sum the signed integrals of the compact test over the sheet measures.
[DecaySheetFlux.v](theories/DecaySheetFlux.v) identifies each sheet flux
with minus the first variation under the lifted test, using the
Jacobian, tangent and differential hypotheses of the area formula.
[DecaySheetEquationDefect.v](theories/DecaySheetEquationDefect.v) applies
the cone and trace estimates to the omitted measure in the cylinder of
base radius \(2^6s\) and height \(\delta 2^6s\). The thin support bound
uses \(\varepsilon\leq 2\delta\) and \(\delta\leq 1\).
[DecaySheetVariationBound.v](theories/DecaySheetVariationBound.v)
constructs the ambient test and bounds the sum of the signed sheet
actions by the omitted mass for each base test. The statement takes the
individual sheet identifications and a bound on the test differential
as inputs.
[DecaySheetFlux.v](theories/DecaySheetFlux.v) gives the actual sheet
integral for the lifted test. The variation bound only needs stationarity
for tests supported in the two cutoffs of the lift.
[DecaySheetFluxSum.v](theories/DecaySheetFluxSum.v) constructs the actual
sheet integrals and bounds their signed sum using stationarity on the
open ball. It also recovers the area differential from the modified
integrand at the sheet slope allowed by the cutoff.
[DecaySheetVariationNorm.v](theories/DecaySheetVariationNorm.v) passes
this bound to the negative norm of 6.6. It uses the pointwise agreement
of the action on each lifted unit test with its sheet integrals.
[DecaySheetUnitTest.v](theories/DecaySheetUnitTest.v) supplies the
operator bound for a unit test of 6.6 and converts the agreement of the
first jets in 7.4 to agreement of the ordinary area and modified
differentials at small slopes.

[DecayHessianAverageError.v](theories/DecayHessianAverageError.v) freezes
the averaged Hessian of 6.14 at the comparison differential and keeps
the half factor in 9.19. [DecayHessianRemainderIntegral.v](theories/DecayHessianRemainderIntegral.v)
integrates the resulting bound against a test with gradient norm at
most one. [DecayBarycentreGradientLone.v](theories/DecayBarycentreGradientLone.v)
obtains the integrability of the barycentre gradient error from its
squared integral on the finite test ball.
[DecayEquationDefectHoles.v](theories/DecayEquationDefectHoles.v)
estimates the two actions on the omitted base by \(6\sqrt{k}\) times its
measure. [DecayEquationDefectAlgebra.v](theories/DecayEquationDefectAlgebra.v)
expands the flux on a finite good fibre using the average differential.
[DecayGoodFibreGradient.v](theories/DecayGoodFibreGradient.v) proves that
the actual barycentre differential is the mean over the active sheets at
almost every good-base point. It passes from the approximate sheet
differentials in Menne (2012), 2.3 to the ordinary differentials of the
extensions at simultaneous density points.
[DecayFibreSignedIntegral.v](theories/DecayFibreSignedIntegral.v) integrates
the pointwise sheet sum used in 9.19 when the integrals of the positive
and negative contributions have finite sums. The two nonnegative
integrals are evaluated separately before subtracting them.
[DecayGoodFibrePointwise.v](theories/DecayGoodFibrePointwise.v) computes
the sum over the active sheets in (THXg-v) from the mean differential.
[DecayGoodFibreBalance.v](theories/DecayGoodFibreBalance.v) integrates the
pointwise equation with the homogeneous comparison flux on the good base.
[DecayGoodFibreVariations.v](theories/DecayGoodFibreVariations.v) obtains
finite positive and negative sums for uniformly bounded sheet integrands
using the total mass of their bases.
[DecayGoodFibreEquation.v](theories/DecayGoodFibreEquation.v) applies the
balance to the Hessian and first differential of the modified area
integrand, using the enumeration of the actual active differentials.
[DecayGoodFibreBoundedEquation.v](theories/DecayGoodFibreBoundedEquation.v)
derives the finite variations from the unit-test bound and the sheet
slopes. Its inputs are the individual integrals on the sheet bases.
[DecaySheetRemainderFromHessian.v](theories/DecaySheetRemainderFromHessian.v)
identifies the sheet remainder with the difference of two measurable
Hessian pairings and takes its zero extension from the sheet base.
[DecaySheetQuadraticIntegral.v](theories/DecaySheetQuadraticIntegral.v)
constructs the quadratic remainder on each sheet and sums the resulting
signed integrals using the finite sum of squared gradient errors.
[DecayEquationDefectTest.v](theories/DecayEquationDefectTest.v) bounds
the signed sum of the quadratic remainders by the sum of their squared
gradient integrals and combines it with the other actions on a test.
[DecayEquationDefectScale.v](theories/DecayEquationDefectScale.v) obtains
the scaled negative norm with the printed constant from the combined
bound on unit tests.

[DecayCoincidenceFibre.v](theories/DecayCoincidenceFibre.v) finds a point
of integer density between one and \(Q-1\) above each noncoincident good
base point. [DecayCoincidence.v](theories/DecayCoincidence.v) projects
these points and adds the holes in the good base, giving the constant
\(6^k+1\) in 9.20 from the bounds of 9.7(e) and 9.10. It applies
Federer's Hausdorff measure comparison to the upper density, which
agrees with the ordinary density at the selected fibre points.

[DecayRelativeHeightGraph.v](theories/DecayRelativeHeightGraph.v) verifies
the graph and fibre conditions of Menne (2012), 5.7(8), for the comparison
graph of 9.21. [DecayRelativeHeightEstimate.v](theories/DecayRelativeHeightEstimate.v)
uses that conclusion at exponent two. It bounds the \(L^2\) norm of the
vertical error on the smaller cut by the matching-distance norm and the
printed hole term. It takes the Menne height conclusion and the nullity
of the part of the cut outside Menne's set \(H\) as hypotheses.
[DecayRelativeHeightCarrier.v](theories/DecayRelativeHeightCarrier.v)
obtains that full-weight property from stationarity, the lower mass
bound, and the bound on the first tilt. [DecayRelativeHeightMenne.v](theories/DecayRelativeHeightMenne.v)
derives Menne 5.7(8) on the restricted varifold of 9.10, transporting
the good fibres through the weight restriction and identifying the
embeddings with the adjoints of \(p\) and \(q\).
[DecayRelativeHeightScale.v](theories/DecayRelativeHeightScale.v) and
[DecayRelativeHeightFinal.v](theories/DecayRelativeHeightFinal.v)
convert the vertical \(L^2\) bound to the scaling of 9.8. The result
uses the coefficient \(Q\Gamma\), which is at most the printed
\(\max\{1,Q\Gamma\}\). The square-height integral and the hypotheses
of the estimate on the chosen cut are still explicit inputs.
[DecayRelativeHeightRestrictedCarrier.v](theories/DecayRelativeHeightRestrictedCarrier.v)
transfers the original first-variation, tilt and density bounds to
Menne's open restriction and gives full weight to \(H\) there.
[DecayRelativeHeightPhi.v](theories/DecayRelativeHeightPhi.v) constructs
the square-height integral on the small cylinder from its Lipschitz
height and finite measure. It then identifies the restricted integral
with the integral in \(\phi(s)\) against the original varifold weight.
[DecayRelativeHeight.v](theories/DecayRelativeHeight.v) proves the
estimate on the actual approximation fibres with the threshold and
hole bound from 9.10. Its inputs state the first tilt and lower mass
bounds of 9.6–9.7 and the Lipschitz bound of the comparison graph.

[DecayMatchingExtension.v](theories/DecayMatchingExtension.v) applies
Federer 2.10.44 to the matching distance on the good base in 9.22.
It gives the printed Lipschitz bound and evaluates the distance on
coincident fibres and under a change of comparison map.
[DecayMatchingWeakGradient.v](theories/DecayMatchingWeakGradient.v)
identifies every coordinate of the weak gradient of the extension with
its ordinary differential almost everywhere.
[DecayMatchingGradientIntegral.v](theories/DecayMatchingGradientIntegral.v)
uses that gradient in the split between the good base and its
complement in (ks-est). The Lipschitz bound on the complement is needed
only almost everywhere.
[DecayMatchingGradientScale.v](theories/DecayMatchingGradientScale.v)
normalises that split using the good-base square integral and its
bound by the cylinder tilt in (ip:tilt).
[DecayMatchingNormTriangle.v](theories/DecayMatchingNormTriangle.v)
integrates the matching-distance triangle inequality on the closed
good base. The boundary sphere is Lebesgue null, so the two norms on
the right can use the open ball.
[DecayInterpolationBoundedRepresentative.v](theories/DecayInterpolationBoundedRepresentative.v)
extends a bounded Lipschitz restriction with its original Lipschitz
bound for the scalar endpoint application. The representative agrees
pointwise on the ball where it is used.
[DecayNormWeakGradient.v](theories/DecayNormWeakGradient.v)
bounds the length of the scalar weak gradient of the norm of the
comparison difference by the Hilbert length of its vector differential.
[DecayInterpolationExponents.v](theories/DecayInterpolationExponents.v)
checks the exponents and obtains the two terms in (ip:k) and (ip:v)
from the unscaled form of Menne 6.3.
[DecayInterpolationMenne.v](theories/DecayInterpolationMenne.v)
chooses the scalar Menne estimate at the manuscript's exponent and
gives an explicit interpolation constant depending on the base dimension.
[DecayMatchingExtensionInterpolation.v](theories/DecayMatchingExtensionInterpolation.v)
proves (ip:k), using the coincidence-set identity in the restricted
\(L^1\) term. [DecayComparisonDifferenceInterpolation.v](theories/DecayComparisonDifferenceInterpolation.v)
proves (ip:v) by applying the scalar estimate to the length of the
comparison difference.
[DecayMatchingGradientTransfer.v](theories/DecayMatchingGradientTransfer.v)
uses almost-everywhere agreement with the ordinary differential to
identify the square integral of the weak gradient on the good base.
[DecayMatchingActualDifferential.v](theories/DecayMatchingActualDifferential.v)
chooses the ordinary differential of the matching extension by
Federer 3.1.6. Its length is measurable and bounded by the extension's
Lipschitz bound.
[DecayMatchingDerivativeSlope.v](theories/DecayMatchingDerivativeSlope.v)
and [DecayMatchingProjectedTilt.v](theories/DecayMatchingProjectedTilt.v)
apply 9.3 and the scalar part of 9.4 to the translated sheet model. The
matching-gradient superlevels are contained, up to null sets, in the
projections of the corresponding sheet tilt superlevels.
[DecayMatchingTiltMoment.v](theories/DecayMatchingTiltMoment.v)
integrates the scalar superlevel comparison and bounds the resulting
square integral by the tilt of the dominating varifold restriction.
[DecayMatchingHeightData.v](theories/DecayMatchingHeightData.v)
chooses the bounded matching extension on a neighbourhood of the
twice-radius good base.
[DecayMatchingCanonicalTiltEnergy.v](theories/DecayMatchingCanonicalTiltEnergy.v)
constructs the square integral of the matching gradient on the good base.
[DecayMatchingCylinderEnergy.v](theories/DecayMatchingCylinderEnergy.v)
bounds it by \(2Qs^m\psi(2s)^2\) using the sheets in 9.15 and the tilt of
the radius-(s) cylinder against the twice-scale comparison tangent.
[DecayMatchingHeightLp.v](theories/DecayMatchingHeightLp.v)
gives square integrability of the matching distance on the closed good
base. [DecayMatchingBaseBall.v](theories/DecayMatchingBaseBall.v) gives
the volume of the ball and uses the null sphere to identify the omitted
measures for the open and closed balls.
[DecayComparisonDifferenceBounds.v](theories/DecayComparisonDifferenceBounds.v)
gives the comparison-gradient and mean bounds (ip:Dv) and (ip:v1).
[DecayComparisonDifferenceRepresentative.v](theories/DecayComparisonDifferenceRepresentative.v)
extends the difference by zero outside the closed base ball and keeps
its values and derivative on the open ball.
[DecayComparisonDifferenceDirichlet.v](theories/DecayComparisonDifferenceDirichlet.v)
derives the Sobolev hypotheses and comparison bounds from the two
Dirichlet solutions. It restricts the larger solution to the smaller
comparison ball and identifies the two barycentre gradients almost
everywhere before applying the comparison inequality of 7.6.
[DecayInterpolationHeightAtScale.v](theories/DecayInterpolationHeightAtScale.v)
proves (ks-poincare) for the actual closed-base and ball norms from
these estimates and the good-base gradient square integral in (ip:tilt).
[DecayMatchingInterpolationOnGraphs.v](theories/DecayMatchingInterpolationOnGraphs.v)
chooses the matching extension and its differential and applies the
norm inequality to the two comparison graphs and the actual cylinder
tilt. The comparison differences and their Sobolev bounds are inputs
from the Dirichlet construction.
[DecayMatchingInterpolationDirichlet.v](theories/DecayMatchingInterpolationDirichlet.v)
supplies those inputs from the two comparison solutions with the same
modified equation. It proves (ks-poincare) for the actual norms without
requiring any separate estimates on the comparison difference.
[DecayDirichletBallData.v](theories/DecayDirichletBallData.v) transfers
the Dirichlet conditions to the norm balls used for Sobolev restriction.
[DecayDirichletComparisonAtScale.v](theories/DecayDirichletComparisonAtScale.v)
and [DecayInterpolationComparisonPair.v](theories/DecayInterpolationComparisonPair.v)
choose the comparison solutions at (s) and (2s) using 9.12, with the
same modified area integrand and the stationary tilt bounds.
[DecayMatchingComparisonProjector.v](theories/DecayMatchingComparisonProjector.v)
identifies the tangent field of the cutoff graph with the tangent of
(v_{2s}) on the base of the integration cylinder.
[DecayMatchingLocalPsi.v](theories/DecayMatchingLocalPsi.v) identifies
the cylinder integral with the local definition of (\psi(2s)).
[DecayInterpolationLocalComparison.v](theories/DecayInterpolationLocalComparison.v)
proves the local inequality for any pair of comparison solutions with
these data. [DecayInterpolationCanonicalGeometry.v](theories/DecayInterpolationCanonicalGeometry.v)
supplies the sheet domination and the complement of the coincidence set
from 9.15 and 9.20.
[DecayInterpolation.v](theories/DecayInterpolation.v) combines the
canonical data and the comparison solutions to give the inequality of
9.22 with the printed constant (4Q\Delta_5).
[DecayInterpolationCombine.v](theories/DecayInterpolationCombine.v)
adds the two interpolation estimates and the bounds on the comparison
gradients, giving the printed constant \(4Q\Delta_5\). It takes the
Menne 6.3 and integrated gradient estimates as inputs.

[DecayMeanBarycentreAction.v](theories/DecayMeanBarycentreAction.v)
constructs the distribution \(L_G(g)\) and proves finiteness of its
negative norm on the comparison ball. The weak derivative can be taken
from the larger Dirichlet solution, which has the same Sobolev datum.
[DecayMeanComparisonStationaryFamily.v](theories/DecayMeanComparisonStationaryFamily.v)
proves 9.23 for the fixed area comparison family of 9.12. The estimate
at radius \(128s\) supplies the derivative bound on the smaller balls.
The energy and mean estimates use the actual negative norm on \(64s\)
and the printed coefficient \(64K(C)\max\{1,17C\}\).

[DecayCommonComparisonAtScale.v](theories/DecayCommonComparisonAtScale.v)
supplies the slope and pinning bounds of 9.12 for a member of this
family. The pair formulation in
[DecayInterpolation.v](theories/DecayInterpolation.v) uses those members
at \(s\) and \(2s\).
[DecayHeightGradientAtScales.v](theories/DecayHeightGradientAtScales.v)
restricts the gradient from \(64s\) to \(32s\) and identifies its larger
comparison energy and distribution using the common barycentre derivative.
[DecayHeightTiltAgreement.v](theories/DecayHeightTiltAgreement.v) shows
that the cylindrical tilt depends only on the tangent on the projected
cylinder. [DecayHeightNormalisation.v](theories/DecayHeightNormalisation.v)
and [DecayHeightFromComparisonNorms.v](theories/DecayHeightFromComparisonNorms.v)
carry out the square-root normalisations and substitutions in 9.24.
[DecayCommonComparisonField.v](theories/DecayCommonComparisonField.v)
supplies the derivative on the interior ball and the tangent field of
the cutoff graph used in 9.17.
[DecayHeightLocalComparison.v](theories/DecayHeightLocalComparison.v)
applies the substitutions to the original vertical height and fibre
norms. [DecayHeightCommonFamily.v](theories/DecayHeightCommonFamily.v)
uses the solutions at \(s\), \(2s\) and \(128s\) from the family of
9.23. It takes the prior mass, squared gradient, defect, tilt and
relative-height bounds on this family as inputs.
[DecayComparisonExcessFamily.v](theories/DecayComparisonExcessFamily.v)
chooses the cutoff tangent field of 9.11 at every scale and defines the
tilt supremum. [DecayHeightRelativeComparison.v](theories/DecayHeightRelativeComparison.v)
applies 9.21 to the comparison at \(s\).
[DecayHeightSheetDefect.v](theories/DecayHeightSheetDefect.v)
uses one canonical family of sheets for 9.17 and 9.19.
[DecayHeightCutTilt.v](theories/DecayHeightCutTilt.v) identifies the
cylindrical tilt with its restriction and its tangent-field integral.
[DecayHeightDefectCut.v](theories/DecayHeightDefectCut.v) carries the
energy and defect estimates back to the original local varifold.
[DecayHeightOmittedMass.v](theories/DecayHeightOmittedMass.v) proves
the omitted-mass bound of 9.16 with the same tangent field that defines
the tilt supremum, using the comparison map at \(2^{10}s\).
[DecayVerticalHeight.v](theories/DecayVerticalHeight.v) proves 9.24
under the hypotheses of the comparison setup. It takes the uniform
tilt bound supplied by 9.14, uses one comparison family at all the
stated scales, and gives the printed coefficient for the bound on
\(\phi(s)\).

The local form of 9.24 uses finite weight on the open ball in 9.2.
[DecayBetaRestriction.v](theories/DecayBetaRestriction.v) identifies the
height excess of that restriction with the original height excess on
cylinders contained in the ball, using the upper integral of 9.8.

[DecaySupremum.v](theories/DecaySupremum.v) proves the last supremum
comparison of 9.25. It takes the pointwise height estimate of 9.24 and
the comparison with \(\xi\) from 9.14 as inputs, together with a uniform
bound for the normalised height. It chooses the printed radius
\(\min\{1,2^{-20}r_0\}\) and derives the contraction with dilation
\(2^{20}\).
[DecayContractionParameters.v](theories/DecayContractionParameters.v)
chooses the height parameter and then the tilt tolerance as in 9.25.
It uses the resulting pointwise bound in the supremum argument.
[DecayComparisonExcessSupremum.v](theories/DecayComparisonExcessSupremum.v)
passes from the two pointwise comparison-tilt bounds of 9.14 to the
bounds on \(\xi\) in the proof of 9.25.
[DecayCommonComparisonDerivatives.v](theories/DecayCommonComparisonDerivatives.v)
retains the mixed derivative bound and pinning estimate of 9.12 for
the common comparison solutions.
[DecayCommonComparisonGraph.v](theories/DecayCommonComparisonGraph.v)
applies the cutoff of 9.11 to those solutions and gives the reach,
curvature, minimality, and nearest-point bounds of 9.13.

[DecayHeightUniformBound.v](theories/DecayHeightUniformBound.v) proves
the uniform bound used in the last paragraph of the proof of 9.25.
The pointwise distance bound \(17s/16\) and the mass bound
\(2Q\omega_k(4s)^k\) give the constant
\((17/16)\sqrt{2Q\omega_k4^k}\). The theorem uses the upper integral
of the squared distance, so the estimate also applies before its
measurability is established.

[DecayGoodPointScale.v](theories/DecayGoodPointScale.v) chooses the
common centred radius of 9.6 from the density, normal height and tilt
limits. It uses the sharper cylinder inclusion to obtain the prescribed
mass window, and chooses the same radius for the density exception and
the two tilt bounds. [DecaySetupTolerances.v](theories/DecaySetupTolerances.v)
verifies the positivity and size of the tolerances of 9.2.

[DecayOpenBallTilt.v](theories/DecayOpenBallTilt.v) proves 9.7(f)
on the actual open ball. Restricting to the ball gives a finite
varifold, so the quadratic and first tilt comparison uses its exact
mass. Stationary monotonicity on closed balls of smaller radius gives
the printed lower mass bound on the open ball.

[DecayRestrictedPointBounds.v](theories/DecayRestrictedPointBounds.v)
gathers the bounds of 9.7 for the exact open restriction of 9.2.
The weight, density, and tilt agree on the relevant balls and
cylinders. The two bounds on balls centred at good points apply on
the same restriction used for the Lipschitz approximation.

[DecayStationaryApproximation.v](theories/DecayStationaryApproximation.v)
retains the relative hole estimate of 8.2(s) as well as the absolute
bound from 9.10, for the same canonical fibres and barycentre.
[DecayDefectLocalCut.v](theories/DecayDefectLocalCut.v) obtains the finite
ambient varifold used in 9.19 from finiteness of the weight on the open
ball. This applies when the local domain itself is that open ball.

[DecayComparisonExcessAtScale.v](theories/DecayComparisonExcessAtScale.v)
proves the three inequalities of 9.14 for the same cutoff comparison
solution. It identifies the smooth graph projector with the projector of
the uncut comparison on the smaller cylinder, where the maps agree.
The slope estimate uses a continuous radial extension of the tangent
field from that cylinder's base. The height bound evaluates the actual
nearest-point distance on the larger cylinder and gives a finite value
for the upper integral of 9.8.

[DecayInComparisonSetup.v](theories/DecayInComparisonSetup.v) obtains
9.25 under the centred comparison hypotheses. It uses the actual
Dirichlet comparisons of 9.24, the associated cutoff graphs, and the
pointwise inequalities of 9.14. Their suprema give decay at the printed
radius, with dilatation \(2^{20}\). The theorem also gives smoothness
of the cutoff functions and finiteness of each height excess.

## Section 10

[DecayAtCenteredGoodPoint.v](theories/DecayAtCenteredGoodPoint.v)
uses the choices of 9.2 and the canonical Lipschitz approximation of
9.10 to apply the contraction at a centred good point. The height on
the open restriction is the original height on the comparison
cylinders. [Decay.v](theories/Decay.v) proves Theorem 9.25 for almost
every point of the original varifold, using the tangent plane from
9.6. Scale-one similarity preserves the density exceptions and the
weighted squared tilt. [DecayBetaTranslation.v](theories/DecayBetaTranslation.v)
translates the nearest-point domain and the upper integral of 9.8,
so the same finite envelope and contraction hold for the translated
smooth graphs.

For Lemma 10.5, the centred construction retains the actual Dirichlet
solutions, barycentre gradients and large-ball gradient energy used to
prove 9.25. It allows a smaller initial slope for the interior estimates.
It also retains the pinning and barycentre energy estimates of 9.12
for the same solutions, as used in the higher-derivative bounds.
[DecayJetPairFromComparison.v](theories/DecayJetPairFromComparison.v)
applies the boundary energy estimate to both solutions with the same
larger comparison and uses Poincaré on their respective Dirichlet balls.
[DecayJetEnergyScaling.v](theories/DecayJetEnergyScaling.v) combines the
squared gradient bound with the height envelope at scale \(2^{10}s\).
[DecayJetComparisonEquation.v](theories/DecayJetComparisonEquation.v)
constructs the averaged Hessian for the actual comparison pair. The
same coefficient gives the homogeneous weak equation and the scaled
half-Holder estimate on the ball of radius \(2s\).

[DecayJetComparisonCoefficient.v](theories/DecayJetComparisonCoefficient.v)
differentiates the actual scalar Hessian averages and obtains their
weighted operator-norm estimates from the comparison bounds in 7.6.
[DecayJetHigherForPair.v](theories/DecayJetHigherForPair.v) applies 6.24
and 6.27 to the homogeneous difference equation.
[DecayJetValueForPair.v](theories/DecayJetValueForPair.v) proves the
degree-zero estimate using the Poincaré and mean-square bounds.
[DecayJetCentered.v](theories/DecayJetCentered.v) proves Lemma 10.5
in the centred construction of Theorem 9.25. It uses the actual
Dirichlet comparisons retained in that construction and gives the
adjacent-scale estimates, the finite supremum and the rates for the
actual differentials of the limiting Taylor polynomial.

The LaTeX labels `lem:set-to-function` and `lem:comparison-smooth` in
`hor.tex` give Lemmas 10.12 and 10.16, respectively.
[ComparisonManuscriptStatements.v](theories/ComparisonManuscriptStatements.v)
exposes these numbers for the checked statements. Earlier declarations
use `10_11` and `10_13` for the same lemmas.

[SupportRectifiability.v](theories/SupportRectifiability.v) expresses the
covering conclusions of 10.8 and 1.1 using countably many embedded
submanifolds and Hausdorff almost inclusion. The class \((k,\alpha)\)
is imposed on both maps of each straightening chart.
[ZeroDimensionalSupport.v](theories/ZeroDimensionalSupport.v) proves the
zero-dimensional case of both theorems. Integrality makes the support
finite on the interior patches of a compact exhaustion, so the support
is a countable union of smooth singleton submanifolds. These manifolds
also carry the weight. This argument uses integrality and openness of
the domain alone.
[SupportNullRemainder.v](theories/SupportNullRemainder.v) uses the
lower density bound on the support and Federer's spherical density
estimate to convert the weight-null remainder into a Hausdorff-null
remainder in the proof of 10.8.

[SmoothAgreement.v](theories/SmoothAgreement.v) proves Lemma 10.10
for positive base and target dimensions. On a domain of finite measure,
Isakov's compact-set construction gives the finite Whitney fields.
Santilli's Taylor truncation and uniqueness identify the common
coefficients across orders. Whitney's Theorem I gives a smooth map
on the compact intersection, with the sum of the measure losses
controlled by a geometric series. The proof localises the data on
the open-ball exhaustion and lets the error tolerances tend to zero.

[SetToFunctionCentredModel.v](theories/SetToFunctionCentredModel.v)
translates Santilli's normalised bad-set ratio to the original centre
in Lemma 10.12. [SetToFunctionGraphError.v](theories/SetToFunctionGraphError.v)
proves the measure comparison under the base projection and the vertical
error estimate from a nearest point of the local model. The latter uses
a Lipschitz bound on the ball containing the projected points.
[SetToFunctionDyadicDensity.v](theories/SetToFunctionDyadicDensity.v)
passes from a threshold scaled by the radius to a threshold scaled by
distance to the centre by Santilli's annulus estimate from 3.6.
[SetToFunctionPolynomialModel.v](theories/SetToFunctionPolynomialModel.v)
parametrises the closed polynomial model and proves injectivity of the
projected differential at the centre. [SetToFunctionLocalGraph.v](theories/SetToFunctionLocalGraph.v)
then uses the inverse function theorem to obtain the local height map
and its degree-\(k\) Taylor estimate. [SetToFunctionRadiusError.v](theories/SetToFunctionRadiusError.v)
combines the vertical error with the projected Hausdorff measure and the
base density of the holes. [SetToFunctionApproximation.v](theories/SetToFunctionApproximation.v)
converts the resulting radius estimate to Santilli's approximate
polynomial condition at the base point.
[SetToFunction.v](theories/SetToFunction.v) assembles the transfer for
the transverse plane of the polynomial model in Definition 3.8.
[SetToFunctionTangent.v](theories/SetToFunctionTangent.v) proves 10.12 with
transversality stated for the approximate tangent of the set. It uses
Santilli 3.14 to identify that tangent with the model plane. The result
uses the positive base and target dimensions of Santilli's definitions.

[ComparisonChartTransverse.v](theories/ComparisonChartTransverse.v)
identifies the tangent of a finite-measure source with the tangent of
its measurable part on a Lipschitz chart, as used in 10.16(b).
[ComparisonAdaptedProjections.v](theories/ComparisonAdaptedProjections.v)
chooses orthonormal coordinates in a plane and its orthogonal complement.
[ComparisonLocalProjectionInverse.v](theories/ComparisonLocalProjectionInverse.v)
shrinks a projected parametrisation about a point with invertible
differential and gives its local inverse of the same regularity class.
[ComparisonSmoothChart.v](theories/ComparisonSmoothChart.v) projects the
null exceptional sets to the base and applies 10.12 and 10.10 there.
[ComparisonSmoothFiniteChart.v](theories/ComparisonSmoothFiniteChart.v)
shows that the resulting graphs are smooth embedded submanifolds and
proves the covering on the finite-measure chart piece.
[ComparisonSmoothChartUnion.v](theories/ComparisonSmoothChartUnion.v)
unites countably many such covers and gives the measure-carriage
conclusion under the absolute continuity and null-support hypotheses.
[ComparisonSmoothCover.v](theories/ComparisonSmoothCover.v) proves 10.16(b)
by applying Federer 3.2.29, covering the class-one submanifolds by graph
charts, and exhausting the open domain by sets of finite measure.
[ComparisonDyadicJetLimits.v](theories/ComparisonDyadicJetLimits.v)
sums the successive comparison-jet bounds in 10.16(a) and proves the
rate of convergence of each jet at the centre.
[ComparisonDyadicRemainder.v](theories/ComparisonDyadicRemainder.v)
bounds the highest differentials on the shrinking base balls and
chooses a dyadic scale whose quarter- and half-radii bound a given radius.
[ComparisonDyadicTaylor.v](theories/ComparisonDyadicTaylor.v) applies
Federer's Taylor formula and the centre jet bounds at that scale. It
gives the order \(k+1\) uniform error between the comparison map and the
degree \(k\) limit polynomial, with an explicit constant.
[ComparisonDyadicHeight.v](theories/ComparisonDyadicHeight.v) combines
that error with the assumed square height and mass bounds over the two
nested cuts. [ComparisonDyadicWitness.v](theories/ComparisonDyadicWitness.v)
uses the positive mass of the order-one cylinder to choose a point
with the printed vertical-error bound.
[ComparisonDyadicPolynomial.v](theories/ComparisonDyadicPolynomial.v)
passes symmetry to the limit jets and forms the polynomial with the
factorial denominators of 10.16(a).
[ComparisonDyadicCentreBridge.v](theories/ComparisonDyadicCentreBridge.v)
uses the chosen cylinder point to bound the polynomial along short
radial segments. [ComparisonDyadicBadHeight.v](theories/ComparisonDyadicBadHeight.v)
uses the squared-height estimate and Chebyshev's inequality to prove
vanishing bad-height densities below order \(k+1\).
[ComparisonDyadicJetPolynomial.v](theories/ComparisonDyadicJetPolynomial.v)
constructs the limit polynomial directly from the dyadic derivative
estimates on the shrinking domains. [ComparisonDyadicCylinderMass.v](theories/ComparisonDyadicCylinderMass.v)
obtains the mass witness in the smaller cylinder from Santilli's
order-one condition, and [ComparisonDyadicCentre.v](theories/ComparisonDyadicCentre.v)
uses the radial estimates to prove that the value and first derivative
of the polynomial at the origin vanish.
[ComparisonPolynomialCoordinates.v](theories/ComparisonPolynomialCoordinates.v)
and [ComparisonDyadicGraphCoordinates.v](theories/ComparisonDyadicGraphCoordinates.v)
carry the polynomial to the tangent plane and its orthogonal complement
in Santilli's definition. The distance to the intrinsic polynomial
graph is at most the vertical error.
[ComparisonDyadicPolynomialRegularity.v](theories/ComparisonDyadicPolynomialRegularity.v)
gives a Lipschitz bound on the unit ball, and
[ComparisonDyadicPolynomialIntegral.v](theories/ComparisonDyadicPolynomialIntegral.v)
uses [ComparisonSquaredHeightIntegral.v](theories/ComparisonSquaredHeightIntegral.v)
to prove existence of the vertical square-height integral on each local
measurable Hausdorff cut of finite mass.
[ComparisonDyadicSetModel.v](theories/ComparisonDyadicSetModel.v)
combines the order-one cylinder mass and the bad-height limit to obtain
the polynomial model of order \((k,\alpha)\) for each \(0<\alpha<1\).
[ComparisonDyadicPoint.v](theories/ComparisonDyadicPoint.v) derives the
square-height estimate from the successive differential bounds at the
origin. [ComparisonDyadicMassBound.v](theories/ComparisonDyadicMassBound.v)
obtains the mass bound from finite upper density, and
[ComparisonDyadicInitialBound.v](theories/ComparisonDyadicInitialBound.v)
uses compactness to bound the initial highest differential.
[ComparisonDyadicDistance.v](theories/ComparisonDyadicDistance.v)
bounds the true distance integral by the vertical square-height
integral. [ComparisonDyadicTranslation.v](theories/ComparisonDyadicTranslation.v)
translates the Hausdorff cuts and their integrals. The pointwise conclusion
of 10.16(a) from the successive differential hypothesis, including
the finite distance limsup, is in [ComparisonDyadicAtPoint.v](theories/ComparisonDyadicAtPoint.v).
[ComparisonDyadicIntegralAtPoint.v](theories/ComparisonDyadicIntegralAtPoint.v)
proves the alternative in terms of the \(L^1\) norms and highest
differentials of the rescaled differences.

For Lemma 10.7,
[DecayApproximateHeightAtScale.v](theories/DecayApproximateHeightAtScale.v)
uses the nearest-point region of 9.13 and the height excess to bound
the vertical error of the actual uncut comparison on the Hausdorff
carrier. [DecayApproximateDyadic.v](theories/DecayApproximateDyadic.v)
applies 10.16(a) to the dyadic sequence from Lemma 10.5, with the exponent
specified by the contraction in 10.7.
[DecayApproximateCarrierTangent.v](theories/DecayApproximateCarrierTangent.v)
identifies the Hausdorff tangent of the carrier with the weight's tangent
and obtains the first-order model using Santilli's Remark 3.16.
[DecayApproximateDifferentiability.v](theories/DecayApproximateDifferentiability.v)
proves the almost-everywhere conclusion on the positive-integer density
carrier.

[FiniteSupportRectifiability.v](theories/FiniteSupportRectifiability.v)
proves Theorem 10.8 for an open domain and a stationary integral
varifold. It gives the Hausdorff-almost-everywhere class-\((k,\alpha)\)
support cover and the countable class-\(C^k\) weight cover. Dimension
zero uses the singleton cover, dimension one uses the relatively open
straight arcs of Allard–Almgren 3(2)–(4), and full dimension uses
constancy of the distributional multiplicity on the components.

In intermediate dimension, [HolderSupportFromDecay.v](theories/HolderSupportFromDecay.v)
applies the Hölder chart argument of Santilli 5.4 and 5.6 to the
positive-integer density carrier from Lemma 10.7.
[ComparisonHolderChart.v](theories/ComparisonHolderChart.v) transfers
the approximate set models to each transversal graph base and applies
the countable agreement of Santilli 2.12 with the same exponent.
[ComparisonHolderGraph.v](theories/ComparisonHolderGraph.v) verifies
that the resulting graphs have class-\((k,\alpha)\) charts.
[ComparisonHolderCover.v](theories/ComparisonHolderCover.v) uses
Federer 3.2.29 and the integral carrier's existing rectifiability
for the class-one charts. It exhausts the domain by relatively compact
open subsets. The lower density on the support and
outer regularity give the Hausdorff-null remainder.

[SmoothSupportRectifiability.v](theories/SmoothSupportRectifiability.v)
proves Corollary 10.14. The smooth covers in dimensions zero and one
and in full dimension come from Theorem 10.8. In the remaining
dimensions, Lemma 10.7 with exponent \(1/2\) gives approximate models
at every positive order on the integral density carrier.
[SmoothSupportFromDecay.v](theories/SmoothSupportFromDecay.v) applies
Lemma 10.16(b) and the density bound to obtain one countable smooth
family that covers the support up to a Hausdorff-null set and carries
the weight.

[MainTheorem.v](theories/MainTheorem.v) states and proves Theorem 1.1.
Theorem 10.8 gives the class-\((k,\alpha)\) cover of the support for every
positive \(k\) and \(0<\alpha<1\). Corollary 10.14 gives the smooth cover.
Both conclusions use Hausdorff almost inclusion of the support in the
open domain.

From the repository root, run `make Kolasinski2026hor` to build this library and its dependencies.
