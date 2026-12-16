# Allard and Almgren (1976)

W. K. Allard and F. J. Almgren Jr., “The structure of stationary one
dimensional varifolds with positive density,” *Invent. Math.* 34 (1976),
83–97. This subproject supplies the one-dimensional prerequisite of MK2
Section 10.

[TwoBoundaryPointsCoercivity.v](theories/TwoBoundaryPointsCoercivity.v)
proves the Euclidean quadratic estimate for the radial field in 3(1),
pp. 88–89.
[TwoBoundaryPointsDifferential.v](theories/TwoBoundaryPointsDifferential.v)
computes the actual Fréchet differential of that field by the bilinear
product rule and identifies the coefficients in the quadratic estimate.
[TwoBoundaryPointsDivergence.v](theories/TwoBoundaryPointsDivergence.v)
evaluates the first-variation integrand on a unit vector spanning the
tangent line. In the Euclidean setting the radial-field estimate from
3(1) gives a lower bound for its divergence in terms of the squared
distance to the boundary line and the squared length of the transverse
component of the unit tangent.
[TwoBoundaryPointsRadialTest.v](theories/TwoBoundaryPointsRadialTest.v)
cuts off the smooth field on a neighbourhood of the weight support while
preserving its zero set on the boundary line.
[TwoBoundaryPointsConcentration.v](theories/TwoBoundaryPointsConcentration.v)
uses vanishing first variation on that test to force both nonnegative
terms of the divergence bound to vanish almost everywhere.
[TwoBoundaryPointsLine.v](theories/TwoBoundaryPointsLine.v) identifies the
rank-one projector from a common unit vector and concludes that the
varifold is concentrated on the boundary line with its tangent direction.

[TwoBoundaryPointsMinimum.v](theories/TwoBoundaryPointsMinimum.v) proves
that a nonzero varifold with bounded support cannot have first variation
supported at a single point. [TwoBoundaryPointsCarrier.v](theories/TwoBoundaryPointsCarrier.v)
applies the radial concentration result to the line of two possible
boundary points. [TwoBoundaryPointsLocalConstancy.v](theories/TwoBoundaryPointsLocalConstancy.v)
uses Allard’s constancy theorem on the convex regions disjoint from the
boundary. [TwoBoundaryPointsIntervals.v](theories/TwoBoundaryPointsIntervals.v)
and [TwoBoundaryPointsIntervalLength.v](theories/TwoBoundaryPointsIntervalLength.v)
express those regions in line coordinates and show that the weight of an
outer interval has to vanish when the support is bounded. The radial
identity in [TwoBoundaryPointsNoAtom.v](theories/TwoBoundaryPointsNoAtom.v)
excludes a weight atom at either isolated boundary point.
[TwoBoundaryPointsSegmentWeight.v](theories/TwoBoundaryPointsSegmentWeight.v)
combines these facts to identify the varifold as one positive multiple
of length on the open segment with its line direction.
[TwoBoundaryPointsSegment.v](theories/TwoBoundaryPointsSegment.v)
proves both parts of Lemma 3(1) for compactly supported Euclidean
varifolds. It writes the interval explicitly using the two boundary
points.

For the sphere-count argument in the proof of 3(2)–(4), pp. 89–90,
[SphereAnnulusCount.v](theories/SphereAnnulusCount.v) bounds the count
from below in the annular mass derivative by summing disjoint balls
about points of a sphere.
[SphereCountMeasurability.v](theories/SphereCountMeasurability.v) and
[SphereExtendedCount.v](theories/SphereExtendedCount.v) show that the
extended count on a compact support portion is Lebesgue measurable.
[SphereCountRadialDerivate.v](theories/SphereCountRadialDerivate.v)
compares it with the derivative of the radial pushforward.
[SphereCountIntegral.v](theories/SphereCountIntegral.v) uses Federer
2.9.7 to obtain the integral bound (6) on a compact localisation.
[TwoPointSphereRadii.v](theories/TwoPointSphereRadii.v)
uses the integrated count bound and the lower bound of two to estimate
the measure of the radii with more than two points and gives a radius with
exactly two points when the integrated excess is smaller than the interval.
[SphereCountTwoPointRadii.v](theories/SphereCountTwoPointRadii.v)
applies this argument to the actual extended cardinalities of the
compact level sets, including infinite fibres. It gives the two
distinct sphere points at a radius in any prescribed set of full
Lebesgue measure. The lower count of two can hold almost everywhere on
the radius interval, as it does when the cut variation is Radon almost
everywhere.
[SphericalCutSupport.v](theories/SphericalCutSupport.v)
localises the first variation of an open-ball restriction to the
original support on the boundary sphere. At a radius with Radon
first variation it applies 3(1a) to obtain at least two sphere
points, gives the corresponding lower bound on the extended count, and
applies 3(1b) to identify the restriction when there are exactly two.
Finite variation on a ball containing the cut sphere gives Radon first
variation by the support inclusion and the countable Euclidean base.
[SphericalSliceLevel.v](theories/SphericalSliceLevel.v) uses negative
squared distance as the smooth radial function for Allard 4.10(2).
On intervals bounded away from zero, its inverse preserves Lebesgue
null sets. [SphericalCutRegularRadii.v](theories/SphericalCutRegularRadii.v)
identifies the superlevel restrictions with the open spherical cuts
and proves that their first variation is Radon for almost every radius.
[SphericalCutSegmentAtRadius.v](theories/SphericalCutSegmentAtRadius.v)
combines these regular radii with the integrated count bound. It selects
a two-point sphere and obtains the positive multiple of an interval
given by 3(1b) on the ball it bounds.
[SphericalCutAtDensityOne.v](theories/SphericalCutAtDensityOne.v)
obtains the integrated count bound from (6) on a small ball. It takes
the bounds on the normalised weight densities used in the proof and
gives a segment on an arbitrarily small cut.
[SphericalCutNormalizedLowerDensity.v](theories/SphericalCutNormalizedLowerDensity.v)
derives the lower density bound for the reciprocal-density weight at
every support point from upper semicontinuity and the bound in 2(5).
[SphericalCutNormalizedUpperDensity.v](theories/SphericalCutNormalizedUpperDensity.v)
uses differentiation of the reciprocal-density weight to bound its
upper density by one almost everywhere. It takes the ordinary density
of the original measure together with measurability and local
integrability of the reciprocal weight as inputs.

[SphericalCutAlmostEverywhereSegment.v](theories/SphericalCutAlmostEverywhereSegment.v)
combines both density bounds for the same reciprocal-density weight.
Under the local bounds and differentiation hypotheses of Section 3, it
obtains a positive multiple of a segment on arbitrarily small spherical
cuts at almost every point of the original weight.

The local Euclidean integral-varifold application of the proof of
3(2)–(4) is in
[SphericalCutLocalNormalization.v](theories/SphericalCutLocalNormalization.v).
[SphericalCutCoreCover.v](theories/SphericalCutCoreCover.v) covers the open
stationary domain by countably many spherical cuts of finite mass and
finite first variation. [StationaryLocalDensity.v](theories/StationaryLocalDensity.v)
uses Allard 3.5(1)(c) and 5.1(2) to give density at least one at every
support point. [StationaryDensityReciprocal.v](theories/StationaryDensityReciprocal.v)
uses upper semicontinuity of the density to prove measurability of its
reciprocal. On each cut, the differentiation theorem supplies the upper
normalised density almost everywhere. The lower bound holds at every
support point within the stationary open set. The regular-radius
argument then gives the local positive multiple of length on a straight
segment. The globally stationary forms of the spherical-cut lemmas
follow from the same proofs with zero total first variation.

[StraightArcSupport.v](theories/StraightArcSupport.v) identifies the
support on an open cut using the compact closed segment and positivity
of length at every interior point. [LocalStationaryStraightArcs.v](theories/LocalStationaryStraightArcs.v)
selects countably many such arcs and transfers them to the original
weight. Each arc is relatively open in the original support and the
family carries the weight on the stationary domain.
[StraightArcSmooth.v](theories/StraightArcSmooth.v) gives each piece a
smooth straightening by translation and restriction to the open cut.

From the repository root, run `make Allard1976` to build this library and its dependencies.