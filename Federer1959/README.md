# Federer, Curvature Measures (1959)

Herbert Federer, “Curvature Measures”, *Transactions of the American
Mathematical Society* 93 (1959), 418–491.
[Published paper](https://www.ams.org/tran/1959-093-03/S0002-9947-1959-0110078-1/S0002-9947-1959-0110078-1.pdf)

## Section 4

Definition 4.1 identifies the graph and domain of the unique
nearest-point map. Attainment of the set distance is equivalent to
minimising the actual Euclidean distance among points of the set.
The distance is an extended-real infimum. The local reach is the
supremum of radii of balls in the unique-nearest-point domain, and
the reach of the set is the infimum of those local values. A point
at distance strictly below the reach has a unique nearest point.
[NearestPointDisplacements.v](theories/NearestPointDisplacements.v) ·
[ReachDefinition.v](theories/ReachDefinition.v)

Remark 4.2 states that positive reach implies closedness. A point in
the closure has points of the set arbitrarily near it. An approximating
point puts the closure point at distance strictly below the reach, so
Definition 4.1 gives a nearest point. Its distance must be zero by the
same approximation. This supplies the closedness used in MK2 Lemma 4.4.
[PositiveReachClosed.v](theories/PositiveReachClosed.v)

Theorem 4.8(1) proves that the distance to a nonempty closed set is
finite and one-Lipschitz. Choose a nearest point to the second point
and apply the triangle inequality, then exchange the two points.
[DistanceLipschitz.v](theories/DistanceLipschitz.v)

Theorem 4.8(2) gives the convex sets of displacements for which the base
point is uniquely nearest or nearest, and the two inclusions in the
normal cone. The proof uses Federer's squared-distance comparison and
the bound on scalar products with secants. It writes the secant estimate
with the tangent-cone witnesses from Federer (1969), 3.1.21. Since these
arguments only use an actual nearest point, the statement applies to
arbitrary sets with a base point as well as closed sets.
[NearestPointDisplacements.v](theories/NearestPointDisplacements.v) ·
[NearestPointNormal.v](theories/NearestPointNormal.v)

Theorem 4.8(4) proves that the nearest-point map is continuous on its
domain of uniqueness. The compact subsequence argument takes a
hypothetical sequence with separated nearest points. The distance
bound in 4.8(1) puts those nearest points in a common compact ball.
The limit attains the distance to the base point, where uniqueness
gives the contradiction.
[NearestPointContinuity.v](theories/NearestPointContinuity.v)

Theorem 4.8(5) proves that the squared distance is of class one on the
interior of the uniqueness domain, with gradient twice the displacement
from the nearest point. The proof bounds the increment of the squared
distance by comparison with the nearest points at both ends of the
increment. This gives the differential directly from 4.8(4). The
positive square root gives the distance differential and its unit
gradient off the set. Continuity of the nearest-point map gives the
class-one assertions on the printed domains.
[NearestDistanceSquareDifferential.v](theories/NearestDistanceSquareDifferential.v) ·
[NearestDistanceGradient.v](theories/NearestDistanceGradient.v) ·
[NearestDistanceClassOne.v](theories/NearestDistanceClassOne.v)

Theorem 4.8(6) excludes an interior endpoint of a nearest-point ray
whose positive supremum is finite. The proof uses the actual distance
gradient from 4.8(5). A compact maximum of the distance penalised by
a multiple of the displacement length gives a short step of full
distance ascent. The penalty coefficient is less than one, so the
unit directional differential excludes an interior maximum. This
obtains the endpoint used in the printed Peano argument. Equality in
the triangle inequality identifies the endpoint on the ray. Reaching
it contradicts the supremum.
[UnitGradientBallAscent.v](theories/UnitGradientBallAscent.v) ·
[NearestRayStep.v](theories/NearestRayStep.v) ·
[NearestRayEndpoint.v](theories/NearestRayEndpoint.v)

Theorem 4.8(7) bounds the pairing of the nearest-point displacement
with a secant from its base. The endpoint result gives continuation
of the displaced ray up to the local reach. Apply the squared chord
comparison at shorter radii and pass to any positive finite radius
at most the reach. If the reach is infinite, the bound gives a
nonpositive pairing.
[NearestRayContinuation.v](theories/NearestRayContinuation.v) ·
[NearestRaySecantBound.v](theories/NearestRaySecantBound.v)

Theorem 4.8(10) characterises tangent directions by the zero lower
right limit of the distance divided by the positive parameter.
A tangent-cone secant gives an arbitrarily short parameter and small
quotient. Conversely, choose an actual nearest point at a short
parameter with a small quotient and rescale the resulting secant.
[TangentConeDistanceLimit.v](theories/TangentConeDistanceLimit.v)

Theorem 4.8(11) gives the zero right limit of the distance quotient
in every direction paired nonpositively with the realised normals.
Extend each nearest-point ray by the fixed radius. A compact
subsequence of these displacements converges to a realised normal
at the base point. The squared chord comparison and the assumed
pairing rule exclude a positive upper directional quotient.
[PolarDirectionalDistance.v](theories/PolarDirectionalDistance.v) ·
[NearestNormalExtendedPoint.v](theories/NearestNormalExtendedPoint.v) ·
[NearestNormalSecantEstimate.v](theories/NearestNormalSecantEstimate.v)

Theorem 4.8(12) identifies the normal cone by the displacements
realised on each sphere inside the local reach. It identifies the
tangent cone as its dual and proves the right directional limit
along every tangent. The cone contains zero also when the set
of realised displacements on the sphere is empty. The proof follows
the convexity, ray continuation and duality steps of the source.
The bipolar and distance calculations use the variational inequality
for nearest points in closed convex sets. The identity from 4.16
here is the direction for nonempty closed convex cones.
[NormalConeRealisation.v](theories/NormalConeRealisation.v) ·
[RealisedNormalCone.v](theories/RealisedNormalCone.v) ·
[RealisedNormalConeConvex.v](theories/RealisedNormalConeConvex.v) ·
[DualConeProjection.v](theories/DualConeProjection.v)

Lemma 4.17 gives the reach lower bound from a quadratic bound on
the distance of the short secants to the tangent cone. Suppose
two nearest points occur at a smaller distance. The residual
from one nearest point is normal, and comparison with all tangent
vectors bounds its pairing with the chord. Equality of the two
nearest-point distances then contradicts the strict radius bound.
The cutoff is a positive finite comparison radius, which suffices
also when the source's short-secant hypothesis has no length cutoff.
[ReachSecantLower.v](theories/ReachSecantLower.v)

Theorem 4.18 equates a finite positive lower reach bound with the
quadratic tangent-distance bound for each secant. The normal-ray
realisation and secant bound give the squared distance estimate
to the normal cone. Use the convex-cone direction of 4.16 and
the duality of 4.8(12) to obtain the tangent bound, then use 4.17
for the converse. Its short-secant cutoff can be taken equal to
the positive comparison radius because the hypothesis holds for
all chord lengths. Comparing all positive finite thresholds gives
the stated reciprocal supremum. Include zero in the supremum so
the nonnegative extended-real convention covers an empty family
of distinct secants.
[ReachSecantCriterion.v](theories/ReachSecantCriterion.v) ·
[ReachSecantSupremum.v](theories/ReachSecantSupremum.v)

The first assertion of Theorem 4.8(13) sends a point in the domain
of uniqueness to its nearest point and normal displacement. The map
is continuous by 4.8(4), takes values in the normal bundle by 4.8(2),
and is a homeomorphism onto its image with addition as inverse.
MK2 Lemma 4.4 uses this assertion and the continuity of the ambient
representative in block coordinates.
[NearestPointNormalGraph.v](theories/NearestPointNormalGraph.v)

[ReachIsometry.v](theories/ReachIsometry.v) transports nearest points
and the uniqueness domain through a surjective linear isometry. The
ball condition in 4.1 then gives invariance of pointwise and global
reach, as used in the adapted coordinates of MK2 9.13.

From the repository root, run `make Federer1959` to build this library and its dependencies.