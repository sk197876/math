# Allard 5: monotonicity and rectifiability

[README](../README.md) · [Divergences](divergences.md) · the assumptions audit

Source numbering and printed pages refer to W. K. Allard, “On the first
variation of a varifold”, *Ann. of Math. (2)* 95 (1972), 417–491.
The [blueprint](../blueprint/sections2to5.tex) records the source statements.

## 5.2(2)(a) (pp. 446–447)

The comparison in [AllardStationaryBallEquality.v](../theories/AllardStationaryBallEquality.v)
uses 5.1(2) on closed balls strictly inside the outer open ball and
takes the left limit at its radius. If the stationary weight at the
outer radius satisfies the density bound in 5.2(2), then the two sides
of the comparison give equality of the normalised mass at every
smaller closed ball.

[AllardStationaryRadialTangency.v](../theories/AllardStationaryRadialTangency.v)
uses the equality case of 5.1(2). The integral of the nonnegative
squared normal component divided by the radial power is zero. Its
vanishing implies that x − a lies in S at almost every (x, S) in the
bundle over the smaller closed ball. The conclusion on the outer
open ball follows by increasing the radii of a countable family of
closed balls to the outer radius.

The Rocq statement `allard_5_2_2_radial_tangency` uses an arbitrary
centre a, an open domain containing its ball, and a real density
given by the graph of `metric_density`. The density and mass assumptions
suffice for this conclusion without a separate support assumption at
the centre. The proof uses the ambient extension of the local
varifold to express the almost-everywhere conclusion on the ball.

## 5.2(2)(b) (pp. 446–447)

[AllardStationaryHomothety.v](../theories/AllardStationaryHomothety.v)
proves the scaling law for the weight under contraction about the origin.
Use 5.2(2)(a) to restrict the radial first-variation identity to angular
windows. The Euclidean radial test identity gives a one-dimensional
distribution with zero derivative on the positive-radius interval.
The normalized mass bound from 5.1(2) eliminates the additive constant
in its primitive. This determines all angular-window annulus masses.
The angular and radial coordinates generate the topology of the
punctured ball. Borel regularity extends agreement from these generating
sets, and the zero mass of the vertex gives the result on the ball.
The proof states the density through the graph of `metric_density` and
uses the local varifold's ambient weight. Its finite mass and density
hypotheses suffice without a separate support assumption at zero.

## 5.3 (pp. 449–450)

[AllardStationaryPlaneTheorem.v](../theories/AllardStationaryPlaneTheorem.v)
uses upper semicontinuity of the density to pass the almost-everywhere
bound to the origin and then applies 5.2(2)(b). At an eligible point
with the lower density bound, contract a ball toward the origin and use
monotonicity at its contracted centre to obtain equality. Fubini
interchanges the centre and the varifold point, giving affine planes
through the origin on the ellipsoids in the source proof. Their agreement
puts the varifold on one plane throughout the comparison ball. Apply
stationary constancy on that plane using orthonormal coordinates and
compactly supported test fields. The theorem expresses the plane
inside the ball as a restriction of the ambient set varifold and the
constant density as a real value of the density graph.

## 5.5(1) (pp. 450–451)

[AllardRectifiabilityPositive.v](../theories/AllardRectifiabilityPositive.v)
proves rectifiability for an ambient varifold of positive dimension
with Radon first variation and positive upper density almost everywhere.
It also exposes the pointwise result on the positive-density stratum.
Differentiate the weight and variation as in 4.3 to identify the
vanishing rescaled variation. The common sequence in 5.4 gives
lower bounds on the density of each tangent. Stationarity, 5.3 and
the centred mass law identify the tangent on every centred ball as a
constant multiple of one plane. The approximate tangent cone identifies
that plane independently of the blowup. The disintegration quotient
then obeys 3.5(1)(a).
