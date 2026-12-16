# Do Carmo, Riemannian Geometry (1992)

Manfredo P. do Carmo, *Riemannian Geometry*, translated by Francis
Flaherty, Birkhäuser, 1992. [Publisher’s record](https://link.springer.com/book/9780817634902)

## Chapter 3

Example 2.11 describes the great circles on the unit sphere. The shorter
arc lies in an orthonormal two-plane containing its endpoints. In the
antipodal case, completing either endpoint to a basis supplies the plane.
Transporting the planar circle by its linear isometry gives unit velocity
and acceleration opposite to the position vector. The central-angle
cosine and Euclidean chord length are computed from the actual endpoints.
[SphereAngles.v](theories/SphereAngles.v) ·
[GreatCircleArcs.v](theories/GreatCircleArcs.v)

## Chapter 7

Definition 2.4 takes the infimum of lengths of piecewise differentiable
curves joining the prescribed points. The finite partition is represented
by a single piece and an operation joining adjacent intervals. The length
uses Federer’s actual integral of the speed of the induced Euclidean
tensor. The smooth convention of the book is available for each piece.
The class-one version used to compare distances in MK2 Remark 3.7 has a
finite Lipschitz bound on each piece. Joining two adjacent pieces preserves
a bound given by the larger of their two constants.
[PiecewiseCurveDistance.v](theories/PiecewiseCurveDistance.v)

The minimizing-arc conclusion used from Theorem 2.8 is proved for the
unit sphere. The unit-speed shorter arc realises the central angle as
its length. A fine partition of any Lipschitz competitor, the angular
triangle inequality and the unit slope of sine at zero give the matching
lower bound. The book derives minimizing geodesics by Hopf–Rinow. This
proof uses Federer's integral-length formula from 3.2.46 for the spherical
instance. [SphereDistance.v](theories/SphereDistance.v)

From the repository root, run `make Carmo1992` to build this library and its dependencies.