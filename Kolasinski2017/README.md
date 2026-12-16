# Kolasiński 2017

This project formalises results from S. Kolasiński, *Higher order
rectifiability of measures via averaged discrete curvatures*,
Revista Matemática Iberoamericana **33** (2017), 861–884.
[Article and DOI](https://doi.org/10.4171/RMI/958)

## Section 4

Remark 4.2 identifies the square of the projection gap between a
plane and a linear graph over it. The graph is the image of the
injective map \(w\mapsto w+\eta(w)\) on the base plane. The proof
uses Allard 8.9(3), the orthogonal decomposition of each graph
vector, and attainment of the operator norm. A linear map on the
base plane is represented by its ambient extension through the
orthogonal projection onto that plane. An operator-norm maximizing
unit-ball vector projects to a unit vector in the plane when the
slope is positive. The zero-slope case follows from the same
operator upper bound.
[LinearGraphPlane.v](theories/LinearGraphPlane.v) ·
[GraphSlopeProjection.v](theories/GraphSlopeProjection.v)

Corollary 4.3 gives the angle identity and both graph-remainder bounds
in the orthogonal coordinates of Remark 4.1. The ambient set can be
any subset of the graph with an m-dimensional tangent plane. The
tangent cone is contained in the derivative image by the graph
tangent theorem. Equality follows from the equal dimension. The
normal remainder is then bounded in both directions via the
projection gap from Remark 4.2.
[GraphTangentRemainder.v](theories/GraphTangentRemainder.v) ·
[GraphTangentCoordinates.v](theories/GraphTangentCoordinates.v) ·
[GraphRemainderComparison.v](theories/GraphRemainderComparison.v)

From the repository root, run `make Kolasinski2017` to build this library and its dependencies.