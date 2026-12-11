# Deferred work on Federer 3.2.40: Kneser’s example

The user deferred this example and requested continuation
with 3.2.41. This directory preserves the actual draft state for resumption.
It is a checkpoint, **not a completed formalisation or released theory**.

The source is [Federer1969](../../bibliography.md#federer1969), 3.2.40,
printed p. 276, second paragraph, citing
[Kneser1955](../../bibliography.md#kneser1955), Satz 5, pp. 386–387.
The original construction must retain a compact surface that is exactly
a countable union of nondegenerate closed triangles, has finite H² mass,
has common two-dimensional Minkowski content infinity, and projects
homeomorphically by an actual orthogonal projection onto a square.

## Saved sources and evidence

Sources are ordinary
UTF-8 text under `sources/`, with `.v.txt` extensions to keep unfinished
proofs outside the registered build. The first 37 modules contain the proved Cantor-square example and shared
support; the remaining 37 preserve work on Kneser’s example.

The
[last successful integration](last-integration.json) covered the first 67
modules with normal universe checking and no warnings, in 17.67 seconds. These are intermediate checks; no registered release build, recursive
kernel check or assumption audit has been performed for the second paragraph
of 3.2.40. The [first paragraph](../../chapter3/3.2.md#item-3-2-40) has a
separate completed formalisation and validation. The validated baseline contains completed 3.2.39
and 20,393 recorded assumption sets.

The failed modules are `PhysicalPlaneTriangleLeast` (the scalar
subconvex-combination argument has advanced through its coefficient bounds;
the zero-point identification currently has a metric-carrier elaboration
error) and `EuclideanScalarTripleCoordinates` (a block-coordinate rewrite
needs its concrete ordinal argument fixed). `PhysicalPlaneTriangle` awaits those prerequisites. No
admissions, new axioms or altered kernel/universe checking were used.

The [archive validation](archive-validation.json) verifies every saved source
hash. Those bytes are intentionally preserved; metadata outside that raw archive
passes the whitespace check. This has no effect on active Rocq sources or
the recorded compiler results.

## What is already proved

- Closed-triangle independent laws, local existence, compactness,
  barycentric characterization and exact injective affine transport.
- Actual square-pyramid height laws, existence, bounds, continuity,
  boundary zero and an exact side point at each original spike height.
- Actual continuous graph compactness and a genuine metric-subtype
  homeomorphism given by the existing orthogonal base projection.
- Physical face parametrizations with Lipschitz bound three for both
  signs and both coordinate orientations, and actual H² image bound 18dh.
- Dyadic height and parent-square existence, positive heights tending to
  zero, strictly disjoint original closed squares inside the unit base,
  and a norm bound controlling their accumulation.
- Independent small-base inequalities with proved local existence and
  the per-level total area budget 72 L² d h ≤ h. The complete original
  height series is at most one quarter.
- Finite grid centre existence, margins, coordinate separation,
  centre distance bounds and disjointness of sufficiently small closed bases.
- Exact finite-prefix error bounds for disjoint bounded gluing, global
  continuity by uniform approximation, and sealed level-gluing existence
  once the geometric finite levels satisfy their independent conditions.
- Physical source-triangle coordinate/vertex laws, vertex existence and
  independent edges, convexity, actual vertex membership and inclusion
  in the physical area rectangle.

## What remains

Finish the physical source’s least-hull proof, then show the actual affine
face images are those nondegenerate triangles. Construct the finite
pyramid levels and discharge the independent gluing conditions; no such
complete geometric level is yet asserted to exist. Prove the exact
countable triangle cover, finite actual surface mass, actual tube-block
inclusions and lower-content infinity at **all** sufficiently small real
radii, followed by common-content infinity. Finally add meaningful complete
example regressions and perform registered build, recursive checking,
assumption audit, documentation and release.

The [mathematical plan](mathematical-plan.md) preserves the detailed
construction and subsequent simplifications. The latest additions supersede
its earlier proposed explicit base-width formula, Jacobian calculation and
arbitrary dyadic-zero-cell argument. In particular, use physical rectangular
face parameters, abstract sufficiently small base widths, a uniform height
limit and an explicit finite tiling of dyadic square shells and grid-cell
complements. Do not infer a lower-limit infinity assertion merely from a
sequence of large values.

## Resuming safely

Restore the saved text sources to a fresh draft location and verify their
hashes against the manifest. The original checker
and command wrapper are also preserved as reference text, not installed
build rules.
