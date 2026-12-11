# Allard, On the first variation of a varifold

This subproject will formalise W. K. Allard, “On the first variation of a
varifold”, *Ann. of Math. (2)* 95 (1972), 417–491,
[doi:10.2307/1970868](https://doi.org/10.2307/1970868)
(bibliography key `Allard1972`). It builds on the Federer library of
[Federer1969/](../Federer1969/README.md).

The [geometric measure theory atlas](https://sk197876.github.io/math/atlas/) maps the Allard library. The [anisotropic Michael–Simon atlas](https://sk197876.github.io/math/DPGPR2026/atlas/) traces the Allard declarations used in the proof of the inequality.

The folder [blueprint/](blueprint/) holds the LaTeX blueprint of the
formalisation of the whole paper, sections 2–8, in Allard's generality:
varifolds in a smooth submanifold M of an open set U in sections 3–4, in an
open set U in sections 5 and 7, and in R^n in sections 6 and 8. It gives every
numbered item a statement and a proof that cites Federer's book, an earlier
item, other published work, or a new lemma. A final section states and proves
the analogues for varifolds in M that Allard asserts in his introduction and
in 4.4, and the regularity theorem for varifolds in an open set. The blueprint
records the corrections to Allard's text, the Federer items beyond the
formalised range, and, in its remark on scope, the assertions it does not
formulate. Compile it in that folder:

```sh
pdflatex allard_blueprint && bibtex allard_blueprint && pdflatex allard_blueprint && pdflatex allard_blueprint
```

Varifolds in a submanifold M of R^n are
represented as varifolds in an open set U whose measure vanishes off
G_k(M), through the identification i_# of blueprint new:inclusion. The
assertions for M are derived from the Euclidean results already
formalised for M = U = R^n, which therefore remain the base of the work.

The Rocq formalisation covers section 2 through 2.4(1), including the
rank-one and operator/Hilbert–Schmidt norm comparisons and the intrinsic
adjoint-composite determinant square-root formula. The blueprint also uses
lemmas new:grass_compact and new:projection_formula. It also proves the
complementary-projector assertions of 2.3, the submanifolds of 2.5 with
the charts of Federer 3.1.19(4) (existence, inverse and tangent laws,
smooth maps on M, the smooth tangent projection), the fields X(M),
X^⊥(M), Tan(M, g) and Nor(M, g) of 2.5(a)–(d), the second fundamental
form and the mean curvature vectors of 2.5(1)–(3), and the equivalence
of Allard's chart definition with Federer's smooth-submanifold predicate,
the equivalence of Allard and Federer Borel regular measures of 2.6(1) and
the locally compact separable metric Radon-measure equivalence of 2.6(2),
the weak topology of 2.6(2) with rem:2.6(2) and 2.6(2)(a)–(d), the
countable approximating family of blueprint new:countable_dense, the
derivative of a nondecreasing family of Radon measures of 2.6(3), the
metric of blueprint new:weak_metric for the weak topology on the compact
sets of 2.6(2)(a),
the bounded-radius Besicovitch covering theorem of 2.7(1) and its
application 2.7(2) to convergent measures, and the Hausdorff
measure, densities, density estimates and approximate tangent cones of
2.8(1)–(3) with the remarks rem:2.8(3), and, for U = R^n, the (H^k, k)
rectifiability of 2.8(4), its equivalence with Federer's (blueprint
new:rectifiable_equiv), the assertions 2.8(4)(a)(b), and the
rectifiability criterion 2.8(5) in the corrected form of rem:2.8(5). For
M = U = R^n it covers 3.1, 3.2(1), 3.2(2) for homotheties and translations,
the disintegration V^{(x)} of 3.3 with its integral formula,
the varifold tangents of 3.4 with 3.4(1)–(3),
3.5 with blueprint al:3.5:lem, parts (a), (b) and (c) of 3.5(1), 3.5(2)
including its integral case, and the blueprint lemmas
new:simple_to_projection and new:density_tangent. It also proves the
Euclidean 4.2 first-variation identities, the functional δV with its
total variation ‖δV‖ as a Borel regular measure, and the stationarity
conditions, and 4.3 when ‖δV‖ is a Radon measure: the representation
4.3(2) of δV by integration with respect to ‖δV‖, the uniqueness of
η(V; ·), the derivative ‖δV‖ / ‖V‖ with the decomposition 4.3(3), and the
generalised mean curvature h(V; ·) with 4.3(4)–(5). The sources are in
[theories/](theories/); [docs/section1.md](docs/section1.md),
[docs/section2.md](docs/section2.md), [docs/section3.md](docs/section3.md),
[docs/section4.md](docs/section4.md), [docs/section5.md](docs/section5.md) and
[docs/section6.md](docs/section6.md) map each item to its Rocq
declarations, and [docs/divergences.md](docs/divergences.md) records the
divergences from Allard's text and from the blueprint.
[docs/regularity.md](docs/regularity.md) lists the items needed for
Allard's regularity theorem and their status. Build with
`make -j1`; `make audit` checks the statements in [tests/Assumptions.v](tests/Assumptions.v). Each item is validated as in
the Federer formalisation: the ordinary build without warnings, then the
recursive kernel check `make check`, then the audit.
[docs/verification.txt](docs/verification.txt) records these runs, and
[SHA256SUMS](SHA256SUMS) lists the digests of the tracked files.

From the repository root, run `make Allard1972` to build this library and its dependencies.
