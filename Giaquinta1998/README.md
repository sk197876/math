# Giaquinta, Modica and Souček 1998

This subproject formalises Lemma 1 of Chapter 2, Section 4.3 of M. Giaquinta,
G. Modica and J. Souček, *Cartesian Currents in the Calculus of Variations II.
Variational Integrals*, Springer, 1998, pp. 232–234: for a Sobolev map
`u ∈ W^{1,p}(D, R^n)` with `p > n − 1` and almost every radius `r`, the
sphere `∂B(a, r)` consists of Lebesgue points of `u`, and the approximately
continuous representative of `u` is Hölder continuous on it. It is needed for
Lemma 3.6 of [Kolasinski2026hsys](../Kolasinski2026hsys/README.md).

The [H-system atlas](https://sk197876.github.io/math/Kolasinski2026hsys/atlas/) shows where the proof of local boundedness uses continuity on spheres.

The blueprint is `blueprint/gms_blueprint.tex`; the departures from the book
are listed in [docs/divergences.md](docs/divergences.md).

Principal results:

- `gms_4_3_lemma_1` (`theories/GmsSphereHolder.v`): Lemma 1(i) and the
  Hölder continuity in Lemma 1(ii) for real functions in `W^{1,p}(D)`, for
  `L^1` almost all `r ∈ (0, r_a)` when `U(a, r_a) ⊆ D`.
- `gms_4_3_lemma_1_coordinate_holder` (`theories/GmsLemma1.v`): the same for
  the maps `[z ↦ (u(z) • e_j) b]` with `u ∈ W^{1,p}(D, R^m)`.
- `gms_4_3_lemma_1_lebesgue` and `gms_4_3_lemma_1_coordinate`
  (`theories/GmsLemma1.v`): Lemma 1(i) at the points of `D ∩ ∂B(a, r)`,
  through `H^1(D ∖ L_u) = 0`.

Files, in dependency order: `GmsRadii.v`, `GmsLebesguePoint.v`,
`GmsBallNorms.v`, `GmsApproximateLimit.v`, `GmsDyadic.v`,
`GmsLebesgueDecay.v`, `GmsLebesgueNull.v`, `GmsSphereHolder.v`,
`GmsLemma1.v`. The assumptions audit is `tests/Assumptions.v`.

From the repository root, run `make Giaquinta1998` to build this library and its dependencies.
