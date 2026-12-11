# Hajłasz 2000

This subproject formalises Theorem 12 of P. Hajłasz, “Sobolev mappings,
co-area formula and related topics”, in *Proceedings on Analysis and Geometry
(Novosibirsk Akademgorodok, 1999)*, Sobolev Institute Press, Novosibirsk,
2000, 227–254: the area formula for Sobolev maps of `R^n` into `R^m`,
`n ≤ m`, together with the closed sets on which the map is Lipschitzian. It is
needed for Lemma 3.10 of [Kolasinski2026hsys](../Kolasinski2026hsys/README.md).

The [H-system atlas](https://sk197876.github.io/math/Kolasinski2026hsys/atlas/) shows where the proof of local boundedness uses the area formula.

## Contents

The blueprint is `blueprint/hajlasz_blueprint.tex`; deviations from the
paper are recorded in [docs/divergences.md](docs/divergences.md), and the
output of `make audit` in the assumptions audit.

- [theories/HajlaszBallMeans.v](theories/HajlaszBallMeans.v): norms and
  means on balls, the Poincaré inequality on balls from Gilbarg and
  Trudinger (7.45), and the comparison of means (blueprint, section 2).
- [theories/HajlaszLebesguePoints.v](theories/HajlaszLebesguePoints.v):
  Lebesgue points of `L^q` functions, Federer 2.9.9 (blueprint,
  section 2).
- [theories/HajlaszPointwise.v](theories/HajlaszPointwise.v): the
  telescoping estimate and the pointwise inequality
  `hajlasz_pointwise_inequality` (blueprint, section 3).
- [theories/HajlaszMaximal.v](theories/HajlaszMaximal.v): the sets `E_t`
  are closed, and almost every point lies in some `E_t` (blueprint,
  section 4).
- [theories/HajlaszLipschitzSets.v](theories/HajlaszLipschitzSets.v):
  Theorem 12, first assertion, `hajlasz_theorem_12_closed_sets`
  (blueprint, section 5).
- [theories/HajlaszAreaFormula.v](theories/HajlaszAreaFormula.v): the
  area formula on each piece, the passage to the limit and the signed
  case (blueprint, section 6).
- [theories/HajlaszJacobianAgreement.v](theories/HajlaszJacobianAgreement.v):
  the differential of a Lipschitzian map agreeing with `f` on a set `F`
  equals the weak differential of `f` almost everywhere on `F`, by
  Gilbarg and Trudinger, Lemma 7.7, `hajlasz_jacobian_agreement`
  (blueprint, Lemma 6.2).
- [theories/HajlaszTheorem12Area.v](theories/HajlaszTheorem12Area.v):
  Theorem 12, second assertion, `hajlasz_theorem_12_area_nonnegative`
  and `hajlasz_theorem_12_area_summable` (blueprint, Theorems 6.3
  and 6.4).

From the repository root, run `make Hajlasz2000` to build this library and its dependencies.
