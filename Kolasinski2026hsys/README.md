# Kolasiński 2026

This subproject formalises Theorem 4.7 of S. Kolasiński, *Regularity for
H-systems of bounded distortion* (manuscript, 2026). The
theorem asserts local boundedness of weak solutions of the H-system whose
distortion is bounded where the solution is large.

The [H-system atlas](https://sk197876.github.io/math/Kolasinski2026hsys/atlas/) traces the declarations used by Theorem 4.7. Its geometric measure theory input is mapped in the [anisotropic Michael–Simon atlas](https://sk197876.github.io/math/DPGPR2026/atlas/).

The plan, with the dependency graph of the manuscript and the external results,
is [PLAN.md](PLAN.md). The proof uses the anisotropic Michael–Simon inequality
of De Philippis, Gennaioli, Pigati and Rindler in the form formalised in
[DPGPR2026](../DPGPR2026/README.md), the area formula of Hajłasz in
[Hajlasz2000](../Hajlasz2000/README.md), the continuity on spheres of
Giaquinta, Modica and Souček in [Giaquinta1998](../Giaquinta1998/README.md),
and Sobolev material from [GT2001](../GT2001/README.md) and
[Giusti2003](../Giusti2003/README.md).

The Rocq library is `Kolasinski2026`. From the repository root, run `make Kolasinski2026hsys` to compile the theorem and its dependencies.

## Contents

The principal theorem is `hsys_theorem_4_7` in
[theories/HsysTheorem47.v](theories/HsysTheorem47.v). It proves
`hsys_theorem_4_7_statement`, the statement of 4.7 fixed at the start of the
work in [theories/HsysWeakSolution.v](theories/HsysWeakSolution.v).
`Print Assumptions hsys_theorem_4_7` lists only the three axioms of `boolp`
(propositional extensionality, dependent functional extensionality and
constructive indefinite description). The [assumptions audit](tests/Assumptions.v) covers 93 results. Each depends only on these three axioms. The blueprint is
`blueprint/hsys_blueprint.tex`. Differences of form
or of route from the manuscript are recorded in
[docs/divergences.md](docs/divergences.md). The most important is the rectifiability hypothesis: the set `M` of 3.10 is proved countably
`(H^n, n)` rectifiable, and 4.1 is stated for rectifiable `M`, the form in
which the theorem of De Philippis, Gennaioli, Pigati and Rindler is
formalised in DPGPR2026.

The files, by item of the manuscript:

- 2.1, 2.2: [HsysNotation.v](theories/HsysNotation.v),
  [HsysNotationFacts.v](theories/HsysNotationFacts.v),
  [HsysC1c.v](theories/HsysC1c.v), [HsysSeparable.v](theories/HsysSeparable.v).
- 2.4 (weak solutions) and the statement of 4.7:
  [HsysWeakSolution.v](theories/HsysWeakSolution.v).
- 2.5: [HsysHadamard.v](theories/HsysHadamard.v).
- 2.7, 2.8: [HsysAdmissible.v](theories/HsysAdmissible.v),
  [HsysDistortionImage.v](theories/HsysDistortionImage.v),
  [HsysAdmissibleClosed.v](theories/HsysAdmissibleClosed.v),
  [HsysDistortionSet.v](theories/HsysDistortionSet.v).
- 3.1, 3.3, 3.4: [HsysBorelRepresentatives.v](theories/HsysBorelRepresentatives.v),
  [HsysPushSetting.v](theories/HsysPushSetting.v),
  [HsysPushSummable.v](theories/HsysPushSummable.v),
  [HsysMapContinuity.v](theories/HsysMapContinuity.v),
  [HsysPushBounds.v](theories/HsysPushBounds.v),
  [HsysPushLinear.v](theories/HsysPushLinear.v),
  [HsysPushCutoffs.v](theories/HsysPushCutoffs.v),
  [HsysPushMeasure.v](theories/HsysPushMeasure.v); the Radon measure of a
  Daniell integral in four layers, HsysDaniellRadon*.v.
- 3.2: the variation measure in four layers, HsysVariationMeasure*.v, and
  [HsysCompactMaps.v](theories/HsysCompactMaps.v).
- 3.6, first part: [HsysSphereTestStatement.v](theories/HsysSphereTestStatement.v),
  [HsysSphereOmega.v](theories/HsysSphereOmega.v),
  [HsysSphereTestFunction.v](theories/HsysSphereTestFunction.v),
  [HsysSphereTestIdentity.v](theories/HsysSphereTestIdentity.v),
  [HsysSphereFubini.v](theories/HsysSphereFubini.v),
  [HsysSphereTest.v](theories/HsysSphereTest.v).
- 3.6, second part: [HsysSphereValues.v](theories/HsysSphereValues.v),
  [HsysSpherePolar.v](theories/HsysSpherePolar.v),
  [HsysSphereIntegrand.v](theories/HsysSphereIntegrand.v),
  [HsysSphereContinuity.v](theories/HsysSphereContinuity.v),
  [HsysSphereRegularise.v](theories/HsysSphereRegularise.v),
  [HsysSphereAe.v](theories/HsysSphereAe.v),
  [HsysSphereTrace.v](theories/HsysSphereTrace.v),
  [HsysSphereRepresentative.v](theories/HsysSphereRepresentative.v),
  [HsysSphere.v](theories/HsysSphere.v).
- 3.7, 3.8: [HsysRegular.v](theories/HsysRegular.v),
  [HsysRegularUnique.v](theories/HsysRegularUnique.v).
- 3.10: [HsysStructure.v](theories/HsysStructure.v) and the eight files
  HsysStructure*.v of its proof.
- 4.1: [HsysDgpr.v](theories/HsysDgpr.v),
  [HsysDgprVariation.v](theories/HsysDgprVariation.v).
- 4.4: [HsysOde.v](theories/HsysOde.v), [HsysOdeTools.v](theories/HsysOdeTools.v).
- 4.6: [HsysCutoff.v](theories/HsysCutoff.v),
  [HsysRadialCutoff.v](theories/HsysRadialCutoff.v),
  [HsysLowerMassSetup.v](theories/HsysLowerMassSetup.v),
  [HsysLowerMassFunctionals.v](theories/HsysLowerMassFunctionals.v),
  [HsysLowerMassBound.v](theories/HsysLowerMassBound.v),
  [HsysLowerMass.v](theories/HsysLowerMass.v).
- 4.7: [HsysBoundedPsi.v](theories/HsysBoundedPsi.v),
  [HsysBoundedPacking.v](theories/HsysBoundedPacking.v),
  [HsysBoundedTail.v](theories/HsysBoundedTail.v),
  [HsysBounded.v](theories/HsysBounded.v),
  [HsysTheorem47.v](theories/HsysTheorem47.v).

Two assertions of 2.1, `J(A) • A(v) = 0` and the Hodge identity 2.1(3), are
not formalised; nothing on the path to 4.7 uses them.
