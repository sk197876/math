# Plan: Allard's regularity theorem

[README](../README.md) · [Divergences](divergences.md)

The present goal of the subproject is Allard's regularity theorem,
blueprint `al:8.RT`, stated at the beginning of Allard's section 8,
together with every item its proof uses. Items outside this dependency
closure are not formalised, nor is any item that would need a part of
Federer's book not yet present in the Federer library.

The closure is computed from the `\ref` and `\eqref` edges of
[sections2to5.tex](../blueprint/sections2to5.tex) and
[sections6to8.tex](../blueprint/sections6to8.tex). One edge is omitted.
The proof of `al:8.17` refers to `al:6.5` only for a pattern of argument,
which it repeats in full; following that edge would add 2.8(6), 3.4,
3.5(3), 5.6 and 6.3–6.5, none of which the proof of 8.17 uses. The
definition of the varifold tangents `VarTan` in `al:3.4` is used by
`al:3.4(1)` and is formalised with it.

The Federer citations of the closure are all formalised in the Federer
library, with one exception. Federer 5.2.5 and 5.2.6 enter only through
`mr:harmonic`; the blueprint replaces them by `new:ibp`,
`new:meanvalue`, `new:weyl` and `new:rellich`, which are proved from
formalised results. MathComp, mathcomp-analysis, Coquelicot, CoRN and
UniMath, as installed in the toolchain, contain no results on harmonic
functions, Laplacians or mean values that could replace these lemmas.
Their Federer prerequisites 3.1.6, 2.4.12, 2.6.2, 2.8.9, 2.8.18, 2.9.9,
2.9.20, 2.10.21, 2.10.35, 3.2.13 and 4.1.2 have public modules in the
Federer library. See the [Federer section guide](../../Federer1969/docs/chapter5/5.2.md) for the scope of 5.2.5 and 5.2.6.
Allard's example 4.7 is used nowhere and is not formalised.

The varifolds of the closure live in R^n: the theorem concerns
V ∈ V_k(R^n), and hypotheses on an open set U(a, R) are stated through
test fields supported in U(a, R). The setting U = R^n of sections 2 and 3
therefore suffices.

The table lists the items in an order compatible with their dependencies.

| Item | Blueprint | Uses | Status |
| --- | --- | --- | --- |
| `al:2.1` | [sections2to5.tex](../blueprint/sections2to5.tex#L22) | — | Formalised. |
| `al:2.2(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L74) | — | Formalised. |
| `al:2.3` | [sections2to5.tex](../blueprint/sections2to5.tex#L131) | — | Formalised. |
| `al:2.3(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L147) | — | Formalised. |
| `new:grass_compact` | [sections2to5.tex](../blueprint/sections2to5.tex#L188) | `al:2.3(1)` | Formalised. |
| `new:projection_formula` | [sections2to5.tex](../blueprint/sections2to5.tex#L203) | `al:2.3(1)` | Formalised. |
| `al:2.4` | [sections2to5.tex](../blueprint/sections2to5.tex#L248) | — | Formalised. |
| `al:2.5` | [sections2to5.tex](../blueprint/sections2to5.tex#L321) | — | Partly formalised: Federer's charts (3.1.19(4)), the submanifold predicate and smooth maps on M formalised; the maps of 2.5(c) not yet. |
| `new:charts` | [sections2to5.tex](../blueprint/sections2to5.tex#L370) | `al:2.5`, `new:projection_formula` | Partly formalised: chart existence, inverse, homeomorphism and tangent laws, smooth maps and the smooth tangent projector formalised; the converse to Allard's definition not yet. |
| `al:2.5(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L457) | `new:charts` | [Smooth form](../theories/AllardSecondFundamentalForm.v) and [class-two local form](../theories/AllardFiniteSecondFundamentalForm.v). |
| `al:2.5(2)–(3)` | [sections2to5.tex](../blueprint/sections2to5.tex#L457) | `al:2.5(1)` | [Smooth curvature](../theories/AllardSecondFundamentalForm.v) and the [class-two tangent trace](../theories/AllardFiniteMeanCurvature.v) used in MK2 Lemma 4.7. |
| `al:2.6(2)` | [sections2to5.tex](../blueprint/sections2to5.tex#L523) | — | Formalised. |
| `rem:2.6(2)` | [sections2to5.tex](../blueprint/sections2to5.tex#L533) | `al:2.6(2)` | Formalised. |
| `al:2.6(2)(a)` | [sections2to5.tex](../blueprint/sections2to5.tex#L549) | `rem:2.6(2)` | Formalised. |
| `new:countable_dense` | [sections2to5.tex](../blueprint/sections2to5.tex#L613) | — | Formalised. |
| `al:2.6(3)` | [sections2to5.tex](../blueprint/sections2to5.tex#L648) | `new:countable_dense`, `rem:2.6(2)` | Formalised. |
| `new:weak_metric` | [sections2to5.tex](../blueprint/sections2to5.tex#L687) | `al:2.6(2)(a)`, `new:countable_dense`, `rem:2.6(2)` | Formalised. |
| `al:2.7(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L712) | — | Formalised. |
| `al:2.7(2)` | [sections2to5.tex](../blueprint/sections2to5.tex#L740) | `al:2.6(2)(a)`, `al:2.7(1)` | Formalised. |
| `al:2.8(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L797) | — | Formalised. |
| `rem:2.8(3)` | [sections2to5.tex](../blueprint/sections2to5.tex#L813) | `al:2.3` | Formalised. |
| `al:2.8(2)` | [sections2to5.tex](../blueprint/sections2to5.tex#L827) | — | Formalised. |
| `al:2.8(4)` | [sections2to5.tex](../blueprint/sections2to5.tex#L851) | — | Formalised. |
| `new:rectifiable_equiv` | [sections2to5.tex](../blueprint/sections2to5.tex#L859) | `al:2.8(4)` | Formalised. |
| `new:simple_to_projection` | [sections2to5.tex](../blueprint/sections2to5.tex#L887) | `new:grass_compact` | Formalised. |
| `al:2.8(4)(a)` | [sections2to5.tex](../blueprint/sections2to5.tex#L903) | `al:2.8(2)`, `new:rectifiable_equiv`, `new:simple_to_projection` | Formalised. |
| `al:2.8(5)` | [sections2to5.tex](../blueprint/sections2to5.tex#L930) | `al:2.8(2)`, `al:2.8(4)(a)`, `rem:2.8(3)` | Formalised for U = R^n, with the corrected first conclusion of rem:2.8(5). |
| `al:3.2` | [sections2to5.tex](../blueprint/sections2to5.tex#L1129) | — | Formalised. |
| `al:3.2(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L1148) | `al:2.4`, `al:3.2`, `new:charts`, `new:projection_formula` | Formalised. |
| `al:3.2(2)` | [sections2to5.tex](../blueprint/sections2to5.tex#L1195) | `al:2.4`, `al:3.2(1)` | Formalised. |
| `al:3.3` | [sections2to5.tex](../blueprint/sections2to5.tex#L1212) | `new:countable_dense`, `rem:2.6(2)` | Formalised for M = U = R^n (`allard_3_3`); the support condition is void. |
| `al:3.4(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L1310) | `al:2.6(2)(a)`, `al:3.2`, `al:3.2(2)`, `al:3.3`, `new:charts`, `new:weak_metric` | Formalised for M = U = R^n: `allard_3_4_1`, `allard_3_4_2`, `allard_3_4_3`, with the definition `varifold_tangents` of `al:3.4`. |
| `al:3.5` | [sections2to5.tex](../blueprint/sections2to5.tex#L1387) | — | Formalised. |
| `al:3.5:lem` | [sections2to5.tex](../blueprint/sections2to5.tex#L1404) | `al:2.8(1)`, `al:2.8(4)(a)`, `al:3.5` | Formalised. |
| `new:density_tangent` | [sections2to5.tex](../blueprint/sections2to5.tex#L1445) | `al:2.8(2)`, `al:2.8(4)(a)`, `rem:2.8(3)` | Formalised. |
| `al:3.5(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L1515) | `al:2.8(5)`, `al:3.3`, `al:3.5`, `al:3.5:lem`, `new:density_tangent`, `rem:2.6(2)` | Formalised for k ≤ n: (a) (`allard_3_5_1_a`), (b) and (c) (`allard_3_5_1_c`). |
| `al:4.2` | [sections2to5.tex](../blueprint/sections2to5.tex#L1776) | — | Formalised for M = U = R^n: `first_variation`, `total_first_variation`, `total_first_variation_borel_regular`; additivity of δV in V for sums of varifolds not formalised. |
| `al:4.2:lem` | [sections2to5.tex](../blueprint/sections2to5.tex#L1795) | `al:4.2` | Formalised. |
| `al:4.3` | [sections2to5.tex](../blueprint/sections2to5.tex#L1820) | — | Formalised for M = U = R^n: 4.3(1)–(2) (`allard_4_3_2`), uniqueness of η (`allard_4_3_2_unique`), 4.3(3) (`allard_4_3_3_finite`, `allard_4_3_3_measurable`, `allard_4_3_3_decomposition`), 4.3(4) (`allard_4_3_4`) and 4.3(5) (`allard_4_3_5`); for varifolds in an open set, 4.3(2) with uniqueness (`allard_4_3_2_open`, `allard_4_3_2_open_unique`, [the local representation](../theories/AllardLocalFirstVariationRepresentation.v)); see [section4.md](section4.md). |
| `al:4.4` | [sections2to5.tex](../blueprint/sections2to5.tex#L1870) | `al:2.5(1)`, `al:3.2(1)`, `al:4.2:lem` | Not yet formalised. |
| `al:4.5` | [sections2to5.tex](../blueprint/sections2to5.tex#L1933) | `al:2.4`, `al:3.2(1)`, `new:charts`, `new:divergence` | Not yet formalised. |
| `new:divergence` | [sections2to5.tex](../blueprint/sections2to5.tex#L1897) | `al:2.2(1)`, `al:2.4`, `al:4.5`, `new:charts` | Not yet formalised. |
| `al:4.6(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L1977) | `al:2.3(1)`, `al:4.2:lem`, `al:4.3` | Done. [The zero-set tangency](../theories/AllardZeroSetTangency.v) proves it for \(U = \mathbf R^n\) (`allard_4_6_1`) with the coordinate gradient; the step "a nonnegative integrand with zero integral vanishes almost everywhere" uses the positive part of the integrand in \(\mathscr K(G_k(\mathbf R^n))\). [The open-set version](../theories/AllardZeroSetTangencyOpen.v) (`allard_4_6_1_open`) localises with `allard_radial_local_varifold` and reduces to the Euclidean case instead of repeating the computation in \(U\); the zero extension of a member of \(\mathscr D(U)\) is of class \(\infty\) on \(\mathbf R^n\). |
| `al:4.6(2)` | [sections2to5.tex](../blueprint/sections2to5.tex#L1998) | `al:4.6(1)` | Not yet formalised. |
| `al:4.6(3)` | [sections2to5.tex](../blueprint/sections2to5.tex#L2024) | `al:4.4`, `al:4.5`, `al:4.6(2)` | Not yet formalised. |
| `al:4.10(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L2165) | `al:2.3(1)`, `al:4.3`, `al:4.6(1)` | Done: `allard_4_10_1` in [the superlevel variation](../theories/AllardSuperlevelVariation.v) for \(\mathbf R^n\) and `allard_4_10_1_open` in [its open-set form](../theories/AllardSuperlevelVariationOpen.v), with the smooth profiles of [the slice profile](../theories/AllardSliceProfile.v) and Federer 2.4.9; the preliminary steps are in [the support agreement](../theories/AllardFirstVariationSupportAgreement.v). The profiles vanish on \(\{s \le r\}\) and equal 1 on \(\{s \ge r+h\}\) instead of using \(r \pm \delta/2\), so \(f\) need only be smooth near \(\operatorname{spt}\lVert V\rVert \cap \operatorname{spt} g \cap \{r \le f \le r+h\}\). \(\delta V(\chi g)\) is written with the field \(\eta\) of 4.3(2), a hypothesis in the open-set form (no local 4.3(2) yet); the integral over \(\{r < f < r+h\}\) is asserted for small \(h\); that \(V \restriction \{r < f\}\) is a varifold is part of the conclusion. |
| `al:4.10(2)` | [sections2to5.tex](../blueprint/sections2to5.tex#L2203) | `al:2.6(3)`, `al:4.10(1)` | Done for varifolds in an open set: `allard_4_10_2` in [the slice variation](../theories/AllardSliceVariation.v), without 2.6(3) (lower derivates on open sets and Federer 4.2.1); see [section6.md](section6.md). |
| `al:4.11` | [sections2to5.tex](../blueprint/sections2to5.tex#L2249) | — | Lower semicontinuity on open sets is proved for the whole Euclidean ambient space. The stationary-limit consequence on an open domain follows by evaluating each compact test within a compact cut. [section4.md](section4.md#411-p-442) |
| `al:4.12` | [sections2to5.tex](../blueprint/sections2to5.tex#L2258) | `al:3.2(2)`, `al:3.4(1)`, `al:4.11`, `al:4.2:lem` | Not yet formalised. |
| `al:5.1(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L2351) | `al:2.3(1)`, `al:4.2:lem`, `al:4.3` | [Radial test differential and projector pairing](../theories/AllardRadialTestDivergence.v) and [the initial integral identity](../theories/AllardRadialFirstVariation.v) for profiles constant near zero. [The radial mass and normal measures](../theories/AllardRadialCumulativeMeasures.v) and [the two signed-moment parts](../theories/AllardRadialVariationCumulative.v) give the three closed-ball cumulative functions. [The Stieltjes identity](../theories/AllardRadialStieltjesIdentity.v) writes the first variation identity in terms of these measures while retaining the polar field of 4.3(2). [The radial test construction](../theories/AllardRadialSmoothTest.v) supplies the smooth compactly supported vector field from the scalar profile. [Signed Stieltjes integration by parts](../theories/AllardRadialStieltjesParts.v) uses Federer 2.6.7 and retains the half-open endpoints. [The scalar cutoff](../theories/AllardRadialScalarCutoff.v) supplies the plateau and derivative bound used in [the uniform errors](../theories/AllardRadialProfileFlattening.v). [The flattened tests](../theories/AllardRadialFlattenedTests.v) have the stated differential and remain smooth. [The actual derivative primitive](../theories/AllardRadialDerivativePrimitive.v) and [the signed derivative cumulative functions](../theories/AllardRadialDerivativeCumulative.v) prepare the compact-test substitution in the distributional identity. [Compact profile bounds](../theories/AllardRadialScalarRegularity.v) give the Lipschitz bound and compact support of the derivative. [The integral error bounds](../theories/AllardRadialNormalError.v) use the fixed compact support and \(0\leq B(x,S)\leq \lvert x\rvert\) to apply the two uniform errors to the Stieltjes integrals. [Compact Stieltjes tests](../theories/AllardRadialCumulativeTest.v) identify the derivative paired with a closed-ray cumulative function with minus the original profile integral. [The cumulative densities](../theories/AllardRadialCumulativeDensity.v) are measurable and locally bounded, and their Lebesgue density measures are Radon. [The signed variation bound](../theories/AllardRadialVariationBound.v) controls the absolute cumulative moment by the radius times the variation in the closed ball. [The general radial profile identity](../theories/AllardRadialGeneralProfile.v) removes the restriction that the profile be constant near zero. [The derivative balance](../theories/AllardRadialDerivativeBalance.v) expresses the distributional identity after the compact Stieltjes substitution. [The scalar coordinate](../theories/AllardRadialScalarCoordinate.v) and [transported Radon measures](../theories/AllardRadialScalarTransport.v) identify derivatives and integrals with those on the Euclidean line. [The compact smooth test correspondence](../theories/AllardRadialTestProfiles.v) works in both directions. [Compact smooth approximation](../theories/AllardRadialCompactApproximation.v) extends a finite signed identity to compact continuous profiles. [The signed distribution](../theories/AllardRadialSignedDistribution.v) is zero when its derivative vanishes and its measures are carried by nonnegative radii. [The weighted radial values](../theories/AllardRadialWeightedValues.v) identify the distribution terms with the integrals of the cumulative densities and the radius weight. [The undifferentiated radial identity](../theories/AllardRadialDistributionBalance.v) combines the five measures and applies the zero-distribution result. [The logarithmic rate](../theories/AllardRadialLogarithmicRate.v) uses support to give positive mass and bounds the rate on the radial interval by outer variation divided by inner mass. [The integrating factor](../theories/AllardRadialIntegratingFactor.v) differentiates the actual product of the negative power and the exponential of the primitive. [Endpoint cancellation](../theories/AllardRadialEndpointBalance.v) cancels the two Lebesgue terms in the interval identities for this factor. [The scalar cutoff rule](../theories/AllardFirstVariationScalarProduct.v) gives the pointwise projected divergence used to localise the variation. [The translated varifold](../theories/AllardRadialTranslation.v) carries the weight, the first variation and the polar field to the centre \(a\); [the Euclidean identity](../theories/AllardMonotonicityIdentity.v) proves 5.1(1) at any centre for a varifold on R^n (`allard_5_1_1_euclidean`), and [the monotonicity formula](../theories/AllardMonotonicityFormula.v) proves 5.1(1) for \(V \in \mathbf V_k(U)\) with \(U\) open (`allard_5_1_1`). Done, with these divergences: the polar field of 4.3(2) is not formalised for varifolds in \(U\), so the theorem provides a field \(\eta\) with \(\lvert\eta\rvert \le 1\) representing \(\delta V\) on test fields supported in \(\mathbf B(a,s)\) and computes \(\delta V(\kappa(V,a,t))\) with it; \(s < \operatorname{dist}(a, \mathbf R^n \setminus U)\) is written \(\mathbf B(a,s) \subseteq U\); \(\operatorname{dist}(a, \operatorname{spt}\lVert V\rVert) < r\) is written as the existence of a support point within distance \(r\) of \(a\). |
| `al:5.1(2)` | [sections2to5.tex](../blueprint/sections2to5.tex#L2376) | `al:5.1(1)` | Done: `allard_5_1_2` and `allard_5_1_2_upper_semicontinuous` in [the density identity](../theories/AllardMonotonicityDensity.v); the first two assertions also as `allard_5_1_2_monotonicity` in [the monotonicity lemma file](../theories/AllardMonotonicityLemma.v). The identity is translated and localised from the stationary radial identity at the origin and passes to the limit along \(r_j = r/(j+2)\) by Federer 2.4.7. Stationarity is written \(\lVert\delta V\rVert U = 0\); \(r < \operatorname{dist}(a, \mathbf R^n \setminus U)\) is written \(\mathbf B(a,r) \subseteq U\); the integral over \(\mathbf B(a,r) \times G(n,k)\) is the integral of an integrand vanishing off \(0 < \lvert x-a\rvert \le r\); upper semicontinuity is stated pointwise. |
| `al:5.1(3)` | [sections2to5.tex](../blueprint/sections2to5.tex#L2401) | `al:4.3`, `al:5.1(1)` | Done: `allard_5_1_3` in [the monotonicity lemma file](../theories/AllardMonotonicityLemma.v), from the step `allard_5_1_monotone_step` of [the monotonicity formula](../theories/AllardMonotonicityFormula.v). \(R < \operatorname{dist}(a, \mathbf R^n \setminus U)\) is written \(\mathbf B(a,R) \subseteq U\); the hypothesis \(a \in \operatorname{spt}\lVert V\rVert\) is kept but not needed. |
| `al:5.1(4)` | [sections2to5.tex](../blueprint/sections2to5.tex#L2420) | `al:4.3`, `al:5.1(3)` | Done: `allard_5_1_4` in [the density existence file](../theories/AllardDensityExistence.v), with the local form of 4.3(3) (`allard_4_3_3_local`, the ratio as the common limit of the ball ratios) and \(\lVert V\rVert(U \setminus \operatorname{spt}\lVert V\rVert) = 0\), both by exhausting \(U\) with compact sets and localising. \(\lVert\delta V\rVert\) Radon on \(U\) is written as finiteness on compact subsets of \(U\). Divergence (route): measurability of \(\Theta^k(\lVert V\rVert, \cdot)\) follows from the Borel measurability of the upper density in the Federer library and almost-everywhere equality, not from upper semicontinuity of \(x \mapsto \lVert V\rVert \mathbf B(x,t)\) and rational \(t\). |
| `al:5.2(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L2435) | `al:2.5(1)`, `al:4.4` | Not yet formalised. |
| `al:5.2(2)` | [sections2to5.tex](../blueprint/sections2to5.tex#L2453) | `al:2.6(3)`, `al:4.10(1)`, `al:4.4`, `al:5.1(1)`, `al:5.1(2)`, `al:5.1(3)`, `al:5.2(1)` | Not yet formalised. |
| `al:5.3` | [sections2to5.tex](../blueprint/sections2to5.tex#L2541) | `al:4.6(3)`, `al:5.1(2)`, `al:5.2(2)` | Not yet formalised. |
| `al:5.4` | [sections2to5.tex](../blueprint/sections2to5.tex#L2586) | `al:2.6(2)(c)`, `al:2.7(2)`, `al:5.1(3)`, `al:5.1(4)` | The version with a common subsequence of bounded variation and vanishing mass below the density threshold is proved in [AllardWeakDensityLowerBound.v](../theories/AllardWeakDensityLowerBound.v). The proof restricts the weights to the density stratum, uses 2.7(2) to find nearby centres, and applies 5.1(3) before passing to the weak limit. The printed statement is recorded in [AllardConeStatement.v](../theories/AllardConeStatement.v). The need for a common subsequence is explained in [divergences.md](divergences.md#section-5). |
| `al:5.5(1)` | [sections2to5.tex](../blueprint/sections2to5.tex#L2624) | `al:2.6(2)(a)`, `al:2.8(2)`, `al:3.3`, `al:3.4(1)`, `al:3.5(1)`, `al:4.12`, `al:4.3`, `al:5.1(2)`, `al:5.1(4)`, `al:5.3`, `al:5.4`, `new:weak_metric` | Not yet formalised. |
| `new:mono` | [sections6to8.tex](../blueprint/sections6to8.tex#L26) | `al:4.3`, `al:5.1(1)`, `al:5.1(3)` | Done: `allard_new_mono` proves the exact statement `allard_new_mono_statement` of [the statement file](../theories/AllardMonotonicityLemmaStatement.v); `allard_monotonicity_density` is the same result without the hypothesis \(1 \le k\), which the proof does not use. |
| `al:6.1` | [sections6to8.tex](../blueprint/sections6to8.tex#L58) | `al:4.10(2)`, `new:mono` | Done: `allard_6_1` in [the final form](../theories/AllardSplittingFinal.v), from `allard_6_1_of_statements` in [the splitting lemma](../theories/AllardSplittingLemma.v) with new:mono and 4.10(2); see [section6.md](section6.md). |
| `al:6.2` | [sections6to8.tex](../blueprint/sections6to8.tex#L237) | `al:6.1`, `new:mono` | Done: `allard_6_2` in [the final form](../theories/AllardSplittingFinal.v), from `allard_6_2_of_statements` in [the density sum](../theories/AllardDensitySum.v); see [section6.md](section6.md). |
| `new:cutoff` | [sections6to8.tex](../blueprint/sections6to8.tex#L748) | — | Not yet formalised. |
| `al:7.1` | [sections6to8.tex](../blueprint/sections6to8.tex#L776) | `al:2.3(1)`, `al:2.7(1)`, `al:4.2:lem`, `al:4.3`, `al:5.1(1)` | Statement only: `allard_7_1_statement` in [the statement file](../theories/AllardIsoperimetricStatement.v), for every positive integer with the covering property of 2.7(1) in place of \(\beta(n)\) (a stronger statement; the proof uses only the property); the power \((\int \phi \,d\lVert V\rVert)^{1/k}\) is taken of the finite value of the integral. |
| `al:8.2` | [sections6to8.tex](../blueprint/sections6to8.tex#L1341) | `al:3.2(1)`, `al:3.2(2)`, `al:4.2:lem` | Not yet formalised. |
| `al:8.3` | [sections6to8.tex](../blueprint/sections6to8.tex#L1373) | `al:4.10(1)`, `al:7.1`, `new:cutoff` | Not yet formalised. |
| `new:conv_plane` | [sections6to8.tex](../blueprint/sections6to8.tex#L1432) | `al:2.6(2)(a)` | Not yet formalised. |
| `al:8.4` | [sections6to8.tex](../blueprint/sections6to8.tex#L1461) | `al:2.6(2)(a)`, `al:4.11`, `al:5.1(2)`, `al:5.3`, `al:5.4`, `al:8.3`, `new:conv_plane`, `new:weak_metric` | Not yet formalised. |
| `al:8.5` | [sections6to8.tex](../blueprint/sections6to8.tex#L1507) | `al:4.3`, `al:5.1(1)`, `al:8.3` | Not yet formalised. |
| `al:8.6` | [sections6to8.tex](../blueprint/sections6to8.tex#L1548) | `al:5.1(1)`, `al:8.5` | Not yet formalised. |
| `al:8.8` | [sections6to8.tex](../blueprint/sections6to8.tex#L1594) | `al:2.6(2)(a)`, `al:3.2(2)`, `al:4.11`, `al:5.1(2)`, `al:5.3`, `al:5.4`, `al:8.2`, `al:8.4`, `al:8.5`, `al:8.6`, `new:conv_plane` | Not yet formalised. |
| `al:8.9(1)` | [sections6to8.tex](../blueprint/sections6to8.tex#L1700) | `al:2.3(1)` | Not yet formalised. |
| `al:8.9(2)` | [sections6to8.tex](../blueprint/sections6to8.tex#L1713) | — | [AllardProjectorProductTrace.v](../theories/AllardProjectorProductTrace.v). |
| `al:8.9(3)` | [sections6to8.tex](../blueprint/sections6to8.tex#L1725) | — | [AllardProjectionDifferenceNorm.v](../theories/AllardProjectionDifferenceNorm.v). The equal-rank cross norms use the least eigenspaces of the two adjoint Gram maps, with the zero-rank case checked directly. |
| `al:8.9(4)` | [sections6to8.tex](../blueprint/sections6to8.tex#L1756) | `al:8.9(1)`, `al:8.9(2)` | Not yet formalised. |
| `al:8.9(5)` | [sections6to8.tex](../blueprint/sections6to8.tex#L1775) | `al:8.9(3)` | The two graph projection estimates are proved in [AllardGraphProjectionBounds.v](../theories/AllardGraphProjectionBounds.v). The slope maps are extended by zero on the orthogonal complement of their common domain. |
| `al:8.11` | [sections6to8.tex](../blueprint/sections6to8.tex#L1805) | `al:2.3(1)`, `al:4.2`, `al:8.2`, `al:8.9(2)`, `al:8.9(3)`, `new:cutoff` | Not yet formalised. |
| `al:8.12` | [sections6to8.tex](../blueprint/sections6to8.tex#L1870) | `al:2.7(1)`, `al:2.8(2)`, `al:6.2`, `al:8.11` | Not yet formalised. |
| `al:8.13` | [sections6to8.tex](../blueprint/sections6to8.tex#L2121) | `al:2.3(1)`, `al:4.2:lem`, `al:8.9(2)`, `al:8.9(3)`, `new:cutoff` | Not yet formalised. |
| `al:8.14` | [sections6to8.tex](../blueprint/sections6to8.tex#L2168) | `al:2.3(1)`, `al:2.4` | Not yet formalised. |
| `new:ibp` | [sections6to8.tex](../blueprint/sections6to8.tex#L2277) | — | Not yet formalised. |
| `new:meanvalue` | [sections6to8.tex](../blueprint/sections6to8.tex#L2309) | `new:ibp` | Not yet formalised. |
| `al:8.15` | [sections6to8.tex](../blueprint/sections6to8.tex#L2359) | `mr:harmonic`, `new:meanvalue` | Not yet formalised. |
| `new:rellich` | [sections6to8.tex](../blueprint/sections6to8.tex#L2441) | `new:ibp` | Not yet formalised. |
| `new:weyl` | [sections6to8.tex](../blueprint/sections6to8.tex#L2396) | `mr:harmonic`, `new:meanvalue` | Not yet formalised. |
| `al:8.16` | [sections6to8.tex](../blueprint/sections6to8.tex#L2505) | `al:2.4`, `al:2.8(5)`, `al:3.2(1)`, `al:3.2(2)`, `al:3.5(1)`, `al:4.2:lem`, `al:5.5(1)`, `al:8.12`, `al:8.13`, `al:8.14`, `al:8.15`, `al:8.2`, `al:8.9(3)`, `al:8.9(4)`, `al:8.9(5)`, `new:cutoff`, `new:density_tangent`, `new:ibp`, `new:rellich`, `new:weyl`, `rem:2.6(2)` | Not yet formalised. |
| `mr:harmonic` | [sections6to8.tex](../blueprint/sections6to8.tex#L2251) | `al:8.16`, `new:ibp`, `new:rellich` | Not yet formalised. |
| `al:8.17` | [sections6to8.tex](../blueprint/sections6to8.tex#L2925) | `al:2.1`, `al:2.6(2)(a)`, `al:3.4(1)`, `al:4.12`, `al:4.6(3)`, `al:8.12`, `al:8.16`, `al:8.6`, `new:grass_compact` | Not yet formalised. |
| `al:8.18` | [sections6to8.tex](../blueprint/sections6to8.tex#L3062) | — | Not yet formalised. |
| `al:8.19` | [sections6to8.tex](../blueprint/sections6to8.tex#L3082) | `al:8.12`, `al:8.17`, `al:8.18`, `al:8.9(3)`, `al:8.9(5)` | Not yet formalised. |
| `al:8.RT` | [sections6to8.tex](../blueprint/sections6to8.tex#L3225) | `al:3.2(2)`, `al:8.19`, `al:8.2`, `al:8.6`, `al:8.8`, `mr:harmonic`, `new:cutoff` | Not yet formalised. |
