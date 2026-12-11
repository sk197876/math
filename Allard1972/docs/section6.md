# Allard 6: the compactness theorem for integral varifolds (printed pp. 455–459)

[README](../README.md) · [Divergences](divergences.md) · the assumptions audit

Source numbering and printed pages refer to W. K. Allard, “On the first
variation of a varifold”, *Ann. of Math. (2)* 95 (1972), 417–491
(bibliography key `Allard1972`). Blueprint labels refer to
[blueprint/sections6to8.tex](../blueprint/sections6to8.tex).
This account covers varifolds in an open subset U of R^n, as in the
blueprint statement of 6.4.

## Integral varifolds in an open set (3.5 with M = U)

[AllardCompactnessStatement.v](../theories/AllardCompactnessStatement.v)
defines IV_k(U) (`is_local_integral_varifold`): a varifold in U
(`allard_local_varifold`) of the form Σ_i c_i v(E_i) with positive integers
c_i and H^k measurable sets E_i ⊆ U whose intersections with the compact
subsets of U are (H^k, k) rectifiable. The weight is
`local_varifold_weight`. [AllardLocalIntegralCut.v](../theories/AllardLocalIntegralCut.v)
proves that the part of such a varifold over a compact subset of U is an
integral varifold in R^n (`allard_local_integral_cut`).
[AllardLocalVarifoldOpenRestriction.v](../theories/AllardLocalVarifoldOpenRestriction.v)
restricts a varifold in U to an open subset U' (`allard_local_open_restrict`):
the restriction is a varifold in U', integral if V is, with the same weight,
total first variation and densities on U'.
[AllardLocalWeightRegularity.v](../theories/AllardLocalWeightRegularity.v)
shows that ‖V‖ is Borel regular and a derivation measure, and that
H^k(B) ≤ ‖V‖(B) where the upper density is positive, for V integral;
[AllardLocalIntegralDensity.v](../theories/AllardLocalIntegralDensity.v)
proves 3.5(1)(c) for integral varifolds in U (`allard_local_3_5_1_c`): the
density is a positive integer at ‖V‖ almost all points.

## 6.4 (pp. 458–459), compactness

`allard_6_4_statement` is the exact statement of blueprint al:6.4: for
U open in R^n, open sets G_1, G_2, … with union U and numbers
M_1, M_2, … ≥ 0, the set IV_k(U) ∩ {V : (‖V‖ + ‖δV‖)(G_i) ≤ M_i for
i = 1, 2, …} is compact in the weak topology of 2.6(2).
`allard_6_4` proves this compactness for \(1 \le k \le n\).
`allard_6_4_sequential` derives from it, with the metric of blueprint
new:weak_metric and the uniqueness in rem:2.6(2), that every sequence in
this set has a subsequence converging weakly to a member of the set.

`allard_6_4_local_open_bound` passes the bound on mass plus first
variation to the weak limit on each open member of the cover. It
uses the local lower semicontinuity of 4.11 and compactly supported
tests for both terms. `allard_6_4_of_integral_weak_closure` obtains the
compactness conclusion from the weak metrizability and compactness
of the mass-bounded family of 2.6(2).

`allard_6_4_positive_density` uses the open-cover bounds to
prove local finiteness of the first variations. The integral sequence
has density at least one almost everywhere. Applying 5.4 on each open
member of the cover gives the same lower density bound in the limit.
`allard_6_4_null_boundary_ball` chooses a compact ball inside any
open neighbourhood by avoiding the countably many radii whose spheres
have positive measure. Given integral cuts whose interiors cover the
domain, `allard_6_4_local_integral_from_cuts` glues their
integer-multiplicity representations on disjoint measurable pieces.

For the weak closure argument, `allard_6_4_ratio_centres` uses 2.7(2)
to choose nearby centres satisfying the ball ratio bound after
discarding finitely many indices. `allard_6_4_compact_cut_sequence`
passes weak convergence and integrality to a compact cut whose
boundary has zero limiting mass. `allard_6_4_diagonal` chooses a
single sequence of centre and index pairs across the scales of a
tangent sequence. `allard_integral_varifold_blowup` preserves
integrality under the rescaling by transporting each carrier and its
integer coefficient. `allard_6_4_blowup_variation_rate` combines
5.1(3) and 4.12(1) and exhibits the factor inverse to the dilation
in the bound on the rescaled first variation.
[AllardCompactnessCutRectifiable.v](../theories/AllardCompactnessCutRectifiable.v)
uses locality to apply 5.5(1) to the compact restrictions.
[AllardCompactnessPointMultiplicity.v](../theories/AllardCompactnessPointMultiplicity.v)
uses 6.3 to prove that the planar tangent multiplicities are integers.
[AllardCompactnessTheorem.v](../theories/AllardCompactnessTheorem.v)
covers the domain by interiors of compact balls with null limiting
boundary and assembles their integral representations. It then applies
the weak compactness of the mass-bounded family of 2.6(2).

[AllardLocalFiniteAmbientIntegral.v](../theories/AllardLocalFiniteAmbientIntegral.v)
shows that zero extension of a local integral varifold of finite mass
is integral in the ambient space and preserves stationarity on the
original open set. Menne (2010), 3.7 uses this to apply the ambient
stationary parallel-plane calculation to the weak limit in the unit ball.

## 6.1 (p. 456), the splitting lemma

[AllardSplittingLemma.v](../theories/AllardSplittingLemma.v) proves 6.1 in
the form of the blueprint (`allard_6_1_of_statements`): the varifold lies
in an open set W containing {x : dist(x, Y) ≤ R}, ‖δV‖ is a Radon measure,
Y has at least two elements and (9) has ‖V_j‖ on the right. The theorem
takes the blueprint lemma new:mono (`allard_new_mono_statement`, proved as
`allard_new_mono`) and 4.10(2) (`allard_4_10_2_statement` in
[AllardSliceVariationStatement.v](../theories/AllardSliceVariationStatement.v),
proved as `allard_4_10_2`) as hypotheses.
[AllardSplittingFinal.v](../theories/AllardSplittingFinal.v) discharges
them: `allard_6_1` and `allard_6_2` are the statements without
hypotheses. The proof follows the blueprint:
[AllardFiniteSetGeometry.v](../theories/AllardFiniteSetGeometry.v) supplies
the diameter of a finite set and the counting step;
[AllardSplittingFunction.v](../theories/AllardSplittingFunction.v) the
function f(x) = |T^⊥(x − ỹ)| with |S(grad f(x))| ≤ ‖S − T‖;
[AllardSplittingLocal.v](../theories/AllardSplittingLocal.v) the superlevel
varifolds and the tilt integral of 6.1(6), an upper integral of a
continuous nonnegative integrand;
[AllardLocalVarifoldRestriction.v](../theories/AllardLocalVarifoldRestriction.v)
the agreement of weights, densities and first variations over open sets;
[AllardSplittingSlices.v](../theories/AllardSplittingSlices.v) the
application of 4.10(2) to f and −f;
[AllardSliceSelection.v](../theories/AllardSliceSelection.v) and
[AllardSplittingLevel.v](../theories/AllardSplittingLevel.v) the choice of
the level t by the blueprint's averaged-function argument (strictness uses
σ < R); [AllardSplittingDensity.v](../theories/AllardSplittingDensity.v)
display (13) from new:mono;
[AllardSplittingPiece.v](../theories/AllardSplittingPiece.v) the estimates
(9)–(11) at one point. Θ^k(‖V‖, y) is given by a real function θ through
the graph of the density, the partition Y = Y_0 ∪ Y_1 ∪ Y_2 by identities
of finite sets, and (12) is stated in [0, ∞].

## 6.2 (p. 458)

[AllardDensitySum.v](../theories/AllardDensitySum.v) proves 6.2 in the form
of the blueprint (theorem al:6.2 and rem:6.2), by induction on ν
(`allard_6_2_of_statements`, with `allard_6_2_base` and `allard_6_2_step`),
under the same two hypotheses as 6.1. The plane T is quantified in the
property of γ (`allard_6_2_property`); the inequality is stated in [0, ∞];
M and ξ are chosen explicitly, using (1 + x)^k ≤ 1 + x k 2^k for
0 ≤ x ≤ 1.

## 6.3 (pp. 456–458)

`allard_6_3` proves that a positive plane multiplicity in a weak limit of
integral varifolds is a positive integer when the variations tend to zero
on a neighbourhood of the origin. `allard_6_3_neighbourhood` gives the
same conclusion for varifolds on an open subset. It passes to the tail
with finite variation and restricts to an open ball with compact closure
inside the given neighbourhood. The ambient statement takes that
neighbourhood open, which suffices by monotonicity of the variation.
It uses a zero limit superior for the nonnegative variations.
[AllardCompactnessInteger.v](../theories/AllardCompactnessInteger.v)
[AllardCompactnessIntegerNeighbourhood.v](../theories/AllardCompactnessIntegerNeighbourhood.v)

[AllardCompactnessBadBalls.v](../theories/AllardCompactnessBadBalls.v)
proves the Besicovitch covering estimate displayed in the proof of 6.3.
It applies 2.7(1) to the closed balls witnessing the mass or variation
defect and sums over the disjoint families. The finite-subset formulation
also applies if a selected family is infinite.
[AllardCompactnessFibreCount.v](../theories/AllardCompactnessFibreCount.v)
takes the strict finite-subset density bound supplied by 6.2 and shows
that the whole fibre is finite with density sum at most \(\nu - 1\).
[AllardCompactnessFibreGeometry.v](../theories/AllardCompactnessFibreGeometry.v)
derives the strict finite-subset bound by applying 6.2 in a single
projection fibre. The transverse bound gives the diameter estimate,
and the enlarged neighbourhood stays in the ball of radius \(\lambda r\).
The strict hypothesis \(\lambda^{k+2}d < \nu\) then gives the integer
bound \(\nu-1\).
[AllardCompactProjectionImage.v](../theories/AllardCompactProjectionImage.v)
constructs the image varifold under orthogonal projection for a varifold
carried by a compact set. It weights the pushforward by the tangential
Jacobian and fixes the projected plane as its second coordinate. The
construction gives a Radon measure and identifies its weight on every
base set. [AllardCompactProjectionWeak.v](../theories/AllardCompactProjectionWeak.v)
proves that this projection preserves weak convergence on a common
compact carrier by localising the pulled-back test functions to that
carrier.

The good-centre selection chooses a Borel set with the printed ball
inequalities. Strict failure of a closed-ball bound is open by
continuity as the radii decrease to the radius of the ball. A Borel
null envelope removes the exceptions to positive integer density.
The covering estimate bounds the mass discarded from the thin region.
[AllardCompactnessBadLocus.v](../theories/AllardCompactnessBadLocus.v)
[AllardCompactnessGoodCentres.v](../theories/AllardCompactnessGoodCentres.v)

The weak limit of the restrictions follows from the open and compact
set bounds when the common compact cut has null limiting boundary and
the discarded mass tends to zero. Continuous bounded weights preserve
weak convergence on these cuts. The tilt weight is the operator norm
of the difference of the two projections and takes values in \([0,1]\).
[AllardCompactnessRestrictedLimit.v](../theories/AllardCompactnessRestrictedLimit.v)
[AllardCompactnessWeakTilt.v](../theories/AllardCompactnessWeakTilt.v)
[AllardCompactnessPlaneTilt.v](../theories/AllardCompactnessPlaneTilt.v)

The linear image mass formula in 3.5(3) bounds the projected mass by
the fibre bound times the Hausdorff measure of the target disk. A
Hausdorff-null exceptional set where the source multiplicities differ
has a Hausdorff-null Lipschitz image. Isometric coordinates give the
open and closed plane-disk volumes, the null boundary, and the unit
tangential Jacobian of projection on the plane itself.
[AllardCompactnessProjectionMass.v](../theories/AllardCompactnessProjectionMass.v)
[AllardPlaneDiskVolume.v](../theories/AllardPlaneDiskVolume.v)

The parameters are the least integer \(\nu>d\) and a number
\(1<\lambda<2\) with \(\lambda^{k+2}d<\nu\). The whole-space open-set
bound for the projected measures passes the eventual comparison
\((\nu-1)\mathcal H^k(\text{disk})\) to the limit. Once the limiting
projected mass is \(d\mathcal H^k(\text{disk})\), this yields
\(d=\nu-1\).
[AllardCompactnessParameters.v](../theories/AllardCompactnessParameters.v)
[AllardCompactnessIntegerLimit.v](../theories/AllardCompactnessIntegerLimit.v)

The proof uses the printed closed balls in the centre and fibre
estimates. It takes the good centres in the interior of a compact cut
whose boundary has zero limiting mass, so the first variation and tangent
densities agree locally with those of the original varifolds. The
vanishing tilt and discarded mass give the weak plane limit after
restriction. The compact projection uses the same positive integer
density on each good fibre as the original varifold.
[AllardCompactnessSelectSequence.v](../theories/AllardCompactnessSelectSequence.v)
[AllardCompactnessFibreLimit.v](../theories/AllardCompactnessFibreLimit.v)
[AllardCompactnessLocalInteger.v](../theories/AllardCompactnessLocalInteger.v)

## 4.10(2) for varifolds in an open set

[AllardSliceVariation.v](../theories/AllardSliceVariation.v) proves the
statement of 4.10(2) used by 6.1 (`allard_4_10_2`). The proof localises the
proof of 4.10(1) for U open to compact subsets C of U, where η comes from
4.3(2) for a varifold of R^n agreeing with V near C, and exhausts U by
compact sets. It does not differentiate the family of measures μ_r by
2.6(3): for every open G in the interior of C the lower right derivate of
r ↦ μ(π^{-1}[G] ∩ {a < f ≤ r}) replaces μ'(r)(G) and is integrated by the
interval estimate of Federer 4.2.1 (which rests on 2.9.19); open sets
replace the test functions φ, and Borel sets follow by outer regularity of
‖δV‖ and ‖V‖. The bands {a < f < r} are used for every r < b, so the
passage b' → b− is not needed. The interval estimate is used through the
Federer module CurrentSliceMonotoneIntegral.
