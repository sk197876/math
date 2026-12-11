# Allard 4.2 and 4.3: the first variation, its total variation, its representation and the generalised mean curvature (printed pp. 434–435)

[README](../README.md) · [Divergences](divergences.md) · the assumptions audit

Source numbering and printed pages refer to W. K. Allard, “On the first
variation of a varifold”, *Ann. of Math. (2)* 95 (1972), 417–491
(bibliography key `Allard1972`). Blueprint labels refer to
[blueprint/sections2to5.tex](../blueprint/sections2to5.tex).
This account covers 4.2 and its lemma for M = U = R^n: the integral
formulation and its Euclidean simplification
([AllardFirstVariation.v](../theories/AllardFirstVariation.v)), and the
functional δV, the calculus of test fields and the total variation ‖δV‖
([AllardFirstVariationFunctional.v](../theories/AllardFirstVariationFunctional.v)).
For M = U = R^n it also covers 4.3: the representation 4.3(1)–(2) of δV
by integration with respect to ‖δV‖
([AllardFirstVariationRepresentation.v](../theories/AllardFirstVariationRepresentation.v)),
the uniqueness of η(V; ·)
([AllardFirstVariationUniqueness.v](../theories/AllardFirstVariationUniqueness.v)),
the derivative ‖δV‖ / ‖V‖ and the decomposition 4.3(3)
([AllardFirstVariationDerivative.v](../theories/AllardFirstVariationDerivative.v)),
and the generalised mean curvature with 4.3(4)–(5)
([AllardMeanCurvature.v](../theories/AllardMeanCurvature.v)).
It does not present the general-manifold formulation of 4.2 and 4.3.

| Allard | Rocq | Interpretation |
| --- | --- | --- |
| Compactly supported smooth test field | `is_first_variation_test_field` | A field `g` on an open subset `W` of Euclidean space, infinitely differentiable on `W`, with actual continuous class-one differential `Dg` and compact support inside `W`. |
| Support of a vector field | `first_variation_support` | `W` intersected with the closure of the nonzero locus in the Euclidean metric topology. |
| First-variation integrand | `first_variation_integrand` | `(Dg(x) o S) bullet S`, where `S` is regarded as an orthogonal projector. |
| Simplified Euclidean integrand | `simplified_first_variation_integrand` | `Dg(x) bullet S`, using the idempotence and symmetry of projectors. |
| First-variation value relation | `has_first_variation_value` | The original integral has a given extended-real value. No value is assigned when it is undefined. |
| Simplified value relation | `has_simplified_first_variation_value` | The simplified integral has a given extended-real value, allowing undefined or infinite values. |
| Stationarity | `is_stationary_first_variation`, `is_stationary_simplified_first_variation` | The respective integral relation holds at zero for every test field on Euclidean space. |

The simplified formula follows from Allard 2.3(5) and projector
idempotence directly: `(A o S) o S = A o S` and
`(A o S) bullet S = A bullet S`. The graph equivalence of the extended-real
integrals preserves their undefined and infinite values instead of assigning
an arbitrary finite default.

| Assertion | Rocq | Status |
| --- | --- | --- |
| `(A o S) bullet S = A bullet S`. | [`allard_4_2_lem`](../theories/AllardFirstVariation.v#L97) | Formalised. |
| Pointwise equality of the two integrands. | [`first_variation_integrand_simplified`](../theories/AllardFirstVariation.v#L113) | Formalised. |
| Equivalence of their integral values, for every extended-real candidate. | [`first_variation_value_simplified_iff`](../theories/AllardFirstVariation.v#L121) | Formalised. |
| Equivalence of stationarity in the two formulations. | [`stationary_first_variation_simplified_iff`](../theories/AllardFirstVariation.v#L155) | Formalised. |
| For a test field g, [(x, S) ↦ Dg(x) • S] belongs to K(G_k(R^n)); δV(g) = ∫ Dg(x) • S dV(x, S) is a real number. | [`first_variation_integrand_K`](../theories/AllardFirstVariationFunctional.v#L120), [`first_variation`](../theories/AllardFirstVariationFunctional.v#L153), [`first_variation_integral`](../theories/AllardFirstVariationFunctional.v#L159) | Formalised. |
| δV is linear on X(R^n), and δ commutes with multiplication of V by positive numbers. | [`first_variation_add`](../theories/AllardFirstVariationFunctional.v#L305), [`first_variation_scale`](../theories/AllardFirstVariationFunctional.v#L322), [`first_variation_sum`](../theories/AllardFirstVariationFunctional.v#L457), [`first_variation_measure_scale`](../theories/AllardFirstVariationFunctional.v#L852) | Formalised. |
| δ commutes with sums of varifolds. | — | Not formalised. |
| Test fields: a smooth map with differential vanishing off a compact set; zero, sums, real multiples, finite sums and products χ g with a smooth real valued χ, with D(χ g) = Dχ · g + χ Dg; uniqueness of the differential; boundedness. | [`test_field_intro`](../theories/AllardFirstVariationFunctional.v#L188), [`test_field_zero`](../theories/AllardFirstVariationFunctional.v#L214), [`test_field_add`](../theories/AllardFirstVariationFunctional.v#L231), [`test_field_scale`](../theories/AllardFirstVariationFunctional.v#L255), [`test_field_product`](../theories/AllardFirstVariationFunctional.v#L272), [`test_field_differential_unique`](../theories/AllardFirstVariationFunctional.v#L293), [`test_field_sum`](../theories/AllardFirstVariationFunctional.v#L434), [`test_field_bounded`](../theories/AllardFirstVariationFunctional.v#L864) | Formalised. |
| ‖δV‖(G) = sup {δV(g) : g ∈ X(R^n), spt g ⊆ G and \|g\| ≤ 1} for open G. | [`first_variation_open_mass`](../theories/AllardFirstVariationFunctional.v#L344), [`total_first_variation`](../theories/AllardFirstVariationFunctional.v#L352), [`total_first_variation_open`](../theories/AllardFirstVariationFunctional.v#L405) | Formalised. |
| ‖δV‖ is a Borel regular measure over R^n, and the largest one determined by its values on open sets. | [`first_variation_open_mass_cover`](../theories/AllardFirstVariationFunctional.v#L555), [`total_first_variation_is_measure`](../theories/AllardFirstVariationFunctional.v#L682), [`total_first_variation_separated`](../theories/AllardFirstVariationFunctional.v#L756), [`total_first_variation_borel_regular`](../theories/AllardFirstVariationFunctional.v#L795), [`total_first_variation_largest`](../theories/AllardFirstVariationFunctional.v#L839) | Formalised, without any finiteness hypothesis. |
| \|δV(g)\| ≤ M ‖δV‖(G) if spt g ⊆ G, G is open and \|g\| ≤ M. | [`first_variation_bound`](../theories/AllardFirstVariationFunctional.v#L895) | Formalised. |
| V is stationary if δV = 0, and stationary in an open set G if ‖δV‖(G) = 0; δV = 0 if and only if ‖δV‖(R^n) = 0. | [`is_stationary_in`](../theories/AllardFirstVariationFunctional.v#L931), [`stationary_first_variation_zero`](../theories/AllardFirstVariationFunctional.v#L937), [`stationary_total_first_variation`](../theories/AllardFirstVariationFunctional.v#L952) | Formalised. |
| Every test field is the value of a member of Federer's space D(R^n, R^n), and conversely; δV is a linear function on D(R^n, R^n). | [`test_space_field`](../theories/AllardFirstVariationRepresentation.v#L84), [`test_field_lift`](../theories/AllardFirstVariationRepresentation.v#L104), [`first_variation_distribution`](../theories/AllardFirstVariationRepresentation.v#L156), [`first_variation_distribution_field`](../theories/AllardFirstVariationRepresentation.v#L171) | Formalised. |
| If ‖δV‖ is finite on compact sets, then δV has locally finite variation in the sense of Federer 4.1.5, and Federer's representation supplies a Radon measure ρ and a ρ measurable field of unit dual vectors. | [`first_variation_distribution_finite`](../theories/AllardFirstVariationRepresentation.v#L200), [`first_variation_distribution_representation`](../theories/AllardFirstVariationRepresentation.v#L274) | Formalised. |
| The measure ρ of Federer 4.1.5 is ‖δV‖. | [`representation_open_le`](../theories/AllardFirstVariationRepresentation.v#L397), [`representation_open_ge`](../theories/AllardFirstVariationRepresentation.v#L443), [`representation_measure_eq`](../theories/AllardFirstVariationRepresentation.v#L493) | Formalised, on all subsets of R^n. |
| 4.3(1)–(2): if ‖δV‖ is a Radon measure, there is a ‖δV‖ measurable η(V; ·) with \|η\| ≤ 1, \|η(V; x)\| = 1 for ‖δV‖ almost all x, and δV(g) = ∫ g(x) • η(V; x) d‖δV‖ x for g ∈ X(R^n). Clause 4.3(1) is void for M = R^n. | [`representation_field`](../theories/AllardFirstVariationRepresentation.v#L516), [`representation_field_bound`](../theories/AllardFirstVariationRepresentation.v#L529), [`representation_field_unit`](../theories/AllardFirstVariationRepresentation.v#L537), [`representation_field_measurable`](../theories/AllardFirstVariationRepresentation.v#L554), [`representation_integral`](../theories/AllardFirstVariationRepresentation.v#L574), [`allard_4_3_2`](../theories/AllardFirstVariationRepresentation.v#L607) | Formalised for M = U = R^n. |
| η(V; ·) is unique up to ‖δV‖ null sets: two ‖δV‖ measurable fields with values in the closed unit ball satisfying 4.3(2) agree ‖δV‖ almost everywhere. | [`polar_field_measurable`](../theories/AllardFirstVariationUniqueness.v#L127), [`competitor_action`](../theories/AllardFirstVariationUniqueness.v#L208), [`competitor_density_unique`](../theories/AllardFirstVariationUniqueness.v#L318), [`representation_field_unique`](../theories/AllardFirstVariationUniqueness.v#L332), [`allard_4_3_2_unique`](../theories/AllardFirstVariationUniqueness.v#L354) | Formalised for M = U = R^n. |
| The centred closed balls form a Vitali relation for every Radon measure over R^n (Federer 2.8.18), and ‖V‖ with these balls is a standing context for differentiation (Federer 2.9.1). | [`euclidean_radon_centered_vitali`](../theories/AllardFirstVariationDerivative.v#L55), [`radon_derivation_measure`](../theories/AllardFirstVariationDerivative.v#L87), [`radon_derivation_context`](../theories/AllardFirstVariationDerivative.v#L98), [`euclidean_centered_density_geometry`](../theories/AllardFirstVariationDerivative.v#L110) | Supporting lemmas. |
| If G is open and ‖V‖(G) = 0, then ‖δV‖(G) = 0. | [`first_variation_weight_null_open`](../theories/AllardFirstVariationDerivative.v#L135) | Supporting lemma. |
| 4.3(3): ‖δV‖ / ‖V‖ is the derivative along centred closed balls; for ‖V‖ almost all x it is a real number q ≥ 0 and ‖δV‖ B(x, r) / ‖V‖ B(x, r) → q as r → 0+; it is ‖V‖ measurable; {x : ‖δV‖ / ‖V‖(x) = ∞} is ‖V‖ null; and ‖δV‖(B) = ∫_B ‖δV‖ / ‖V‖ d‖V‖ + ‖δV‖_sing(B) for Borel sets B. | [`first_variation_density`](../theories/AllardFirstVariationDerivative.v#L127), [`allard_4_3_3_finite`](../theories/AllardFirstVariationDerivative.v#L179), [`allard_4_3_3_measurable`](../theories/AllardFirstVariationDerivative.v#L217), [`allard_4_3_3_singular_null`](../theories/AllardFirstVariationDerivative.v#L206), [`allard_4_3_3_null_balls`](../theories/AllardFirstVariationDerivative.v#L226), [`allard_4_3_3_decomposition`](../theories/AllardFirstVariationDerivative.v#L238) | Formalised for M = U = R^n. |
| The real value of ‖δV‖ / ‖V‖, the generalised mean curvature h(V; x) = −(‖δV‖ / ‖V‖(x)) η(V; x) and ‖δV‖_sing. | [`first_variation_density_value`](../theories/AllardMeanCurvature.v#L90), [`generalised_mean_curvature`](../theories/AllardMeanCurvature.v#L110), [`singular_first_variation`](../theories/AllardMeanCurvature.v#L116) | Definitions. |
| A ‖δV‖ measurable real function agrees ‖δV‖ almost everywhere with a Borel function F, and then (‖δV‖ / ‖V‖) f = (‖δV‖ / ‖V‖) F ‖V‖ almost everywhere. | [`singular_set_borel`](../theories/AllardMeanCurvature.v#L148), [`continuous_part_almost`](../theories/AllardMeanCurvature.v#L175), [`first_variation_density_value_measurable`](../theories/AllardMeanCurvature.v#L208), [`first_variation_borel_version`](../theories/AllardMeanCurvature.v#L223), [`eta_measurable_vector`](../theories/AllardMeanCurvature.v#L271) | Supporting lemmas. |
| 4.3(4): h(V; ·) is ‖V‖ measurable; the clause h(V; x) ∈ Tan(M, x) is void for M = R^n. | [`mean_curvature_inner`](../theories/AllardMeanCurvature.v#L301), [`allard_4_3_4`](../theories/AllardMeanCurvature.v#L312) | Formalised for M = U = R^n. |
| 4.3(5): if g is a Borel field with ∫ \|g\| d‖δV‖ < ∞, then ∫ g • η(V; ·) d‖δV‖ = −∫ g • h(V; ·) d‖V‖ + ∫ g • η(V; ·) d‖δV‖_sing, all three integrals being real numbers. | [`allard_4_3_5`](../theories/AllardMeanCurvature.v#L336) | Formalised for M = U = R^n. |
| The general-manifold formulation of 4.2 and 4.3. | — | Not formalised. |

In [AllardFirstVariation.v](../theories/AllardFirstVariation.v) the first
variation is a relation between V, Dg and a candidate value, with no
existence or finiteness assertion for the integral beyond the literal
predicate; [AllardFirstVariationFunctional.v](../theories/AllardFirstVariationFunctional.v)
supplies the functional for varifolds and test fields. The principal
theorems are included in [tests/Assumptions.v](../tests/Assumptions.v); the
strict audit uses only the standard three assumptions documented in
`CONVENTIONS.md`.

The functional of
[AllardFirstVariationFunctional.v](../theories/AllardFirstVariationFunctional.v)
is the value `first_variation V Dg` of the integral, a real number. For a
test field g the differential Dg vanishes off the compact set spt g, and
Dg(x) • S = (Dg(x) ∘ S) • 1 by 2.3(5); hence [(x, S) ↦ Dg(x) • S] is
continuous with support in the compact set spt g × G(n, k), and the integral
exists for every varifold V.

For open G let γ(G) = sup {δV(g) : spt g ⊆ G, |g| ≤ 1}, and let
‖δV‖(A) = inf {γ(G) : A ⊆ G, G open}. The function γ is monotone, vanishes
on the empty set, and satisfies γ(W) ≤ Σ_{U ∈ C} γ(U) whenever the open sets
of C cover W: for an admissible g, a smooth partition of unity subordinate
to C (Federer 3.1.13) has only finitely many members v_s not vanishing on
spt g; with a member a(s) of C containing spt v_s and
χ_U = Σ_{a(s) = U} v_s, the fields χ_U g are admissible for U, their sum is
g, and δV(g) = Σ_U δV(χ_U g) ≤ Σ_U γ(U). By Federer 2.5.14, ‖δV‖ is a
measure with ‖δV‖(G) = γ(G) for open G. If G_1 and G_2 are disjoint, the
sum of admissible fields for G_1 and G_2 is admissible for G_1 ∪ G_2, so
γ(G_1) + γ(G_2) ≤ γ(G_1 ∪ G_2); for sets A and B at positive distance this
gives ‖δV‖(A) + ‖δV‖(B) ≤ ‖δV‖(A ∪ B), and open sets are ‖δV‖ measurable
by Carathéodory's criterion (Federer 2.3.2(9)). Every set lies in a G_δ
set of the same measure; hence ‖δV‖ is Borel regular. No finiteness of
‖δV‖ is used. If spt g ⊆ G and |g| ≤ M with 0 < M, then ± g / M is
admissible for G, which gives |δV(g)| ≤ M γ(G).

The representation 4.3(2) follows the blueprint proof of al:4.3 in the case
M = U = R^n, which is Federer 4.1.5. A test field g is the value of a member
ψ of Federer's space D(R^n, R^n), and the differential of ψ is Dg; thus δV
becomes a linear function on D(R^n, R^n). Let 0 ≤ f ∈ K(R^n), and let G be
an open ball containing spt f. If ψ ∈ D(R^n, R^n) and |ψ| ≤ f, then
spt ψ ⊆ spt f ⊆ G and |δV(ψ)| ≤ (sup f + 1) ‖δV‖(G) by 4.2; hence δV has
locally finite variation whenever ‖δV‖ is finite on compact sets, and
Federer 4.1.5 yields a Radon measure ρ and a ρ measurable field k of unit
dual vectors with δV(ψ) = ∫ ⟨ψ, k⟩ dρ. For open G, the inequality
ρ(G) ≤ ‖δV‖(G) follows from inner regularity, a cut-off function f with
f = 1 on a compact subset C of G (Federer 2.5.14) and
ρ(C) ≤ ∫ f dρ = sup {δV(ψ) : |ψ| ≤ f}; the inequality ‖δV‖(G) ≤ ρ(G)
follows from δV(g) ≤ ∫ |g| dρ ≤ ρ(G) for admissible g. Both measures are
the infima of their values on open supersets, so ρ = ‖δV‖. Finally
η(V; x) is the vector representing k(x) through the inner product
(Federer 1.7.1), so ⟨v, k(x)⟩ = v • η(V; x) and |η(V; x)| equals the dual
norm of k(x).

Uniqueness follows the proof of Federer 4.1.7 for bounded densities.
Let η be a ‖δV‖ measurable field with |η| ≤ 1 satisfying 4.3(2). Through
the polarity of Federer 1.7.1, η becomes a weakly measurable field of dual
vectors, and δV(ψ) = ∫ ⟨ψ, η⟩ d‖δV‖ for ψ ∈ D(R^n, R^n). Federer 4.1.5
extends this identity from D(R^n, R^n) to the compactly supported
continuous fields, which are L¹ limits of members of D(R^n, R^n). For each
coordinate e_i, the functions v • η and v • η(V; ·) are therefore two
lattice densities of the same Daniell integral; the Radon form of
Federer 2.5.14 makes them agree ‖δV‖ almost everywhere on each compact
set. Since R^n is a countable union of compact sets, the agreement holds
‖δV‖ almost everywhere, and the coordinate expansion gives η = η(V; ·)
almost everywhere. Federer 2.5.12 is not used directly: it concerns
Daniell integrals, and the passage to all of R^n needs the σ-compactness.

The decomposition 4.3(3) uses Federer 2.9. The centred closed balls form a
‖V‖ Vitali relation by 2.8.18, R^n being separable and directionally
limited. Federer 2.9.5 gives the radius limits and the finiteness of
‖δV‖ / ‖V‖ almost everywhere, 2.9.6 its measurability, and 2.9.7 and 2.9.15
identify the absolutely continuous part of ‖δV‖ with ‖δV‖ restricted to
the complement of W ∪ P, where W = {x : ‖δV‖ / ‖V‖(x) = ∞} and P is the
open set of points with a ‖V‖ null centred ball. Since ‖V‖(P) = 0 and P is
open, ‖δV‖(P) = 0: δV(g) is the integral of a bounded function over
π^{-1}[P] when spt g ⊆ P.

For 4.3(4)–(5), let f be ‖δV‖ measurable. By Federer 2.3.6 there is a
Borel function F with f = F ‖δV‖ almost everywhere; F is ‖V‖ measurable,
and by the density formula of 3.2.6 the products (‖δV‖ / ‖V‖) f and
(‖δV‖ / ‖V‖) F agree ‖V‖ almost everywhere. Applied to f = v • η(V; ·), this
gives the ‖V‖ measurability of v • h(V; ·). For 4.3(5), let f = g • η(V; ·).
The integral of f over R^n splits into its integrals over W and over its
complement; the first is the integral with respect to ‖δV‖_sing. The second
is the integral of F with respect to the absolutely continuous part, which
has density ‖δV‖ / ‖V‖ with respect to ‖V‖ (Federer 2.9.7); by 2.4.10 it is
∫ (‖δV‖ / ‖V‖) F d‖V‖ = −∫ g • h(V; ·) d‖V‖.

## 4.11 (p. 442)

For weakly convergent varifolds in the whole Euclidean space, the
total first variation of the limit on each open set is bounded by the
lower limit of the total first variations. The proof evaluates the
first variation against one admissible field using the compactly
supported integrand of 4.2. It passes to the lower limit for that
field, then takes the supremum over admissible fields. The
convergence premise uses the test-function formulation of 2.6(2)(b).
[AllardFirstVariationLowerLimit.v](../theories/AllardFirstVariationLowerLimit.v)

[AllardCompactnessOpenBounds.v](../theories/AllardCompactnessOpenBounds.v)
uses the argument of 4.11 for the combined weight and first variation
bound in the proof of 6.4 (pp. 458–459). It passes the sum of an
independent compact scalar test and variation test to the weak limit,
then takes both suprema. Integral closure in 6.4 remains open.

For varifolds over an arbitrary open domain, the stationary-limit
consequence applies when the total first variation on that domain
is bounded by a sequence tending to zero. A test field supported
inside a compact cut has the same first-variation integral for the cut
and the original varifold. This is the form used in Menne 2009, 2.6.
[AllardLocalLimitStationary.v](../theories/AllardLocalLimitStationary.v)

## 4.12(1) (p. 442)

The total first variation of the image of a Euclidean varifold by a
positive dilation equals the image of its total first variation
multiplied by the dilation to the power \(k-1\).
[AllardFirstVariationAffineAction.v](../theories/AllardFirstVariationAffineAction.v)
applies the image integral formula of 3.2 and the chain rule to a
pullback test field. The derivative of the dilation contributes one
factor and the bundle Jacobian contributes \(k\).
[AllardFirstVariationDilation.v](../theories/AllardFirstVariationDilation.v)
uses the reciprocal dilation for the inverse correspondence of test
fields and open supersets. The formal scaling factor is
\(r^k/r\), which also makes sense in dimension zero.

## 4.12(2) (p. 442)

[AllardFirstVariationBlowup.v](../theories/AllardFirstVariationBlowup.v)
uses the dilation formula and translation of unit test fields to
bound the variation of a blowup on an open ball. The upper density
hypothesis makes that bound tend to zero on every open ball. The
lower-semicontinuity inequality in 4.11 then gives zero variation
for every tangent varifold, using the weak-limit formulation of 3.4.

## Localisation of 4.2 (pp. 434–435)

[AllardFirstVariationLocality.v](../theories/AllardFirstVariationLocality.v)
proves that two varifolds with the same restriction to an open set have
the same first variation there. The differential of a test field
vanishes off its support, so the two defining integrals agree.
[AllardLocalVarifolds.v](../theories/AllardLocalVarifolds.v) takes compact
restrictions of a varifold on an open subset and pushes them forward to
the whole bundle. It preserves all masses and weighted masses on each
restricted set. [AllardLocalFirstVariation.v](../theories/AllardLocalFirstVariation.v)
takes the supremum of the restrictions of the resulting first-variation
measures to the interiors of the compact sets. On each such interior it
agrees with the variation of the particular compact restriction.

## Localisation of 4.3 (p. 435)

[AllardLocalFirstVariationRepresentation.v](../theories/AllardLocalFirstVariationRepresentation.v)
proves 4.3(2) for a varifold V in an open set W of R^n whose total first
variation is finite on the compact subsets of W. A field η represents δV
when |η| ≤ 1, its scalar components are ‖δV‖ measurable, and
δV(g) = ∫ g • η d‖δV‖ for every test field g with compact support in W
(`allard_local_polar_field`). Such a field exists, with |η| = 1 at ‖δV‖
almost all points (`allard_4_3_2_open`), and two such fields agree ‖δV‖
almost everywhere (`allard_4_3_2_open_unique`); `allard_local_eta` is a
chosen one. The proof exhausts W by compact sets and pieces η together from
the fields of the localised varifolds of 5.1(1). The pieces agree on
overlaps by a local form of the uniqueness in 4.3
(`allard_4_3_2_local_unique`): a field that represents δV only on the test
fields supported in an open set G agrees on G with the field on R^n,
because Lebesgue's bounded convergence theorem with cut-off functions shows
that the glued field represents δV on all test fields.
[AllardLocalRepresentationCorollaries.v](../theories/AllardLocalRepresentationCorollaries.v)
states 5.1(1) and 4.10(1) for varifolds in open sets with δV(κ(V, a, t))
and δV(χ g) computed from η(V; ·) (`allard_5_1_1_field`,
`allard_5_1_1_eta`, `allard_4_10_1_open_eta`).
