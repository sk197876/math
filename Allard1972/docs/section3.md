# Allard 3: Varifolds, items 3.1, 3.2, 3.3, 3.4 and 3.5, partial (printed pp. 429–432)

[README](../README.md) · [Divergences](divergences.md) · the assumptions audit

Source numbering and printed pages refer to W. K. Allard, “On the first
variation of a varifold”, *Ann. of Math. (2)* 95 (1972), 417–491
(bibliography key `Allard1972`); blueprint labels refer to
[blueprint/sections2to5.tex](../blueprint/sections2to5.tex). Allard works in
a smooth submanifold M of R^n; here M = U = R^n throughout, the case needed
for the anisotropic Michael–Simon inequality of DPGPR. G(n, k) is the space of
orthogonal projections of R^n of rank k (section 2, `projection_grassmann R n k`)
and G_k(R^n) = R^n × G(n, k) carries the maximum of the two distances
(`grassmann_bundle R n k`). Measures, Radon measures, Borel functions and
integrals are those of the Federer library (Federer 2.1.2, 2.2.5, 2.3.1,
2.4.2); an integral is a relation `is_measure_integral mu f a` between a
partial integrand and its value in the extended reals.

| File | Contents |
| --- | --- |
| [AllardVarifolds.v](../theories/AllardVarifolds.v) | 3.1: varifolds, the weight ‖V‖ and its integrals. |
| [AllardAmbientOpenRestriction.v](../theories/AllardAmbientOpenRestriction.v) | Supporting open restriction for 3.1 and 3.5. Identify the ambient varifold with its measure on the whole open space. Restriction then preserves integrality and weak convergence, and the total first variation agrees on the interior of each compact cut. The weak convergence proof applies 2.6(2)(c) to the images of open and compact sets under the inclusion. |
| [AllardImageVarifoldMaps.v](../theories/AllardImageVarifoldMaps.v) | 3.2: the maps F_♮(x, S) = (F(x), DF(x)(S)) and J(x, S) = ‖∧_k(DF(x) ∘ S)‖ of G_k(R^n); continuity and properness. |
| [AllardImageVarifoldUP.v](../theories/AllardImageVarifoldUP.v) | 3.2(1): the characteristic property of F_# V and its consequences. |
| [AllardImageVarifoldConstruction.v](../theories/AllardImageVarifoldConstruction.v) | Existence of F_# V as F_♮ # (V⌞J) (private). |
| [AllardImageVarifoldSealed.v](../theories/AllardImageVarifoldSealed.v) | Opaque choice of F_# V. |
| [AllardImageVarifold.v](../theories/AllardImageVarifold.v) | Public interface of F_# V; 3.2(1). |
| [AllardVarifoldScalings.v](../theories/AllardVarifoldScalings.v) | 3.2(2): homothety and translation of varifolds, their weights and integral formulas. |
| [AllardWeightDerivative.v](../theories/AllardWeightDerivative.v) | 3.3, proof: derivatives of measures ν ≤ ‖V‖ with respect to ‖V‖ along centred closed balls. |
| [AllardDisintegration.v](../theories/AllardDisintegration.v) | 3.3: V^{(x)}, its existence and measurability, and the integral formula. |
| [AllardVarifoldBlowup.v](../theories/AllardVarifoldBlowup.v) | 3.4: the blow-ups (μ_r ∘ τ_{-a})_# V, their integrals and weights, and the varifold tangents VarTan(V, a). |
| [AllardVarifoldTangents.v](../theories/AllardVarifoldTangents.v) | 3.4(1)–(3): VarTan(V, a) is compact and nonempty; the weight of a varifold tangent on balls and its relation to V^{(a)}. |
| [AllardRectifiableVarifolds.v](../theories/AllardRectifiableVarifolds.v) | 3.5: Tan^k(μ, x) as a member of G(n, k), the characteristic property of v(E), RV_k(R^n). |
| [AllardSimpleProjection.v](../theories/AllardSimpleProjection.v) | new:simple_to_projection: the orthogonal projection onto the subspace associated with a unit simple k vector, a continuous function of the k vector. |
| [AllardTangentMeasurability.v](../theories/AllardTangentMeasurability.v) | al:3.5:lem: H^k⌞E measurability of g_E, a Borel version of it, Borel regularity of H^k⌞E. |
| [AllardSetVarifold.v](../theories/AllardSetVarifold.v) | al:3.5:lem: v(E) ∈ V_k(R^n), ‖v(E)‖ = H^k⌞E and the integral formula. |
| [AllardRectifiableSum.v](../theories/AllardRectifiableSum.v) | 3.5: the weight Σ_i c_i H^k⌞E_i of a member of RV_k(R^n). |
| [AllardRectifiableIntegral.v](../theories/AllardRectifiableIntegral.v) | 3.5(1)(b): Σ_i c_i v(E_i) as an image of its weight and its integrals, under hypotheses on Tan^k of the weight. |
| [AllardRectifiableTangent.v](../theories/AllardRectifiableTangent.v) | 3.5(1)(b), new:density_tangent: Tan^k(Σ_i c_i H^k⌞E_i, ·) agrees with Tan^k(H^k⌞E_i, ·) almost everywhere on E_i, exists almost everywhere and is measurable. |
| [AllardRectifiableDensity.v](../theories/AllardRectifiableDensity.v) | 3.5(1), new:density_tangent: Θ^k(Σ_i c_i H^k⌞E_i, x) = Σ_i c_i 1_{E_i}(x) for H^k almost all x, and the density is positive and finite almost everywhere. |
| [AllardRectifiableStructure.v](../theories/AllardRectifiableStructure.v) | 3.5(1): the “only if” half of (a) and part (b) for V ∈ RV_k(R^n). |
| [AllardRectifiableDisintegration.v](../theories/AllardRectifiableDisintegration.v) | 3.5(1)(a): V^{(a)}(β) = β(Tan^k(‖V‖, a)) for V ∈ RV_k(R^n), the “if” half, and the equivalence. |
| [AllardIntegralDensity.v](../theories/AllardIntegralDensity.v) | 3.5(1)(c): V ∈ IV_k(R^n) if and only if V ∈ RV_k(R^n) and Θ^k(‖V‖, ·) is integer valued ‖V‖ almost everywhere. |
| [AllardIntegralCarrier.v](../theories/AllardIntegralCarrier.v) | Consequence of 3.5(1)(b)–(c): an integral varifold has a locally rectifiable carrier W and a measurable natural multiplicity, zero outside W and agreeing with its metric density H^k almost everywhere. Hausdorff measure restricted to W is bounded by the varifold weight. |
| [AllardIntegralCarrierTangent.v](../theories/AllardIntegralCarrierTangent.v) | Consequence of 3.5(1)(b): the approximate tangent of H^k restricted to a finite measurable portion of the carrier agrees with the tangent of the weight almost everywhere on that portion. |
| [AllardLocalIntegralCarrierTangent.v](../theories/AllardLocalIntegralCarrierTangent.v) | Local consequence of 3.5(1)(b), p. 432: on an H^k-measurable portion of the positive-upper-density set in an open domain, the tangent of H^k restricted to that portion agrees H^k almost everywhere with the tangent of the weight. Apply the integral carrier comparison on compact cuts and use locality. |
| [AllardRectifiableSeries.v](../theories/AllardRectifiableSeries.v) | 3.5 and 3.5(2): IV_k(R^n), and the sums Σ_l c_l V_l of rectifiable and of integral varifolds, with their densities and tangent planes. |
| [AllardFiniteIntegralSum.v](../theories/AllardFiniteIntegralSum.v) | The finite sum in 3.5(2) is Radon and integral. Its compact positive tests add over the summands. |
| [AllardLinearImageMass.v](../theories/AllardLinearImageMass.v) | 3.5(3), linear image mass for a series of finite rectifiable carriers. |

Later files import `AllardVarifolds` and `AllardImageVarifold` (which
re-exports `AllardGrassmann`, `AllardVarifolds`, `AllardImageVarifoldMaps` and
`AllardImageVarifoldUP`), never the construction.

## Item map

| Allard | Assertion | Rocq | Status |
| --- | --- | --- | --- |
| 3.1 | V ∈ V_k(R^n) if V is a Radon measure over G_k(R^n). | [`is_varifold`](../theories/AllardVarifolds.v#L48) | Formalised. |
| 3.1 | ‖V‖(A) = V(G_k(R^n) ∩ {(x, S) : x ∈ A}), that is ‖V‖ = π_# V with π(x, S) = x. | [`grassmann_bundle_point`](../theories/AllardVarifolds.v#L60), [`varifold_weight`](../theories/AllardVarifolds.v#L65), [`varifold_weightE`](../theories/AllardVarifolds.v#L70) | Formalised. |
| 3.1 | ‖V‖ is a Radon measure over R^n. | [`allard_3_1`](../theories/AllardVarifolds.v#L108) | Formalised. |
| 3.1 | ∫ f d‖V‖ = ∫ f(x) dV(x, S). | [`allard_3_1_weight_integral`](../theories/AllardVarifolds.v#L121), [`allard_3_1_weight_borel_integral`](../theories/AllardVarifolds.v#L151) | Formalised. |
| 3.1 | The weak topology on V_k(R^n). | — | Not formalised. |
| 3.2 | DF(x)(S): the orthogonal projection onto DF(x)[im S]. | [`projection_grassmann_image`](../theories/AllardImageVarifoldMaps.v#L249), [`projection_grassmann_imageE`](../theories/AllardImageVarifoldMaps.v#L268), [`image_bundle_map_plane`](../theories/AllardImageVarifold.v#L119) | Formalised. |
| 3.2 | F_♮(x, S) = (F(x), DF(x)(S)) and J(x, S) = ‖∧_k(DF(x) ∘ S)‖. | [`image_bundle_map`](../theories/AllardImageVarifoldMaps.v#L330), [`image_bundle_jacobian`](../theories/AllardImageVarifoldMaps.v#L336) | Formalised. |
| 3.2 | J is continuous; J > 0 and F_♮ is continuous if every DF(x) is injective; F_♮ is proper if moreover F is proper. | [`image_bundle_jacobian_continuous`](../theories/AllardImageVarifoldMaps.v#L348), [`image_bundle_jacobian_positive`](../theories/AllardImageVarifoldMaps.v#L365), [`image_bundle_map_continuous`](../theories/AllardImageVarifoldMaps.v#L375), [`image_bundle_map_proper`](../theories/AllardImageVarifoldMaps.v#L397) | Formalised. |
| 3.2 | Hypotheses on F. | [`is_proper_class_one_immersion`](../theories/AllardImageVarifoldUP.v#L51) | Formalised; see the divergences. |
| 3.2(1) | Characteristic property of F_# V. | [`is_image_varifold`](../theories/AllardImageVarifoldUP.v#L66), [`image_varifold_unique`](../theories/AllardImageVarifoldUP.v#L131) | Formalised. |
| 3.2(1) | F_# V. | [`image_varifold`](../theories/AllardImageVarifold.v#L48), [`image_varifoldP`](../theories/AllardImageVarifold.v#L54) | Formalised. |
| 3.2 | F_# V ∈ V_k(R^n). | [`allard_3_2_1_varifold`](../theories/AllardImageVarifold.v#L62) | Formalised. |
| 3.2(1) | F_# V(B) = ∫_{{(x, S) : (F(x), DF(x)(S)) ∈ B}} ‖∧_k(DF(x) ∘ S)‖ dV(x, S) for Borel B. | [`allard_3_2_1`](../theories/AllardImageVarifold.v#L70) | Formalised. |
| 3.2(1) | ∫ α dF_# V = ∫ α(F(x), DF(x)(S)) ‖∧_k(DF(x) ∘ S)‖ dV(x, S). | [`allard_3_2_1_integral`](../theories/AllardImageVarifold.v#L84), [`allard_3_2_1_continuous_integral`](../theories/AllardImageVarifold.v#L96) | Formalised for real valued Borel α. |
| 3.2(1) | F_# V is characterised by 3.2(1). | [`allard_3_2_1_unique`](../theories/AllardImageVarifold.v#L110) | Formalised. |
| 3.2(2) | ‖μ_r # V‖ = r^k μ_r # ‖V‖ and the translation identity. | [`allard_3_2_2`](../theories/AllardVarifoldScalings.v#L459), [`allard_3_2_2_translation`](../theories/AllardVarifoldScalings.v#L504) | Formalised, including continuous integral formulas. |
| 3.3 | V^{(x)}(β) = lim_{r → 0+} ∫_{B(x, r) × G(n, k)} β(S) dV(y, S) / ‖V‖ B(x, r) for β ∈ K(G(n, k)). | [`varifold_ball_integral`](../theories/AllardDisintegration.v#L98), [`varifold_quotient`](../theories/AllardDisintegration.v#L104), [`varifold_disintegration`](../theories/AllardDisintegration.v#L112) | Formalised; the value is meaningful where the limit exists. |
| 3.3 | For ‖V‖ almost all x the limit exists for every β ∈ K(G(n, k)) and defines a Radon measure V^{(x)} on G(n, k) with V^{(x)}(G(n, k)) = 1. | [`allard_disintegration_cvg`](../theories/AllardDisintegration.v#L605), [`allard_disintegration_radon`](../theories/AllardDisintegration.v#L725), [`allard_3_3`](../theories/AllardDisintegration.v#L953) | Formalised. |
| 3.3 | V^{(x)}(G(n, k) ∖ {S : im S ⊆ Tan(M, x)}) = 0. | — | Void for M = R^n. |
| 3.3 | [x ↦ V^{(x)}(β)] is ‖V‖ measurable for β ∈ K(G(n, k)). | [`allard_quotient_limit`](../theories/AllardDisintegration.v#L500), [`allard_3_3`](../theories/AllardDisintegration.v#L953) | Formalised. |
| 3.3 | ∫ α dV = ∫ V^{(x)}(α_x) d‖V‖ x for α ∈ K(R^n × G(n, k)), with α_x(S) = α(x, S). | [`allard_disintegration_unit_integral`](../theories/AllardDisintegration.v#L767), [`allard_disintegration_integral`](../theories/AllardDisintegration.v#L860), [`allard_3_3`](../theories/AllardDisintegration.v#L953) | Formalised. |
| 3.3, proof | ν_β = π_#(V⌞β) for continuous β with values in [0, 1]: a Borel regular measure over R^n with ν_β ≤ ‖V‖ and ν_β(A) = ∫_{π^{-1}[A]} β dV for Borel A. | [`allard_weight_density_facts`](../theories/AllardDisintegration.v#L155), [`allard_weight_cut_integral`](../theories/AllardDisintegration.v#L193) | Formalised. |
| 3.3, proof | If ν ≤ ‖V‖ is Borel regular and vanishes outside B(0, j), then ν B(x, r) / ‖V‖ B(x, r) → g(x) as r → 0+ for ‖V‖ almost all x, with ∫ g d‖V‖ = ν(R^n); without the support condition the limit exists ‖V‖ almost everywhere and is ‖V‖ measurable. Moreover ‖V‖ B(x, r) > 0 for r > 0 and ‖V‖ almost all x. | [`allard_weight_derivative`](../theories/AllardWeightDerivative.v#L163), [`allard_weight_derivative_limit`](../theories/AllardWeightDerivative.v#L329), [`allard_weight_positive_balls`](../theories/AllardWeightDerivative.v#L131) | Formalised. |
| 3.4 | VarTan(V, a) is the set of those C ∈ V_k(R^n) for which there are positive numbers r_1, r_2, … with lim_i r_i = ∞ and C(α) = lim_i r_i^k ∫ α(r_i(x − a), S) dV(x, S) for α ∈ K(G_k(R^n)). | [`varifold_tangents`](../theories/AllardVarifoldBlowup.v#L264) | Formalised for M = U = R^n, where Tan(M, a) = R^n and j is the identity. |
| 3.4, al:3.4 | The blow-ups (μ_r ∘ τ_{-a})_# V: ((μ_r ∘ τ_{-a})_# V)(α) = r^k ∫ α(r(x − a), S) dV(x, S), and C ∈ VarTan(V, a) if and only if C is the weak limit of blow-ups with r_i → ∞. | [`varifold_blowup`](../theories/AllardVarifoldBlowup.v#L46), [`varifold_blowup_integral`](../theories/AllardVarifoldBlowup.v#L106), [`varifold_blowup_radon_value`](../theories/AllardVarifoldBlowup.v#L149), [`varifold_tangents_blowup`](../theories/AllardVarifoldBlowup.v#L276) | Formalised. |
| 3.4, al:3.4(1), proof | ‖(μ_r ∘ τ_{-a})_# V‖ B(0, s) = r^k ‖V‖ B(a, s / r); these numbers are bounded for r ≥ 1 if Θ^{*k}(‖V‖, a) < ∞ and converge to θ α(k) s^k along r_i → ∞ if Θ^k(‖V‖, a) = θ ∈ R; weak convergence of varifolds implies that of their weights. | [`varifold_blowup_weight`](../theories/AllardVarifoldBlowup.v#L171), [`varifold_blowup_ball_weight`](../theories/AllardVarifoldBlowup.v#L201), [`varifold_blowup_ball_bound`](../theories/AllardVarifoldBlowup.v#L326), [`varifold_blowup_density_cvg`](../theories/AllardVarifoldBlowup.v#L383), [`varifold_weight_weak_cvg`](../theories/AllardVarifoldBlowup.v#L243) | Formalised. |
| 3.4(1) | If Θ^{*k}(‖V‖, a) < ∞, then VarTan(V, a) is compact and nonempty. | [`tangent_bounded`](../theories/AllardVarifoldTangents.v#L253), [`allard_3_4_1`](../theories/AllardVarifoldTangents.v#L279) | Formalised. |
| 3.4(2) | If Θ^k(‖V‖, a) ∈ R and C ∈ VarTan(V, a), then ‖C‖ B(0, r) = Θ^k(‖V‖, a) α(k) r^k for 0 < r < ∞. | [`allard_3_4_2`](../theories/AllardVarifoldTangents.v#L381) | Formalised. |
| 3.4(3) | Θ^k(‖V‖, a) α(k) V^{(a)}(β) = ∫_{B(0, 1) × G(n, k)} β(S) dC(x, S) for β ∈ K(G(n, k)), whenever V^{(a)} is a Radon measure on G(n, k). | [`tangent_ball_cutoff_bound`](../theories/AllardVarifoldTangents.v#L476), [`varifold_blowup_ball_integral`](../theories/AllardVarifoldTangents.v#L557), [`allard_3_4_3_limit`](../theories/AllardVarifoldTangents.v#L603), [`allard_3_4_3`](../theories/AllardVarifoldTangents.v#L752) | Formalised; the hypothesis is the existence of V^{(a)}(γ) for γ ∈ K(G(n, k)). |
| 3.5 | Tan^k(μ, x) ∈ G(n, k) where the approximate tangent cone is a k dimensional subspace. | [`approximate_tangent_plane`](../theories/AllardRectifiableVarifolds.v#L77), [`approximate_tangent_plane_exists`](../theories/AllardRectifiableVarifolds.v#L94) | Formalised. |
| 3.5 | E is H^k measurable and E ∩ K is (H^k, k) rectifiable for compact K. | [`is_locally_rectifiable_set`](../theories/AllardRectifiableVarifolds.v#L161) | Formalised. |
| 3.5, al:3.5:lem | g_E is defined at H^k almost all points of E. | [`set_approximate_tangent_plane_ae`](../theories/AllardRectifiableVarifolds.v#L170), [`approximate_tangent_cone_closed_ball_local`](../theories/AllardRectifiableVarifolds.v#L145) | Formalised. |
| 3.5 | v(E)(B) = H^k(g_E^{-1}[B]) for Borel B; v(E) is determined by these values. | [`set_varifold_preimage`](../theories/AllardRectifiableVarifolds.v#L204), [`is_set_varifold`](../theories/AllardRectifiableVarifolds.v#L211), [`set_varifold_unique`](../theories/AllardRectifiableVarifolds.v#L223) | Formalised as a characteristic property. |
| al:3.5:lem | ‖v(E)‖(B) = H^k(E ∩ B) for Borel B. | [`set_varifold_weight_borel`](../theories/AllardRectifiableVarifolds.v#L240) | Formalised. |
| new:simple_to_projection | For a unit simple k vector ξ, the orthogonal projection onto the subspace associated with ξ; it depends continuously on ξ. | [`simple_projection_hom`](../theories/AllardSimpleProjection.v#L108), [`simple_projection_hom_continuous`](../theories/AllardSimpleProjection.v#L226), [`simple_projection_hom_projector`](../theories/AllardSimpleProjection.v#L360), [`simple_projection_hom_image`](../theories/AllardSimpleProjection.v#L374) | Formalised. |
| al:3.5:lem | g_E is H^k⌞E measurable; it agrees H^k⌞E almost everywhere with a Borel function. | [`set_tangent_plane_measurable`](../theories/AllardTangentMeasurability.v#L165), [`set_tangent_borel_version`](../theories/AllardTangentMeasurability.v#L335) | Formalised. |
| 3.5, al:3.5:lem | v(E)(A) = H^k(g_E^{-1}[A]) for A ⊆ G_k(R^n); v(E) ∈ V_k(R^n). | [`set_varifold`](../theories/AllardSetVarifold.v#L59), [`set_varifold_is_varifold`](../theories/AllardSetVarifold.v#L211), [`set_varifold_set_varifold`](../theories/AllardSetVarifold.v#L239) | Formalised. |
| al:3.5:lem | ‖v(E)‖ = H^k⌞E. | [`set_varifold_weight`](../theories/AllardSetVarifold.v#L245) | Formalised. |
| al:3.5:lem | ∫ α dv(E) = ∫_E α(x, Tan^k(H^k⌞E, x)) dH^k x. | [`set_tangent_integrand`](../theories/AllardSetVarifold.v#L291), [`set_varifold_integral`](../theories/AllardSetVarifold.v#L301) | Formalised for real valued Borel α and k ≤ n. |
| 3.5 | RV_k(R^n): V = Σ_i c_i v(E_i) with c_i > 0. | [`is_rectifiable_varifold`](../theories/AllardRectifiableVarifolds.v#L270) | Formalised. |
| 3.5 | IV_k(R^n): V = Σ_i c_i v(E_i) with positive integers c_i; IV_k(R^n) ⊆ RV_k(R^n). | [`is_integral_varifold`](../theories/AllardRectifiableSeries.v#L474), [`integral_varifold_rectifiable`](../theories/AllardRectifiableSeries.v#L483) | Formalised. |
| 3.5 | ‖V‖ = Σ_i c_i H^k⌞E_i for V = Σ_i c_i v(E_i). | [`rectifiable_sum_measure`](../theories/AllardRectifiableSum.v#L30), [`rectifiable_varifold_weight`](../theories/AllardRectifiableSum.v#L52), [`rectifiable_varifold_representation`](../theories/AllardRectifiableSum.v#L69) | Formalised. |
| 3.5 | Σ_i c_i v(E_i) = [x ↦ (x, t(x))]_# μ, μ = Σ_i c_i H^k⌞E_i, whenever t(x) = Tan^k(H^k⌞E_i, x) for H^k almost all x ∈ E_i and every i. | [`rectifiable_varifold_pushforward`](../theories/AllardRectifiableIntegral.v#L129) | Formalised. |
| 3.5(1)(b) | If Tan^k(μ, ·) is μ measurable and agrees with Tan^k(H^k⌞E_i, ·) at H^k almost all points of E_i for every i, then Σ_i c_i v(E_i)(α) = ∫ α(x, Tan^k(μ, x)) dμ x. | [`measure_tangent_integrand`](../theories/AllardRectifiableIntegral.v#L157), [`rectifiable_varifold_integral`](../theories/AllardRectifiableIntegral.v#L168) | Formalised for real valued Borel α and k ≤ n. |
| new:density_tangent | For μ = Σ_i c_i H^k⌞E_i a Radon measure and every i: Tan^k(μ, x) = Tan^k(H^k⌞E_i, x) for H^k almost all x ∈ E_i; Tan^k(μ, x) ∈ G(n, k) for μ almost all x; [x ↦ Tan^k(μ, x)] is μ measurable. | [`rectifiable_sum_tangent_equal`](../theories/AllardRectifiableTangent.v#L232), [`rectifiable_sum_tangent_agree`](../theories/AllardRectifiableTangent.v#L331), [`rectifiable_sum_tangent_plane_ae`](../theories/AllardRectifiableTangent.v#L353), [`rectifiable_sum_tangent_measurable`](../theories/AllardRectifiableTangent.v#L397) | Formalised. |
| new:density_tangent | For μ = Σ_i c_i H^k⌞E_i finite on compact sets: Θ^k(μ, x) = Σ_i c_i 1_{E_i}(x) for H^k almost all x; 0 < Θ^k(μ, x) < ∞ for μ almost all x. | [`locally_rectifiable_density_ae`](../theories/AllardRectifiableDensity.v#L282), [`rectifiable_sum_density_ae`](../theories/AllardRectifiableDensity.v#L612), [`rectifiable_sum_density_positive_finite`](../theories/AllardRectifiableDensity.v#L656) | Formalised. |
| 3.5(1)(b) | μ = H^k⌞θ with θ = Σ_i c_i 1_{E_i}, and μ = H^k⌞Θ^k(μ, ·), for μ = Σ_i c_i H^k⌞E_i a Radon measure. | [`rectifiable_sum_measure_with_density`](../theories/AllardRectifiableStructure.v#L199), [`rectifiable_sum_measure_metric_density`](../theories/AllardRectifiableStructure.v#L227) | Formalised. |
| 3.5(1)(a), “only if” | For V ∈ RV_k(R^n) and ‖V‖ almost all a: 0 < Θ^k(‖V‖, a) < ∞ and Tan^k(‖V‖, a) ∈ G(n, k). | [`allard_3_5_1_a_only_if`](../theories/AllardRectifiableStructure.v#L347), [`allard_3_5_1_b_tangent_ae`](../theories/AllardRectifiableStructure.v#L276) | Formalised. |
| 3.5(1)(a), “only if” | For V ∈ RV_k(R^n) and ‖V‖ almost all a: V^{(a)}(β) exists in the sense of 3.3 and equals β(Tan^k(‖V‖, a)) for every β ∈ K(G(n, k)). | [`allard_ball_mean_limit`](../theories/AllardRectifiableDisintegration.v#L70), [`allard_quotient_graph_mean`](../theories/AllardRectifiableDisintegration.v#L309), [`allard_3_5_1_a_disintegration`](../theories/AllardRectifiableDisintegration.v#L344) | Formalised for k ≤ n. |
| 3.5(1)(a), “if” | If, for ‖V‖ almost all a, 0 < Θ^k(‖V‖, a) < ∞, Tan^k(‖V‖, a) ∈ G(n, k) and V^{(a)}(β) = β(Tan^k(‖V‖, a)) for β ∈ K(G(n, k)), then V ∈ RV_k(R^n). | [`allard_graph_pushforward_varifold`](../theories/AllardRectifiableDisintegration.v#L176), [`allard_disintegration_pushforward`](../theories/AllardRectifiableDisintegration.v#L247), [`allard_rectifiable_sum_weight`](../theories/AllardRectifiableDisintegration.v#L424), [`allard_3_5_1_a_if`](../theories/AllardRectifiableDisintegration.v#L483) | Formalised for k ≤ n. |
| 3.5(1)(a) | V ∈ RV_k(R^n) if and only if the three conditions hold for ‖V‖ almost all a. | [`allard_3_5_1_a`](../theories/AllardRectifiableDisintegration.v#L658) | Formalised for k ≤ n. |
| 3.5(1)(c), “only if” | If V ∈ IV_k(R^n), then Θ^k(‖V‖, a) is a nonnegative integer for ‖V‖ almost all a. | [`allard_natural_sum`](../theories/AllardIntegralDensity.v#L45), [`allard_3_5_1_c_only_if`](../theories/AllardIntegralDensity.v#L112) | Formalised. |
| 3.5(1)(c), “if” | If V ∈ RV_k(R^n) and Θ^k(‖V‖, a) is a nonnegative integer for ‖V‖ almost all a, then V ∈ IV_k(R^n). | [`allard_natural_prefix_sum`](../theories/AllardIntegralDensity.v#L76), [`allard_density_cell_bound`](../theories/AllardIntegralDensity.v#L157), [`allard_density_sum_varifold`](../theories/AllardIntegralDensity.v#L194), [`allard_3_5_1_c_if`](../theories/AllardIntegralDensity.v#L247) | Formalised for k ≤ n. |
| 3.5(1)(c) | V ∈ IV_k(R^n) if and only if V ∈ RV_k(R^n) and Θ^k(‖V‖, a) is a nonnegative integer for ‖V‖ almost all a. | [`allard_3_5_1_c`](../theories/AllardIntegralDensity.v#L398) | Formalised for k ≤ n. |
| 3.5(1)(b)–(c), consequence | Let W be the union of the rectifiable pieces of an integral V. Then H^k⌞W ≤ ‖V‖, and ‖V‖ has a measurable natural-valued density with respect to H^k. That density vanishes outside W and agrees with Θ^k(‖V‖, ·) H^k almost everywhere. | [`allard_integral_carrier_data`](../theories/AllardIntegralCarrier.v#L31) | The union is locally rectifiable. This form is used to prepare the coarea argument of Menne (2012), 5.7(7). |
| 3.5(1)(b), consequence | If A is H^k measurable with H^k(A) finite and H^k⌞A ≤ ‖V‖ for integral V, then Tan^k(H^k⌞A, ·) = Tan^k(‖V‖, ·) at H^k almost all points of A. | [`allard_integral_carrier_tangent`](../theories/AllardIntegralCarrierTangent.v) | Apply the finite measurable restriction theorem of Federer 3.2.32 on each overlap with a bounded portion of a rectifiable piece of V. |
| 3.5(1), parenthetical assertion | VarTan(V, a) = {Θ^k(‖V‖, a) v(Tan^k(‖V‖, a))} for ‖V‖ almost all a when V ∈ RV_k(R^n). | — | Not formalised; outside the dependency closure of the regularity theorem. |
| 3.5(1)(b) | ‖V‖ = H^k⌞Θ^k(‖V‖, ·); [x ↦ Tan^k(‖V‖, x)] is ‖V‖ measurable; V(α) = ∫ α(x, Tan^k(‖V‖, x)) d‖V‖ x; V is the image of ‖V‖ under [x ↦ (x, t(x))] for a Borel t with t = Tan^k(‖V‖, ·) ‖V‖ almost everywhere. | [`allard_3_5_1_b_weight`](../theories/AllardRectifiableStructure.v#L337), [`allard_3_5_1_b_measurable`](../theories/AllardRectifiableStructure.v#L288), [`allard_3_5_1_b_integral`](../theories/AllardRectifiableStructure.v#L322), [`allard_3_5_1_b_pushforward`](../theories/AllardRectifiableStructure.v#L301), [`allard_3_5_1_b`](../theories/AllardRectifiableStructure.v#L364) | Formalised for real valued Borel α and k ≤ n; the integral is stated with respect to ‖V‖. |
| 3.5(2) | If c_l > 0, V_l ∈ RV_k(R^n) and V = Σ_l c_l V_l ∈ V_k(R^n), then V ∈ RV_k(R^n); Θ^k(‖V‖, x) = Σ_l c_l Θ^k(‖V_l‖, x) for H^k almost all x; for each l, Tan^k(‖V‖, x) = Tan^k(‖V_l‖, x) for ‖V_l‖ almost all x. | [`allard_3_5_2`](../theories/AllardRectifiableSeries.v#L300) | Formalised. |
| 3.5(2) | If, moreover, the c_l are integers and V_l ∈ IV_k(R^n) for each l, then V ∈ IV_k(R^n). | [`allard_3_5_2_integral`](../theories/AllardRectifiableSeries.v#L497) | Formalised. |
| 3.5(2), finite family | A finite sum of integral varifolds is integral. The proof extends the finite family by the empty set varifold and uses the integral series statement. | [`allard_finite_integral_varifold_sum`](../theories/AllardFiniteIntegralSum.v), [`allard_finite_varifold_sum_positive_test`](../theories/AllardFiniteIntegralSum.v) | Formalised. Used for the translated components in Menne (2010), 3.6. |
| al:3.5(2) | Σ_l c_l Σ_i c_(l,i) v(E_(l,i)) is a single series over the canonical coding of ℕ × ℕ, and so is the corresponding multiplicity Σ_l c_l θ_l. | [`rectifiable_indexed_sum_iterated`](../theories/AllardRectifiableSeries.v#L62), [`rectifiable_series_coefficient`](../theories/AllardRectifiableSeries.v#L156), [`rectifiable_series_set`](../theories/AllardRectifiableSeries.v#L162), [`rectifiable_series_varifold_expansion`](../theories/AllardRectifiableSeries.v#L221), [`rectifiable_series_density_expansion`](../theories/AllardRectifiableSeries.v#L251) | Formalised. |
| 3.5(3) | For a linear image, the total Jacobian-weighted mass equals the integral of the sum of the series multiplicities on each actual fibre. | [`allard_3_5_3_linear_image_mass`](../theories/AllardLinearImageMass.v) | Linear mass case with finite rectifiable summands, as used in 6.3. |

## Statements

With `GB := grassmann_bundle R n k`, `RnM := inner_metric_space (@euclidean_inner_productP R n)`
and `Rn := R_n R n`:

```coq
Record is_varifold (V : set GB -> \bar R) : Prop := {
  varifold_measure : is_measure V;
  varifold_radon : is_radon_measure V }.

Definition varifold_weight (V : set GB -> \bar R) : set RnM -> \bar R :=
  measure_pushforward grassmann_bundle_point V.

Theorem allard_3_1 (V : set GB -> \bar R) :
  is_varifold V -> is_measure (varifold_weight V) /\ is_radon_measure (varifold_weight V).

Theorem allard_3_1_weight_borel_integral (V : set GB -> \bar R) (f : RnM -> R) :
  is_varifold V -> is_borel_function (f : RnM -> real_line_metric R) ->
  forall a, is_measure_integral (varifold_weight V) (real_total_integrand f) a <->
    is_measure_integral V (real_total_integrand (fun z : GB => f z.1)) a.

Record is_proper_class_one_immersion (F : Rn -> Rn) (DF : Rn -> Hom Rn Rn) : Prop := {
  immersion_class_one : is_norm_class_one_field (inner_norm hBn) (inner_norm hBn) setT F DF;
  immersion_injective : forall x, injective (DF x);
  immersion_proper : is_proper_map (fun x : RnM => (F x : RnM)) }.

Definition image_bundle_map (F : Rn -> Rn) (DF : Rn -> Hom Rn Rn) (z : GB) : GB :=
  ((F z.1 : RnM), projection_grassmann_image (DF z.1) z.2).
Definition image_bundle_jacobian (DF : Rn -> Hom Rn Rn) (z : GB) : R :=
  euclidean_linear_jacobian k (hom_comp (DF z.1) (set_val z.2 : Hom Rn Rn)).

Record is_image_varifold (F : Rn -> Rn) (DF : Rn -> Hom Rn Rn) (V W : set GB -> \bar R) : Prop := {
  image_varifold_measure : is_measure W;
  image_varifold_radon : is_radon_measure W;
  image_varifold_integral : forall alpha : GB -> R,
    is_borel_function (alpha : GB -> real_line_metric R) ->
    forall a, is_measure_integral W (real_total_integrand alpha) a <->
      is_measure_integral V (real_total_integrand
        (fun z : GB => alpha (image_bundle_map F DF z) * image_bundle_jacobian DF z)) a }.

Theorem allard_3_2_1_varifold F DF V :
  is_varifold V -> is_proper_class_one_immersion F DF -> is_varifold (image_varifold F DF V).

Theorem allard_3_2_1 F DF V (B : set GB) (s : GB -> R) :
  is_varifold V -> is_proper_class_one_immersion F DF ->
  borel_set B -> is_characteristic_function B s ->
  is_measure_integral V (real_total_integrand
    (fun z : GB => s (image_bundle_map F DF z) * image_bundle_jacobian DF z))
    (image_varifold F DF V B).

Theorem allard_3_2_1_integral F DF V (alpha : GB -> R) :
  is_varifold V -> is_proper_class_one_immersion F DF ->
  is_borel_function (alpha : GB -> real_line_metric R) ->
  forall a, is_measure_integral (image_varifold F DF V) (real_total_integrand alpha) a <->
    is_measure_integral V (real_total_integrand
      (fun z : GB => alpha (image_bundle_map F DF z) * image_bundle_jacobian DF z)) a.

Theorem allard_3_2_1_unique F DF V W :
  is_varifold V -> is_proper_class_one_immersion F DF ->
  is_image_varifold F DF V W -> W = image_varifold F DF V.

Definition varifold_ball_integral (V : set GB -> \bar R) (x : RnM) (r : R)
    (w : GB -> R) : R :=
  radon_value V (fun z : GB => if `[< cb x r z.1 >] then w z else 0).
Definition varifold_quotient (V : set GB -> \bar R) (x : RnM) (beta : GA -> R)
    (r : R) : R :=
  varifold_ball_integral V x r (fun z : GB => beta z.2) /
    fine (varifold_weight V (cb x r)).
Definition varifold_disintegration (V : set GB -> \bar R) (x : RnM)
    (beta : GA -> R) : R :=
  lim (varifold_quotient V x beta r @[r --> 0^'+]).

Theorem allard_3_3 (V : set GB -> \bar R) : is_varifold V ->
  [/\ measure_almost_everywhere (varifold_weight V) [set x |
      (forall beta, KA beta ->
        cvg (varifold_quotient V x beta r @[r --> 0^'+])) /\
      exists nu : set GA -> \bar R, [/\ is_measure nu, is_radon_measure nu,
        nu setT = 1%E &
        forall beta, KA beta ->
          radon_value nu beta = varifold_disintegration V x beta]],
    forall beta, KA beta -> is_measure_measurable_function (varifold_weight V)
      (real_total_integrand (fun x => varifold_disintegration V x beta)) &
    forall alpha, KB alpha -> is_measure_integral (varifold_weight V)
      (real_total_integrand
        (fun x => varifold_disintegration V x (fun S => alpha ((x, S) : GB))))
      (radon_value V alpha)%:E].

Definition varifold_blowup (V : set GB -> \bar R) (a : Rn) (r : R) :
    set GB -> \bar R :=
  image_varifold (varifold_homothety r) (varifold_homothety_differential r)
    (image_varifold (fun x => varifold_translation (- a) x)
      (varifold_translation_differential (- a)) V).

Definition varifold_tangents (V : set GB -> \bar R) (a : Rn) :
    set (set GB -> \bar R) :=
  [set C | is_varifold C /\ exists r : nat -> R,
    [/\ forall i, 0 < r i, r i @[i --> \oo] --> +oo &
      forall alpha, KB alpha ->
        r i ^+ k * radon_value V (fun z : GB => alpha (r i *: (z.1 - a), z.2))
          @[i --> \oo] --> radon_value C alpha]].

Theorem allard_3_4_1 (V : set GB -> \bar R) (a : Rn) : is_varifold V ->
  (upper_metric_density k (varifold_weight V) (a : RnM) < +oo)%E ->
  compact (varifold_tangents V a : set (allard_weak_space R GB)) /\
  varifold_tangents V a !=set0.

Theorem allard_3_4_2 (V C : set GB -> \bar R) (a : Rn) (th r : R) :
  is_varifold V ->
  partial_function_graph (@metric_density R RNM k (varifold_weight V)) a th%:E ->
  varifold_tangents V a C -> 0 < r ->
  varifold_weight C (cb 0 r) = (th * (alphak * r ^+ k))%:E.

Theorem allard_3_4_3 (V C : set GB -> \bar R) (a : Rn) (th : R) :
  is_varifold V ->
  partial_function_graph (@metric_density R RNM k (varifold_weight V)) a th%:E ->
  varifold_tangents V a C ->
  (forall gamma, KA gamma ->
    cvg (varifold_quotient V a gamma r @[r --> 0^'+])) ->
  forall beta, KA beta ->
    th * alphak * varifold_disintegration V a beta =
      varifold_ball_integral C 0 1 (fun z : GB => beta z.2).

Record is_set_varifold (E : set RnM) (W : set GB -> \bar R) : Prop := {
  set_varifold_varifold : is_varifold W;
  set_varifold_borel : forall B : set GB, borel_set B -> W B = HK (set_varifold_preimage E B) }.

Theorem set_approximate_tangent_plane_ae (E : set RnM) :
  is_locally_rectifiable_set E ->
  measure_almost_everywhere_on HK E
    [set x | exists S, partial_function_graph (approximate_tangent_plane (measure_restrict HK E)) x S].

Theorem set_varifold_weight_borel (E : set RnM) (W : set GB -> \bar R) (B : set RnM) :
  is_locally_rectifiable_set E -> is_set_varifold E W -> borel_set B ->
  varifold_weight W B = HK (E `&` B).

Definition is_rectifiable_varifold (V : set GB -> \bar R) : Prop :=
  is_varifold V /\
  exists (c : nat -> R) (E : nat -> set RnM) (W : nat -> set GB -> \bar R),
    [/\ forall i, 0 < c i, forall i, is_locally_rectifiable_set (E i),
      forall i, is_set_varifold (E i) (W i) &
      forall A, V A = nonnegative_sum [set: nat] (fun i => ((c i)%:E * W i A)%E)].

Lemma set_tangent_plane_measurable (E : set RnM) :
  is_locally_rectifiable_set E ->
  is_measure_measurable_function (measure_restrict HK E)
    (approximate_tangent_plane (measure_restrict HK E)).

Definition set_varifold (E : set RnM) : set GB -> \bar R :=
  fun A => HK (set_varifold_preimage E A).

Theorem set_varifold_is_varifold E : is_locally_rectifiable_set E -> is_varifold (set_varifold E).
Theorem set_varifold_set_varifold E :
  is_locally_rectifiable_set E -> is_set_varifold E (set_varifold E).
Theorem set_varifold_weight E :
  is_locally_rectifiable_set E -> varifold_weight (set_varifold E) = measure_restrict HK E.

Theorem set_varifold_integral E (f : GB -> R) : (k <= n)%N -> is_locally_rectifiable_set E ->
  is_borel_function (f : GB -> real_line_metric R) -> forall a,
  is_measure_integral (set_varifold E) (real_total_integrand f) a <->
  is_measure_integral (measure_restrict HK E) (set_tangent_integrand E f) a.

Definition rectifiable_sum_measure (c : nat -> R) (E : nat -> set RnM) : set RnM -> \bar R :=
  fun A => nonnegative_sum [set: nat] (fun i => ((c i)%:E * HK (E i `&` A))%E).

Lemma rectifiable_varifold_representation (V : set GB -> \bar R) :
  is_rectifiable_varifold V ->
  exists (c : nat -> R) (E : nat -> set RnM), [/\ forall i, 0 < c i,
    forall i, is_locally_rectifiable_set (E i),
    forall A, V A = nonnegative_sum [set: nat] (fun i => ((c i)%:E * set_varifold (E i) A)%E) &
    varifold_weight V = rectifiable_sum_measure c E].

Theorem allard_3_5_1_a_only_if (V : set GB -> \bar R) : is_rectifiable_varifold V ->
  measure_almost_everywhere (varifold_weight V)
    [set x | (exists t : R, 0 < t /\
        partial_function_graph (@metric_density R RNM k (varifold_weight V)) x t%:E) /\
      exists S, partial_function_graph (approximate_tangent_plane (varifold_weight V)) x S].

Theorem allard_3_5_1_a (V : set GB -> \bar R) : (k <= n)%N -> is_varifold V ->
  is_rectifiable_varifold V <->
  measure_almost_everywhere (varifold_weight V) [set a |
    (exists t : R, 0 < t /\ partial_function_graph
      (@metric_density R RNM k (varifold_weight V)) a t%:E) /\
    exists S : GA, partial_function_graph (tau (varifold_weight V)) a S /\
      forall beta, KA beta ->
        varifold_quotient V a beta r @[r --> 0^'+] --> beta S].

Theorem allard_3_5_1_a_disintegration :  (* for V with k <= n and V ∈ RV_k(R^n) *)
  measure_almost_everywhere W [set a | exists S : GA,
    partial_function_graph (tau W) a S /\
    forall beta, KA beta ->
      varifold_quotient V a beta r @[r --> 0^'+] --> beta S /\
      varifold_disintegration V a beta = beta S].

Theorem allard_3_5_1_c (V : set GB -> \bar R) : (k <= n)%N ->
  is_integral_varifold V <->
  is_rectifiable_varifold V /\
  measure_almost_everywhere (varifold_weight V) [set a | exists m : nat,
    partial_function_graph (@metric_density R RNM k (varifold_weight V)) a
      ((m%:R : R)%:E)].

Theorem allard_3_5_1_b (V : set GB -> \bar R) : (k <= n)%N -> is_rectifiable_varifold V ->
  [/\ varifold_weight V = measure_with_density HK (@metric_density R RNM k (varifold_weight V)),
    is_measure_measurable_function (varifold_weight V)
      (approximate_tangent_plane (varifold_weight V)) &
    forall f : GB -> R, is_borel_function (f : GB -> real_line_metric R) -> forall a,
      is_measure_integral V (real_total_integrand f) a <->
      is_measure_integral (varifold_weight V) (measure_tangent_integrand (varifold_weight V) f) a].

Theorem allard_3_5_1_b_pushforward (V : set GB -> \bar R) : (k <= n)%N ->
  is_rectifiable_varifold V ->
  exists t : RnM -> projection_grassmann R n k, [/\ is_borel_function t,
    measure_almost_equal (varifold_weight V) (approximate_tangent_plane (varifold_weight V))
      (partial_function_total t) &
    V = measure_pushforward (fun x : RnM => ((x, t x) : GB)) (varifold_weight V)].

Theorem allard_3_5_2 (c : nat -> R) (Vs : nat -> set GB -> \bar R) (V : set GB -> \bar R) :
  (forall l, 0 < c l) -> (forall l, is_rectifiable_varifold (Vs l)) ->
  is_varifold V ->
  (forall A, V A = nonnegative_sum [set: nat] (fun l => (c l)%:E * Vs l A)%E) ->
  is_rectifiable_varifold V /\
  measure_almost_everywhere HK [set x | forall y,
    partial_function_graph (@metric_density R RNM k (varifold_weight V)) x y <->
    partial_function_graph (partial_function_numerical_sum [set: nat]
      (fun l => partial_extended_function_scale (c l)
        (@metric_density R RNM k (varifold_weight (Vs l))))) x y] /\
  forall l, measure_almost_everywhere (varifold_weight (Vs l))
    (partial_function_agreement (approximate_tangent_plane (varifold_weight V))
      (approximate_tangent_plane (varifold_weight (Vs l)))).

Theorem allard_3_5_2_integral (c : nat -> nat) (Vs : nat -> set GB -> \bar R)
    (V : set GB -> \bar R) :
  (forall l, (0 < c l)%N) -> (forall l, is_integral_varifold (Vs l)) -> is_varifold V ->
  (forall A, V A = nonnegative_sum [set: nat] (fun l => (((c l)%:R : R)%:E * Vs l A)%E)) ->
  is_integral_varifold V.
```

In 3.3, `GA := projection_grassmann R n k`, `cb x r` is the closed ball
B(x, r) of R^n, `KA` and `KB` are K(G(n, k)) and K(G_k(R^n)), the
continuous real functions with compact support, and `radon_value μ f` is
the integral μ(f) of 2.6(2), a real number for f ∈ K. `lim` is the limit
of mathcomp-analysis; [r --> 0^'+] is the filter of r → 0+. Here
`HK := @hausdorff_measure R RnM k`; `set_tangent_integrand E f` and
`measure_tangent_integrand μ f` are the partial integrands
[x ↦ f(x, Tan^k(H^k⌞E, x))] and [x ↦ f(x, Tan^k(μ, x))], defined where the
approximate tangent plane exists. `metric_density R RNM k μ` is the partial
function Θ^k(μ, ·) of Federer 2.10.19, defined where the upper and lower
densities agree, `RNM` being R^n with the metric of the Euclidean norm, and
`measure_with_density HK g` is the measure H^k⌞g of Federer 2.4.10,
A ↦ ∫^* g 1_A dH^k, defined on all subsets of R^n. In 3.5(2) the partial
function `partial_function_numerical_sum [set: nat] f` is Σ_l f_l(x),
defined where every f_l(x) is defined and the numerical sum of Federer
2.1.1 exists; `partial_extended_function_scale (c l) g` is [x ↦ c_l g(x)];
and `partial_function_agreement f g` is the set of points where f and g are
both defined and equal.

## Proofs

The weight is the image measure π_# V; it is a Radon measure by Federer
2.2.17, π being continuous and proper because G(n, k) is compact. Its
integrals are those of Federer 2.4.18.

For 3.2(1), J is continuous: near a point (L₀, S₀), with ξ the unit simple
k vector of im S₀, J(L, S) = |∧_k(L ∘ S) ξ| / |∧_k S ξ|
([`jacobian_exterior_factor`](../theories/AllardImageVarifoldMaps.v#L84)),
and numerator and denominator are continuous by Federer 2.7.16
([`jacobian_param_continuous`](../theories/AllardImageVarifoldMaps.v#L121)).
If every DF(x) is injective, then J > 0 and [(x, S) ↦ DF(x)(S)] is continuous
by the continuity of the projection formula (section 2). The measure V⌞J of
Federer 2.4.10 is a Radon measure since J is continuous and nonnegative
([`jacobian_density_radon`](../theories/AllardImageVarifoldConstruction.v#L90)),
and F_♮ # (V⌞J) is a Radon measure by Federer 2.2.17. Its integrals follow
from Federer 2.4.18 and 2.4.10
([`image_varifold_witness`](../theories/AllardImageVarifoldConstruction.v#L117)).
Uniqueness: two measures with the property agree on open sets by the
formula for characteristic functions, hence everywhere, both being Radon
measures (Federer 2.2.5).

For 3.3, let W = ‖V‖. For a continuous w on G_k(R^n) with values in
[0, 1], V⌞w is a Radon measure (Federer 2.4.10 with the compact sets
B(0, j) × G(n, k)), and ν_w = π_#(V⌞w) is a Radon measure by Federer
2.2.17, hence Borel regular, with ν_w ≤ W and
ν_w(A) = ∫_{π^{-1}[A]} w dV for Borel A. Every continuous bounded u is
2a w − a with w as above and a > 0, so the integrals of u over
B(x, r) × G(n, k) exist and are linear in u, and are bounded by
e W B(x, r) when |u| ≤ e on B(x, r) × G(n, k). For ν ≤ W Borel regular and
vanishing outside B(0, j), the Radon–Nikodym theorem of Federer 2.9.2 and
2.9.5–2.9.7 for the finite measure W⌞B(0, j + 2) and the centred closed
balls gives a derivative g with ∫ g dW = ν(R^n) and
ν B(x, r) / W B(x, r) → g(x) for W almost all x; the points with a null
centred ball form a null set (Federer 2.9.15 for W⌞B(0, j + 1)). Applied
to ν restricted to B(0, j + 1), for each j, this gives the convergence of
the quotients for continuous β ≥ 0 with β ≤ 1, and the W measurability of
the limit by Federer 2.3.2(6); general β ∈ K(G(n, k)) is 2a w − a with
w(y, S) = (β(S) + a) / (2a). Blueprint new:countable_dense gives a
countable set D ⊆ K(G(n, k)) such that every β is the uniform limit of
members of D. Let Z be the set of x with W B(x, r) > 0 for r > 0 at
which the limits exist for every member of D; then W(R^n ∖ Z) = 0. For
x ∈ Z, the quotients for β and γ differ by at most sup |β − γ|, so the
quotients for any β form a Cauchy family as r → 0+, and V^{(x)}(β) exists.
It is linear and nonnegative, and V^{(x)}(1) = 1; the representation
theorem of rem:2.6(2) gives the Radon measure. For the integral formula,
let α ∈ K(R^n × G(n, k)) vanish outside B(0, j) × G(n, k) and take values
in [0, 1], and let g be the derivative of ν_α. Then ∫ g dW = ν_α(R^n) = V(α).
For x ∈ Z at which ν_α B(x, r) / W B(x, r) → g(x), the uniform continuity
of α gives |α(y, S) − α(x, S)| < ε for |y − x| < δ; hence the quotients of
ν_α and of α_x differ by at most ε for r < δ, and g(x) = V^{(x)}(α_x). A
general α is a (w⁺ − w⁻) with w⁺ = a^{-1} sup {α, 0} and
w⁻ = a^{-1} sup {−α, 0}, and V^{(x)} is linear for x ∈ Z.

For 3.4, let W_r = (μ_r ∘ τ_{-a})_# V for r > 0, a varifold by 3.2. By
3.2(1), applied to the translation and to the homothety,
∫ α dW_r = r^k ∫ α(r(x − a), S) dV(x, S) for every real valued Borel function
α, and ‖W_r‖(A) = r^k ‖V‖{x : r(x − a) ∈ A}; in particular
‖W_r‖ B(0, s) = r^k ‖V‖ B(a, s / r). By 2.6(2)(b), C ∈ VarTan(V, a) if and
only if C ∈ V_k(R^n) is the weak limit of W_{r_i} for positive numbers r_i
with r_i → ∞. If the varifolds V_i converge weakly to V, then ‖V_i‖
converges weakly to ‖V‖, because f ∘ π ∈ K(G_k(R^n)) for f ∈ K(R^n).

For 3.4(1), suppose Θ^{*k}(‖V‖, a) < ∞. There are c < ∞ and δ > 0 with
‖V‖ B(a, ρ) ≤ c ρ^k for 0 < ρ < δ. For r ≥ 1 and 0 < s < ∞,
‖W_r‖ B(0, s) ≤ c s^k if s / r < δ, and
‖W_r‖ B(0, s) ≤ (s / δ)^k ‖V‖ B(a, s) otherwise. Let G consist of the open
sets U(0, j + 1) × G(n, k), j = 0, 1, …, and let B(U) bound W_r(U) for
r ≥ 1. The set M of the Radon measures ν with ν(U) ≤ B(U) for U ∈ G is
weakly compact by 2.6(2)(a), and new:weak_metric supplies a metric ρ on M
which induces the weak topology on M and for which every sequence in M has a
convergent subsequence. All W_r with r ≥ 1 belong to M, and so does every
member of VarTan(V, a), by 2.6(2)(c) for the open sets of G. A subsequence
of W_1, W_2, … converges to a member of M, which belongs to VarTan(V, a).
Let μ ∈ M be such that every weak neighbourhood of μ meets VarTan(V, a).
For each j there are C_j ∈ VarTan(V, a) with ρ(μ, C_j) < 1 / (j + 1) and,
since C_j is a limit of blow-ups, s_j ≥ sup{j, 1} with
ρ(C_j, W_{s_j}) < 1 / (j + 1). Then s_j → ∞ and W_{s_j} → μ, so that
μ ∈ VarTan(V, a). A filter on VarTan(V, a) clusters at some μ ∈ M, and such
μ has the property just considered; hence VarTan(V, a) is compact.

For 3.4(2), suppose Θ^k(‖V‖, a) = θ ∈ R and W_{r_i} → C with r_i → ∞. Then
‖W_{r_i}‖ → ‖C‖ weakly and
‖W_{r_i}‖ B(0, s) = r_i^k ‖V‖ B(a, s / r_i) → θ α(k) s^k for 0 < s < ∞. By
2.6(2)(c), θ α(k) r^k ≤ ‖C‖ B(0, r) ≤ ‖C‖ U(0, s) ≤ θ α(k) s^k for
0 < r < s, and s → r+ gives ‖C‖ B(0, r) = θ α(k) r^k.

For 3.4(3), let β ∈ K(G(n, k)), |β| ≤ c, and suppose the quotients of 3.3
for β converge to L as r → 0+. By 3.2(1),
∫_{B(0, 1) × G(n, k)} β(S) dW_{r_i}(x, S) =
r_i^k ∫_{B(a, 1 / r_i) × G(n, k)} β(S) dV(x, S), the product of the quotient
at 1 / r_i and ‖W_{r_i}‖ B(0, 1); hence these integrals converge to
θ α(k) L. For 0 < e < 1 let f be the continuous function on R^n with values
in [0, 1], equal to 1 on B(0, 1 − e) and to 0 off U(0, 1). For every
varifold W,
|∫_{B(0, 1) × G(n, k)} β(S) dW(x, S) − W(f(x) β(S))| ≤
c (‖W‖ B(0, 1) − W(f ∘ π)), since |(1 − f(x)) β(S)| ≤ c (1 − f(x)). Applied to
W_{r_i} and passed to the limit, and applied to C, this gives with 3.4(2)
and C(f ∘ π) ≥ ‖C‖ B(0, 1 − e) that both θ α(k) L and
∫_{B(0, 1) × G(n, k)} β(S) dC(x, S) differ from C(f(x) β(S)) by at most
c θ α(k) (1 − (1 − e)^k) ≤ c θ α(k) k e. Letting e → 0+ proves the formula.

For 3.5, Tan^k(H^k⌞E, x) is local: if |x| < j, then H^k⌞(E ∖ B(0, j)) has
density 0 at x, so that the approximate tangent cones of H^k⌞E and of
H^k⌞(E ∩ B(0, j)) at x coincide (Federer's `restricted_approximate_tangent_equal`).
Federer 3.2.19 applied to the rectifiable sets E ∩ B(0, j) shows that
Tan^k(H^k⌞E, x) is a k dimensional subspace for H^k almost all x ∈ E. Hence
‖v(E)‖(B) = v(E)(B × G(n, k)) = H^k(E ∩ B) for Borel B.

The H^k⌞E measurability of g_E (blueprint al:3.5:lem) is first proved for
an (H^k, k) rectifiable set W. Federer 3.2.25 supplies an H^k⌞W measurable
orientation, a map ξ into the unit simple k vectors with Tan^k(H^k⌞W, x)
the subspace associated with ξ(x) for H^k almost all x ∈ W. The map
[ξ ↦ the orthogonal projection onto the subspace of ξ] is continuous
(new:simple_to_projection, `simple_projection_hom_continuous`), hence
Tan^k(H^k⌞W, ·) is H^k⌞W measurable. For a locally rectifiable E, the
sets E ∩ B(0, j) are rectifiable, Tan^k(H^k⌞E, ·) agrees with
Tan^k(H^k⌞(E ∩ B(0, j)), ·) on the interior of B(0, j), and measurability
on a countable cover gives measurability on E. Lusin's theorem in the form
of Federer 2.3.6 then gives a Borel map t of R^n into G(n, k) with
t = g_E at H^k almost all points of E (`set_tangent_borel_version`).

With t, v(E) is the image measure of H^k⌞E under [x ↦ (x, t(x))]
(`set_varifold_pushforward`). The graph of t is a Borel set, and E lies
between Borel sets D ⊆ E ⊆ B with H^k(B ∖ D) = 0; hence H^k⌞E is Borel
regular, and so is its image under the Borel map [x ↦ (x, t(x))]. The
image is finite on compact sets K, since K ⊆ B(0, j) × G(n, k) for some j
and H^k(E ∩ B(0, j)) < ∞. By Federer 2.2.5 it is a Radon measure. The
equality ‖v(E)‖ = H^k⌞E on all sets follows from the existence of g_E at
H^k almost all points of E, and the integral formula follows from Federer
2.4.18 applied to the image measure and from the almost everywhere
equality t = g_E. Finally, ‖Σ_i c_i v(E_i)‖ = Σ_i c_i H^k⌞E_i by the
equality for each E_i.

For 3.5(1), let V = Σ_i c_i v(E_i) and μ = ‖V‖ = Σ_i c_i H^k⌞E_i, a Radon
measure by 3.1. Blueprint new:density_tangent is proved for such μ. First,
Tan^k(μ, x) = Tan^k(H^k⌞E_i, x) for H^k almost all x ∈ E_i
(`rectifiable_sum_tangent_equal`): on the strata of Federer 3.3.18 for
μ⌞B(0, j), the tangent cones of μ⌞S and of H^k⌞S agree, and Federer
2.10.19(4) and 3.2.32 pass from the strata to μ and to H^k⌞E_i. Hence
Tan^k(μ, x) ∈ G(n, k) for μ almost all x, and Tan^k(μ, ·) is μ measurable,
being H^k⌞E_i measurable on each E_i. Secondly, Θ^k(H^k⌞E_i, x) = 1_{E_i}(x)
for H^k almost all x (Federer 3.2.19), and the tails Σ_{i ≥ N} c_i H^k⌞E_i
have small upper density outside small H^k measure (Federer 2.10.19(3));
hence Θ^k(μ, x) = θ(x) = Σ_i c_i 1_{E_i}(x) for H^k almost all x, and
0 < Θ^k(μ, x) < ∞ for μ almost all x. Thirdly, μ = H^k⌞θ: both sides agree
on H^k measurable sets by monotone convergence (Federer 2.4.8); for an
arbitrary set A, a Borel cover B of A with μ(B) = μ(A) gives
(H^k⌞θ)(A) ≤ μ(A), and H^k measurable covers C of A with
(H^k⌞θ)(C) < (H^k⌞θ)(A) + ε give μ(A) ≤ (H^k⌞θ)(A). Replacing θ by
Θ^k(μ, ·), which changes it only on an H^k null set, gives
‖V‖ = H^k⌞Θ^k(‖V‖, ·). Finally, Federer 2.3.6 gives a Borel map t equal to
Tan^k(μ, ·) μ almost everywhere and to Tan^k(H^k⌞E_i, ·) H^k almost
everywhere on each E_i; then V = [x ↦ (x, t(x))]_# μ by al:3.5:lem, and
the integral formula follows from Federer 2.4.18.

For the “only if” half of 3.5(1)(a), let V ∈ RV_k(R^n), W = ‖V‖, and let
t be a Borel map with V = [x ↦ (x, t(x))]_# W and t(x) = Tan^k(W, x) for W
almost all x (3.5(1)(b)). For β ∈ K(G(n, k)), Federer 2.4.18 turns the
quotient V(β_(a,r))/W B(a, r) of 3.3 into the W mean of β ∘ t over B(a, r)
(`allard_quotient_graph_mean`). For a bounded Borel function f, the W means
of f over B(x, r) tend to f(x) for W almost all x
(`allard_ball_mean_limit`): Federer 2.9.8, applied with the centred closed
balls of 2.8.18 to W⌞B(0, j + 1), gives the limit at W almost all x with
|x| < j. Hence the quotients converge to β(Tan^k(W, a)) for W almost all a
and every β in the countable dense family of new:countable_dense; the
estimate `allard_quotient_difference` of 3.3 extends the convergence to
every β ∈ K(G(n, k)), and V^{(a)}(β) = β(Tan^k(W, a)) follows from the
definition of the disintegration.

For the “if” half, let V ∈ V_k(R^n) satisfy the three conditions at W
almost all a. By 2.8(5), the set P = {x : 0 < Θ^{*k}(W, x) < ∞} is
countably (H^k, k) rectifiable and W = H^k⌞Θ^k(W, ·). Let θ equal
Θ^{*k}(W, ·) on P and 0 elsewhere; θ is a Borel function (the Borel assertion
in Federer 3.3.15) and equals Θ^k(W, ·) at H^k almost all points. Federer 2.3.3 yields H^k
measurable sets E_i ⊂ P and numbers r_i > 0 with θ = Σ_i r_i 1_{E_i}. The
inequality r_i H^k(E_i ∩ B(0, j)) ≤ W B(0, j) shows that each E_i is
locally (H^k, k) rectifiable, and W = Σ_i r_i H^k⌞E_i on all sets
(`allard_rectifiable_sum_weight`). The image of a Radon measure over R^n
under a Borel graph map [x ↦ (x, t(x))] is a varifold
(`allard_graph_pushforward_varifold`). If V^{(x)} is the Dirac measure at
t(x) for W almost all x, the integral formula of 3.3 and the uniqueness of
rem:2.6(2) give V = [x ↦ (x, t(x))]_# W
(`allard_disintegration_pushforward`). Choosing for t a Borel version of
Tan^k(W, ·) and applying al:3.5:lem to Σ_i r_i v(E_i), whose weight is W,
yields V = Σ_i r_i v(E_i) ∈ RV_k(R^n).

For 3.5(1)(c), let first V = Σ_i c_i v(E_i) with positive integers c_i and
W = ‖V‖. By new:density_tangent, Θ^k(W, a) = Σ_i c_i 1_{E_i}(a) for W
almost all a, and this value is finite there. A finite sum of nonnegative
integers is an integer (`allard_natural_sum`), which proves the “only if”
half. Conversely, let V = Σ_i c_i v(F_i) ∈ RV_k(R^n), W = ‖V‖ =
Σ_i c_i H^k⌞F_i and θ = Σ_i c_i 1_{F_i}, and suppose that Θ^k(W, a) is a
nonnegative integer for W almost all a. The set of the remaining points
meets each F_i in an H^k null set, since c_i H^k(F_i ∩ A) ≤ W(A) for every
A. Let Z be the union of these null sets and of the H^k null set where
Θ^k(W, ·) ≠ θ. Outside Z the function θ takes nonnegative integer values:
it equals Θ^k(W, ·) at the points of the sets F_i and 0 elsewhere. Set
E_l = {x : θ(x) ≥ l + 1} ∖ Z for l = 0, 1, …. Each E_l is H^k measurable,
and Σ_l 1_{E_l} = θ outside Z (`allard_natural_prefix_sum`); hence
W = H^k⌞Σ_l 1_{E_l}, because W = H^k⌞θ and a density may be changed on an
H^k null set. Each E_l lies in the union of the
F_i, and H^k(E_l ∩ B(0, j)) ≤ W B(0, j) < ∞ because Σ_l 1_{E_l} ≥ 1 on E_l
(`allard_density_cell_bound`); hence E_l is locally (H^k, k) rectifiable.
By 3.5(1)(a), V^{(a)} is the Dirac measure at Tan^k(W, a) for W almost all
a. As in the “if” half of (a), W = Σ_l H^k⌞E_l, and both V and Σ_l v(E_l)
are the image of W under [x ↦ (x, t(x))] for a Borel version t of
Tan^k(W, ·) (`allard_density_sum_varifold`). Hence V = Σ_l v(E_l) ∈
IV_k(R^n).

For 3.5(2), let V_l = Σ_i c_(l,i) v(E_(l,i)) for each l, the representations
being chosen by 3.5. Since all summands are nonnegative, V =
Σ_l Σ_i c_l c_(l,i) v(E_(l,i)); the canonical coding of ℕ × ℕ turns the
double series into a single series (`rectifiable_indexed_sum_iterated`),
the unused codes carrying v(∅) = 0 with coefficient 1. Hence V ∈ RV_k(R^n),
and V ∈ IV_k(R^n) when all coefficients are integers. With θ_l =
Σ_i c_(l,i) 1_(E_(l,i)) and θ = Σ_l c_l θ_l, new:density_tangent gives
Θ^k(‖V‖, ·) = θ and Θ^k(‖V_l‖, ·) = θ_l at H^k almost all points, which
yields the density formula. For H^k almost all x ∈ E_(l,i), both
Tan^k(‖V‖, x) and Tan^k(‖V_l‖, x) equal Tan^k(H^k⌞E_(l,i), x)
(`rectifiable_sum_tangent_agree`); since ‖V_l‖ = Σ_i c_(l,i) H^k⌞E_(l,i),
the tangent formula holds ‖V_l‖ almost everywhere.
