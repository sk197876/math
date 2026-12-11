# Allard 2: Preliminaries, items 2.1–2.8, partial (printed pp. 420–429)

[README](../README.md) · [Divergences](divergences.md) · the assumptions audit

Source numbering and printed pages refer to W. K. Allard, “On the first
variation of a varifold”, *Ann. of Math. (2)* 95 (1972), 417–491
(bibliography key `Allard1972`); blueprint labels refer to
[blueprint/sections2to5.tex](../blueprint/sections2to5.tex). The notation is
Federer's: Hom(V, W) is the space of linear maps, f^* the adjoint, f ∘ g the
composition, f • g the inner product of Hom(V, W) and ∧_k f the induced map
of exterior algebras. A covector ω ∈ Hom(V, R) and a vector b ∈ W give the
map ω · b = [v ↦ ω(v) b] of Hom(V, W).

The formal objects are listed below.

| File | Contents |
| --- | --- |
| [AllardHomInnerProduct.v](../theories/AllardHomInnerProduct.v) | 2.2: the inner product and the two norms of Hom(V, W); the map ω · b. |
| [AllardExteriorPowers.v](../theories/AllardExteriorPowers.v) | 2.2(1) and 2.2(2). |
| [AllardOrthogonalProjectors.v](../theories/AllardOrthogonalProjectors.v) | Orthogonal projectors of rank k on a finite dimensional inner product space V; 2.3(1)–(5). |
| [AllardGrassmann.v](../theories/AllardGrassmann.v) | G(n, k) as a compact metric space and G_k(R^n) = R^n × G(n, k). |
| [AllardGrassmannSubspaces.v](../theories/AllardGrassmannSubspaces.v) | The homeomorphism between G(n, k) and Federer's G(n, k) of subspaces. |
| [AllardJacobians.v](../theories/AllardJacobians.v) | 2.4 and 2.4(1). |
| [AllardExteriorRankOne.v](../theories/AllardExteriorRankOne.v) | 2.4: rank-one factorisation, rank at most one, operator and Hilbert–Schmidt norms, and the adjoint-composite determinant square-root form. |
| [AllardProjectionFormula.v](../theories/AllardProjectionFormula.v) | Blueprint new:projection_formula: the operators A and P and their algebraic properties. |
| [AllardProjectionContinuity.v](../theories/AllardProjectionContinuity.v) | Blueprint new:projection_formula: openness of the domain and continuity of [(L, S) ↦ P]. |
| [AllardOrthogonalComplement.v](../theories/AllardOrthogonalComplement.v) | 2.3: the complementary orthogonal projector 1 − S and its image. |
| [AllardSubmanifolds.v](../theories/AllardSubmanifolds.v) | rem:2.5:def: Allard's own chart definition, with global maps; the implication from Allard's definition to Federer's smooth-submanifold predicate. |
| [AllardProjectionSmooth.v](../theories/AllardProjectionSmooth.v) | new:charts: the projection formula along a family of class k, and the smooth tangent projector of an Allard chart. |
| [AllardSubmanifoldCharts.v](../theories/AllardSubmanifoldCharts.v) | 2.5 and new:charts with the charts of Federer 3.1.19(4): existence with convex parameter domain, openness, inverse and homeomorphism laws, tangent planes, inverse differentials, and smooth maps on M. |
| [AllardSubmanifoldProjector.v](../theories/AllardSubmanifoldProjector.v) | new:charts: the smooth tangent projector on the domain of a Federer chart. |
| [AllardSubmanifoldFields.v](../theories/AllardSubmanifoldFields.v) | 2.5(a), (c), (d) and new:charts: the orthogonal projection onto Tan(M, x), its uniqueness and its local smooth representation; X(M), X^⊥(M), proper inclusion, G_k(M); Tan(M, g) and Nor(M, g). |
| [AllardSecondFundamentalForm.v](../theories/AllardSecondFundamentalForm.v) | 2.5(1)–(3): symmetry of the derivative of a derivative field, the second fundamental form b(M; a), and the mean curvature vectors h(M; a) and h(M; a, S). |
| [AllardSubmanifoldEquivalence.v](../theories/AllardSubmanifoldEquivalence.v) | new:charts, rem:2.5:def: local graphs of class ∞ and the equivalence of Allard's chart condition with Federer's smooth-submanifold predicate. |
| [AllardMeasuresUP.v](../theories/AllardMeasuresUP.v) | 2.6(1): Allard's literal Borel-regular predicate and Borel additivity. |
| [AllardMeasures.v](../theories/AllardMeasures.v) | rem:2.6(1): equivalence of Allard and Federer Borel regular measures. |
| [AllardRadonMeasures.v](../theories/AllardRadonMeasures.v) | 2.6(2) and rem:2.6(2): local finiteness on compact sets and the Radon-measure equivalence on locally compact separable metric spaces. |
| [AllardWeakTopology.v](../theories/AllardWeakTopology.v) | 2.6(2), rem:2.6(2) and 2.6(2)(a)(b): the values μ(f), the weak topology, the correspondence with the functionals on K(X), and weak compactness. |
| [AllardExtendedLimits.v](../theories/AllardExtendedLimits.v) | Lower and upper limits of sequences of extended real numbers through eventual bounds, used in 2.6(2)(c)(d). |
| [AllardWeakConvergence.v](../theories/AllardWeakConvergence.v) | 2.6(2)(c)(d): weak convergence through open and compact sets, and convergence of μ_i(A). |
| [AllardCountableDense.v](../theories/AllardCountableDense.v) | Blueprint new:countable_dense: a countable subset D of K(X) approximating every f ∈ K(X) by i^{-1} l_j. |
| [AllardMeasureDerivative.v](../theories/AllardMeasureDerivative.v) | 2.6(3) and rem:2.6(3): the derivative of a nondecreasing family of Radon measures. |
| [AllardWeakMetric.v](../theories/AllardWeakMetric.v) | Blueprint new:weak_metric: the metric ϱ inducing the weak topology on the compact sets of 2.6(2)(a), and sequential compactness. |
| [AllardBesicovitch.v](../theories/AllardBesicovitch.v) | 2.7(1), with the bounded-radius correction: Euclidean balls split into finitely many disjointed families covering A. |
| [AllardBesicovitchMeasures.v](../theories/AllardBesicovitchMeasures.v) | 2.7(2) and rem:2.7(2): the estimate μ(U ∖ A(p)) ≤ p^{-1} B(n) ν(U), and the approximation of μ almost every point of U by the supports of μ_i⌞A(i, p). |
| [AllardRectifiabilityPreliminaries.v](../theories/AllardRectifiabilityPreliminaries.v) | 2.8(1)–(3): Hausdorff measure and densities on U, the estimates 2.8(2)(a)–(c), and Tan^k(μ, a). |
| [AllardClassOneSectionExtension.v](../theories/AllardClassOneSectionExtension.v) | new:rectifiable_equiv: the sections F(z) = z + χ(p(z)) (g(p(z)) − z) of an orthogonal graph chart and their countable families. |
| [AllardRectifiabilityEquivalence.v](../theories/AllardRectifiabilityEquivalence.v) | 2.8(4), new:rectifiable_equiv and 2.8(4)(a)(b): Allard's (H^k, k) rectifiability, its equivalence with Federer's, and the density and tangent-plane assertions. |
| [AllardApproximateTangentCones.v](../theories/AllardApproximateTangentCones.v) | rem:2.8(3): Tan^k(μ, a) as Federer's approximate tangent cone, the compact cones of zero density, and monotonicity in μ. |
| [AllardDensityIdentification.v](../theories/AllardDensityIdentification.v) | Supporting results for 2.8(5): copies of Federer results for 2.9.8 and 4.1.28 that are not yet in the registered Federer build, and the Radon–Nikodym theorem over the inner metric space of R^n. |
| [AllardRectifiableMapTangents.v](../theories/AllardRectifiableMapTangents.v) | Supporting results for 2.8(6) for globally Lipschitz maps. The image of a measurable rectifiable set is measurable. In (b), the range of the approximate derivative equals the approximate tangent of the image at almost every image point, simultaneously for every source point in its fibre. |
| [AllardRectifiableMapArea.v](../theories/AllardRectifiableMapArea.v) | 2.8(6)(a) for globally Lipschitz maps on a finite measurable rectifiable source. Federer 3.2.20 identifies the integral of the intrinsic tangent Jacobian on the selected source subset with the integral of its fibre multiplicity. |
| [AllardRectifiableMapDifferentials.v](../theories/AllardRectifiableMapDifferentials.v) | Compares the intrinsic approximate Jacobian with the exterior norm of the ordinary differential on the approximate tangent. For a globally Lipschitz differentiable map, the image of this tangent under the differential agrees with the image tangent on the same almost-everywhere fibres as in 2.8(6)(b). |
| [AllardRectifiabilityCriterion.v](../theories/AllardRectifiabilityCriterion.v) | 2.8(5) for U = R^n: rectifiability of the sets {a < Θ^{*k}(μ, ·) < b} and μ = H^k⌞Θ^k(μ, ·). |

[tests/Assumptions.v](../tests/Assumptions.v) prints the assumptions of the
principal results; `make audit` writes them to
the assumptions audit. Every listed result depends only on
`boolp.propositional_extensionality`, `boolp.functional_extensionality_dep`
and `boolp.constructive_indefinite_description`.

## Item map

| Allard | Assertion | Rocq | Status |
| --- | --- | --- | --- |
| 2.1 | Notation of Federer's book. | Federer library | Used as is. |
| 2.2 | f • g = trace(f^* ∘ g) for f, g ∈ Hom(V, W). | [`allard_2_2_hom_inner`](../theories/AllardHomInnerProduct.v#L118) | Formalised. |
| 2.2 | \|f\| = (f • f)^{1/2}. | [`allard_2_2_hom_norm`](../theories/AllardHomInnerProduct.v#L124) | Formalised. |
| 2.2 | ‖f‖ ≤ \|f\| ≤ (dim V)^{1/2} ‖f‖. | [`allard_2_2_norm_comparison`](../theories/AllardHomInnerProduct.v#L135) | Formalised. |
| 2.2 | (ω · b) • A = ω(A^*(b)). | [`rank_one_map`](../theories/AllardHomInnerProduct.v#L156), [`rank_one_map_hom_inner`](../theories/AllardHomInnerProduct.v#L169) | Formalised. |
| 2.2(1) | det(1 + t f) = Σ_{i=0}^{m} t^i trace(∧_i f). | [`allard_2_2_1`](../theories/AllardExteriorPowers.v#L32) | Formalised. |
| 2.2(2) | (∧_k f)^* = ∧_k(f^*). | [`allard_2_2_2`](../theories/AllardExteriorPowers.v#L56) | Formalised. |
| 2.3 | Orthogonal projectors of rank k: S ∘ S = S, S^* = S, trace S = k. | [`is_orthogonal_projector`](../theories/AllardOrthogonalProjectors.v#L61), [`orthogonal_projector_frame`](../theories/AllardOrthogonalProjectors.v#L192) | Formalised; see the divergences. |
| 2.3 | S^⊥ = 1 − S ∈ G(n, n − k) and im S^⊥ = (im S)^⊥. | [`orthogonal_projector_perp`](../theories/AllardOrthogonalComplement.v#L38), [`orthogonal_projector_perp_is_orthogonal_projector`](../theories/AllardOrthogonalComplement.v#L124), [`orthogonal_projector_perp_image`](../theories/AllardOrthogonalComplement.v#L142), [`allard_2_3_perp`](../theories/AllardOrthogonalComplement.v#L177) | Formalised for k ≤ n. |
| 2.3 | G(n, k) with the metric \|S − T\|, compact. | [`orthogonal_projectors`](../theories/AllardGrassmann.v#L66), [`projection_grassmann`](../theories/AllardGrassmann.v#L71), [`projection_grassmann_distanceE`](../theories/AllardGrassmann.v#L107), [`projection_grassmann_compact`](../theories/AllardGrassmann.v#L220) | Formalised. |
| 2.3 | Correspondence with Federer's G(n, k). | [`subspace_projector`](../theories/AllardGrassmannSubspaces.v#L172), [`projector_subspace`](../theories/AllardGrassmannSubspaces.v#L185), [`allard_2_3_identification`](../theories/AllardGrassmannSubspaces.v#L241) | Formalised. |
| 2.3 | G_k(R^n) = R^n × G(n, k). | [`grassmann_bundle`](../theories/AllardGrassmann.v#L254), [`grassmann_bundle_distanceE`](../theories/AllardGrassmann.v#L260), [`grassmann_bundle_locally_compact`](../theories/AllardGrassmann.v#L267), [`grassmann_bundle_separable`](../theories/AllardGrassmann.v#L276) | Formalised. |
| 2.3(1) | S(x) • S(y) = S(x) • y. | [`allard_2_3_1`](../theories/AllardOrthogonalProjectors.v#L254) | Formalised for every V. |
| 2.3(2) | \|S(x)\|^2 = S(x) • x. | [`allard_2_3_2`](../theories/AllardOrthogonalProjectors.v#L261) | Formalised for every V. |
| 2.3(3) | 1 • S = trace S = k = \|S\|^2. | [`allard_2_3_3`](../theories/AllardOrthogonalProjectors.v#L268) | Formalised for every V. |
| 2.3(4) | (ω · v) • S = ω(S(v)). | [`allard_2_3_4`](../theories/AllardOrthogonalProjectors.v#L285) | Formalised for every V. |
| 2.3(5) | f • S = f^* • S = trace(f ∘ S). | [`allard_2_3_5`](../theories/AllardOrthogonalProjectors.v#L296) | Formalised for every V. |
| 2.4 | Rank-one factorisation and rank at most one, plus ‖∧_k(f ∘ S)‖ = \|f(u_1) ∧ ⋯ ∧ f(u_k)\|, its Gram form and equality of operator and Hilbert–Schmidt norms. | [`allard_2_4`](../theories/AllardJacobians.v#L227), [`allard_2_4_gram`](../theories/AllardJacobians.v#L243), [`allard_2_4_rank_one_factor`](../theories/AllardExteriorRankOne.v#L266), [`allard_2_4_rank_at_most_one`](../theories/AllardExteriorRankOne.v#L305), [`allard_2_4_hilbert_norm`](../theories/AllardExteriorRankOne.v#L323) | Formalised. |
| 2.4 | Determinant square-root form det((f ∘ j)^* ∘ (f ∘ j))^{1/2}, including zero maps and empty determinants. | [`restricted_exterior_determinant`](../theories/AllardExteriorRankOne.v#L359), [`allard_2_4_determinant`](../theories/AllardExteriorRankOne.v#L383), [`allard_2_4_projector_determinant`](../theories/AllardExteriorRankOne.v#L430) | Formalised using intrinsic adjoints, not matrix notation. |
| 2.4(1) | (d/dt) ‖∧_k((1 + t f) ∘ S)‖ at t = 0 equals f • S. | [`allard_2_4_1`](../theories/AllardJacobians.v#L280) | Formalised. |
| new:projection_formula | A = S ∘ L^* ∘ L ∘ S + 1 − S is invertible if and only if L \| im S is injective. | [`projection_formula_operator`](../theories/AllardProjectionFormula.v#L52), [`projection_formula_operator_injective`](../theories/AllardProjectionFormula.v#L119) | Formalised. |
| new:projection_formula | P = L ∘ S ∘ A^{-1} ∘ L^* is the orthogonal projection onto L[im S]. | [`projection_formula_map`](../theories/AllardProjectionFormula.v#L155), [`projection_formula_map_symmetric`](../theories/AllardProjectionFormula.v#L208), [`projection_formula_map_idempotent`](../theories/AllardProjectionFormula.v#L227), [`projection_formula_map_image`](../theories/AllardProjectionFormula.v#L232), [`projection_formula_orthogonal_projector`](../theories/AllardProjectionFormula.v#L320) | Formalised. |
| new:projection_formula | L \| im S is injective if and only if ‖∧_k(L ∘ S)‖ > 0. | [`projection_formula_jacobian`](../theories/AllardProjectionFormula.v#L281), [`projection_formula_domainE`](../theories/AllardProjectionContinuity.v#L156) | Formalised. |
| new:projection_formula | The set {(L, S) ∈ Hom(R^n, R^p) × G(n, k) : ‖∧_k(L ∘ S)‖ > 0} is open. | [`projection_formula_grassmann_open`](../theories/AllardProjectionContinuity.v#L259) | Formalised. |
| new:projection_formula | [(L, S) ↦ P] is continuous on {(L, S) : A is invertible}, an open subset of Hom(R^n, R^p) × Hom(R^n, R^n) whose intersection with Hom(R^n, R^p) × G(n, k) is {‖∧_k(L ∘ S)‖ > 0}. | [`projection_formula_domain`](../theories/AllardProjectionContinuity.v#L150), [`projection_formula_domain_open`](../theories/AllardProjectionContinuity.v#L182), [`projection_formula_on`](../theories/AllardProjectionContinuity.v#L196), [`projection_formula_onP`](../theories/AllardProjectionContinuity.v#L201), [`projection_formula_continuous`](../theories/AllardProjectionContinuity.v#L209) | Formalised; see the divergences. |

| 2.5 | A smooth m dimensional submanifold is a submanifold of class ∞ in the sense of Federer 3.1.19; a chart (W, Y, φ, ψ) is a coordinate system of Federer 3.1.19(4) with maps of class ∞. | [`is_euclidean_smooth_submanifold`](../../Federer1969/theories/FiniteInnerSmoothSubmanifoldUP.v#L17), [`is_submanifold_chart`](../theories/AllardSubmanifoldCharts.v#L44) | Formalised. |
| 2.5 | Smooth maps on M: local ambient extensions of class ∞. | [`is_submanifold_smooth_map`](../theories/AllardSubmanifoldCharts.v#L210), [`submanifold_smooth_map_relative_class`](../theories/AllardSubmanifoldCharts.v#L218) | Formalised. |
| new:charts | M has a chart with convex Y at each point; W and Y are open. | [`submanifold_chart_exists`](../theories/AllardSubmanifoldCharts.v#L185), [`submanifold_chart_open_domain`](../theories/AllardSubmanifoldCharts.v#L85), [`submanifold_chart_open_parameters`](../theories/AllardSubmanifoldCharts.v#L89) | Formalised. |
| new:charts | ψ ∘ φ = 1 on M ∩ W, and ψ is a homeomorphism of Y onto M ∩ W with inverse φ \| M ∩ W. | [`submanifold_chart_base_inverse`](../theories/AllardSubmanifoldCharts.v#L118), [`submanifold_chart_homeomorphism`](../theories/AllardSubmanifoldCharts.v#L128) | Formalised. |
| new:charts | Tan(M,x) = im Dψ(φ(x)), Dφ(ψ(u)) ∘ Dψ(u) = 1, and Dφ(x) \| Tan(M,x) inverts Dψ(φ(x)). | [`submanifold_chart_tangent`](../theories/AllardSubmanifoldCharts.v#L145), [`submanifold_chart_differential_left_inverse`](../theories/AllardSubmanifoldCharts.v#L162) | Formalised. |
| new:charts | F is smooth if and only if F ∘ ψ is of class ∞ for every chart; then F ∘ ψ ∘ φ extends F \| M ∩ W. | [`submanifold_smooth_mapP`](../theories/AllardSubmanifoldCharts.v#L261), [`submanifold_smooth_map_coordinates`](../theories/AllardSubmanifoldCharts.v#L231), [`submanifold_chart_local_extension`](../theories/AllardSubmanifoldCharts.v#L244) | Formalised. |
| new:charts | π_Tan(M,x) = L(x) ∘ (L(x)^* ∘ L(x))^{-1} ∘ L(x)^* with L(x) = Dψ(φ(x)), and the right side is of class ∞ on W. | [`submanifold_chart_tangent_projector_smooth`](../theories/AllardSubmanifoldProjector.v#L50), [`projection_formula_norm_class_all_orders`](../theories/AllardProjectionSmooth.v#L290), [`smooth_euclidean_raw_differential`](../theories/AllardProjectionSmooth.v#L316) | Formalised; see the divergences. |
| rem:2.5:def | Allard's chart definition, with global maps. | [`is_allard_chart`](../theories/AllardSubmanifolds.v#L37), [`is_allard_smooth_submanifold`](../theories/AllardSubmanifolds.v#L49), [`allard_chart_homeomorphism`](../theories/AllardSubmanifolds.v#L97), [`allard_chart_tangent_range`](../theories/AllardSubmanifolds.v#L139), [`allard_chart_tangent_projector_smooth`](../theories/AllardProjectionSmooth.v#L378) | Formalised; superseded by the Federer charts above. |
| new:charts | Allard's definition implies Federer's smooth-submanifold predicate. | [`allard_implies_federer_smooth`](../theories/AllardSubmanifolds.v#L201) | Formalised, including dimension zero. |
| new:charts | Near each b ∈ M there are linear maps p of R^n into R^m and j of R^m into R^n with p ∘ j = 1, open sets V0 ∋ p(b) and W0 ∋ b, and a map g of class ∞ on V0 such that p(g(y)) = y and g(y) ∈ M for y ∈ V0, and g(p(x)) = x for x ∈ M ∩ W0. | [`smooth_submanifold_local_graph`](../theories/AllardSubmanifoldEquivalence.v#L73) | Formalised; see the divergences. |
| new:charts | Federer's smooth-submanifold predicate implies Allard's definition, hence the two are equivalent. | [`federer_implies_allard_smooth`](../theories/AllardSubmanifoldEquivalence.v#L176), [`allard_federer_smooth_equiv`](../theories/AllardSubmanifoldEquivalence.v#L273) | Formalised, including dimension zero. |
| 2.3, 2.5 | π_Tan(M,x) is the orthogonal projection onto Tan(M, x); it is unique, exists at each x ∈ M, and agrees on M ∩ W with a map of class ∞ on an open neighbourhood W of each point. | [`is_submanifold_tangent_projector`](../theories/AllardSubmanifoldFields.v#L80), [`submanifold_tangent_projector_unique`](../theories/AllardSubmanifoldFields.v#L87), [`submanifold_tangent_projector_exists`](../theories/AllardSubmanifoldFields.v#L126), [`submanifold_tangent_projector_local`](../theories/AllardSubmanifoldFields.v#L107) | Formalised. |
| 2.5(a) | X(M) and X^⊥(M): smooth maps of M into R^n with compact support relative to M and values in Tan(M, x), respectively Nor(M, x). | [`submanifold_support`](../theories/AllardSubmanifoldFields.v#L138), [`is_submanifold_vector_field`](../theories/AllardSubmanifoldFields.v#L143), [`is_submanifold_tangent_field`](../theories/AllardSubmanifoldFields.v#L154), [`is_submanifold_normal_field`](../theories/AllardSubmanifoldFields.v#L161) | Formalised; Nor(M, x) is the orthogonal complement of Tan(M, x). |
| 2.5 | The inclusion of M into U is proper. | [`is_proper_inclusion`](../theories/AllardSubmanifoldFields.v#L168) | Formalised. |
| 2.5(c) | Tan(M, g) and Nor(M, g) exist; for g ∈ X(U) they belong to X(M) and X^⊥(M). | [`is_submanifold_tangent_part`](../theories/AllardSubmanifoldFields.v#L175), [`is_submanifold_normal_part`](../theories/AllardSubmanifoldFields.v#L181), [`submanifold_tangent_part_exists`](../theories/AllardSubmanifoldFields.v#L196), [`allard_2_5_c`](../theories/AllardSubmanifoldFields.v#L276) | Formalised; X(U) is given by a map of class ∞ on U with compact support in U. |
| 2.5(d) | G_k(M) = (M × G(n, k)) ∩ {(x, S) : im S ⊆ Tan(M, x)}. | [`submanifold_grassmann_bundle`](../theories/AllardSubmanifoldFields.v#L188) | Formalised. |
| 2.5(1) | D(Df)(a) is symmetric whenever Df is differentiable at a (Federer 3.1.11). | [`derivative_field_symmetric`](../theories/AllardSecondFundamentalForm.v#L59) | Formalised. |
| 2.5(1) | Each ν ∈ Nor(M, a) is g(a) for some g ∈ X^⊥(M). | [`submanifold_normal_field_value`](../theories/AllardSecondFundamentalForm.v#L305) | Formalised. |
| 2.5(1) | There is a unique symmetric bilinear b(M; a) : Tan(M, a) × Tan(M, a) → Nor(M, a) with v • Dg(a)(w) = − b(M; a)(v, w) • g(a) for g ∈ X^⊥(M). | [`is_second_fundamental_form`](../theories/AllardSecondFundamentalForm.v#L134), [`second_fundamental_form_exists`](../theories/AllardSecondFundamentalForm.v#L171), [`second_fundamental_form_unique`](../theories/AllardSecondFundamentalForm.v#L359), [`allard_2_5_1_a`](../theories/AllardSecondFundamentalForm.v#L385) | Formalised; Dg(a) is the differential at a of any map agreeing with g on M near a. |
| 2.5(2) | There is a unique h(M; a) ∈ Nor(M, a) with (Dg(a) ∘ π_Tan(M,a)) • π_Tan(M,a) = − g(a) • h(M; a), and h(M; a) = Σ_i b(M; a)(u_i, u_i) for an orthonormal basis u of Tan(M, a). | [`is_mean_curvature_vector`](../theories/AllardSecondFundamentalForm.v#L401), [`allard_2_5_1_b`](../theories/AllardSecondFundamentalForm.v#L504) | Formalised. |
| 2.5(3) | For (a, S) ∈ G_k(M) there is a unique h(M; a, S) ∈ Nor(M, a) with (Dg(a) ∘ π_Tan(M,a)) • S = − g(a) • h(M; a, S), and h(M; a, S) = Σ_i b(M; a)(u_i, u_i) for an orthonormal basis u of im S. | [`mean_curvature_vector_frame`](../theories/AllardSecondFundamentalForm.v#L429), [`mean_curvature_vector_unique`](../theories/AllardSecondFundamentalForm.v#L455), [`allard_2_5_1_c`](../theories/AllardSecondFundamentalForm.v#L481) | Formalised for 0 ≤ k ≤ m; see rem:2.5. |
| 2.6(1) | Allard and Federer Borel regular measures are equivalent. | [`is_allard_borel_regular_measure`](../theories/AllardMeasuresUP.v#L30), [`allard_2_6_1`](../theories/AllardMeasures.v#L212) | Formalised for every topological space. |
| 2.6(2) | Allard and Federer Radon measures are equivalent on locally compact separable metric spaces. | [`is_allard_radon_measure`](../theories/AllardRadonMeasures.v#L30), [`allard_2_6_2`](../theories/AllardRadonMeasures.v#L143), [`allard_2_6_2_federer_to_allard`](../theories/AllardRadonMeasures.v#L43), [`allard_2_6_2_allard_to_federer`](../theories/AllardRadonMeasures.v#L122) | Formalised. |
| 2.6(2) | μ(f) = ∫ f dμ for f ∈ K(X); the weak topology is generated by the sets {μ : a < μ(f) < b} with a, b ∈ R and f ∈ K(X). | [`radon_value`](../theories/AllardWeakTopology.v#L44), [`allard_weak_map`](../theories/AllardWeakTopology.v#L220), [`allard_weak_space`](../theories/AllardWeakTopology.v#L228), [`allard_weak_strip`](../theories/AllardWeakTopology.v#L232), [`allard_2_6_2_weak_topology`](../theories/AllardWeakTopology.v#L286) | Formalised; see the divergences. |
| rem:2.6(2) | [μ ↦ [f ↦ μ(f)]] maps the Radon measures bijectively onto the linear functionals on K(X) nonnegative on nonnegative functions; μ(V) = sup {μ(f) : f ∈ K(X), 0 ≤ f ≤ 1, spt f ⊆ V} for open V. | [`radon_value_unique`](../theories/AllardWeakTopology.v#L145), [`radon_value_representation`](../theories/AllardWeakTopology.v#L159), [`allard_radon_value_unique`](../theories/AllardWeakTopology.v#L565), [`allard_radon_value_representation`](../theories/AllardWeakTopology.v#L578), [`allard_radon_open_supremum`](../theories/AllardWeakTopology.v#L593) | Formalised. |
| 2.6(2)(a) | The Radon measures ν with ν(G) ≤ B(G) for G ∈ 𝒢 form a weakly compact set. | [`allard_2_6_2_a`](../theories/AllardWeakTopology.v#L421) | Formalised. |
| 2.6(2)(b) | lim μ_i = μ if and only if lim μ_i(f) = μ(f) for f ∈ K(X). | [`allard_2_6_2_b`](../theories/AllardWeakTopology.v#L254), [`allard_weak_cvg`](../theories/AllardWeakTopology.v#L238) | Formalised. |
| 2.6(2)(c) | lim μ_i = μ if and only if liminf μ_i(G) ≥ μ(G) for open G and limsup μ_i(K) ≤ μ(K) for compact K. | [`allard_2_6_2_c`](../theories/AllardWeakConvergence.v#L366), [`allard_weak_cvg_nonnegative`](../theories/AllardWeakConvergence.v#L199) | Formalised; see the divergences. |
| 2.6(2)(d) | If lim μ_i = μ, Clos A is compact and μ(Bdry A) = 0, then lim μ_i(A) = μ(A). | [`allard_2_6_2_d`](../theories/AllardWeakConvergence.v#L476) | Formalised. |
| new:countable_dense | There are l_1, l_2, … ∈ K(X) with 0 ≤ l_j ≤ 1 and a countable D ⊆ K(X) containing them such that every f ∈ K(X) satisfies \|f − g_i\| ≤ i^{-1} l_j for some j and g_1, g_2, … ∈ D. | [`new_countable_dense`](../theories/AllardCountableDense.v#L490), [`allard_tent_sum_approx`](../theories/AllardCountableDense.v#L384), [`allard_tent_cutoff`](../theories/AllardCountableDense.v#L448) | Formalised; see the divergences. |
| 2.6(3) | If μ_r(A) ≤ μ_s(A) for r < s, then for L^1 almost all r there is a Radon measure μ'(r) with μ'(r)(f) = lim_{h→0} h^{-1}(μ_{r+h}(f) − μ_r(f)) for f ∈ K(X). | [`allard_2_6_3`](../theories/AllardMeasureDerivative.v#L376), [`allard_derivative_exists`](../theories/AllardMeasureDerivative.v#L301), [`radon_value_measure_mono`](../theories/AllardMeasureDerivative.v#L65), [`allard_family_ae`](../theories/AllardMeasureDerivative.v#L203) | Formalised; see the divergences. |
| rem:2.6(3) | The difference quotients are estimated through the monotonicity of [r ↦ μ_r]. | [`allard_derivative_exists`](../theories/AllardMeasureDerivative.v#L301) | Formalised as the proof route of 2.6(3). |
| new:weak_metric | For D = {d_1, d_2, …} as in new:countable_dense and M as in 2.6(2)(a), ϱ(μ, ν) = Σ_i 2^{-i} inf {1, \|μ(d_i) − ν(d_i)\|} is a metric on M inducing the weak topology; every sequence in M has a weakly convergent subsequence. | [`new_weak_metric`](../theories/AllardWeakMetric.v#L573), [`allard_weak_metric`](../theories/AllardWeakMetric.v#L128), [`new_countable_dense_enumeration`](../theories/AllardWeakMetric.v#L355), [`allard_weak_metric_value`](../theories/AllardWeakMetric.v#L415), [`allard_weak_metric_eq`](../theories/AllardWeakMetric.v#L554) | Formalised; see the divergences. |
| 2.7(1) | A bounded family of centred closed Euclidean balls splits into finitely many disjointed subfamilies covering A. | [`allard_2_7_1`](../theories/AllardBesicovitch.v#L42) | Formalised with the blueprint's explicit radius bound; the bound is necessary. |
| 2.7(2) | If U ⊆ R^n is open, lim μ_i = μ in U and liminf ν_i(U) < ∞, then μ_i(U ∖ A(i, p)) ≤ p^{-1} B(n) ν_i(U), and for μ almost all x ∈ U some positive integer p satisfies liminf_{i→∞} dist(x, spt(μ_i⌞A(i, p))) = 0. | [`allard_2_7_2`](../theories/AllardBesicovitchMeasures.v#L477), [`allard_2_7_2_estimate`](../theories/AllardBesicovitchMeasures.v#L186), [`allard_ratio_set`](../theories/AllardBesicovitchMeasures.v#L127), [`allard_weak_limit_in`](../theories/AllardBesicovitchMeasures.v#L135) | Formalised; see the divergences. |
| rem:2.7(2) | The case distinction r_x ≥ 2R replaces the missing radius bound of 2.7(1); the sets A(i, p) need not be measurable, and the estimates are estimates of outer measures. | [`allard_2_7_2_estimate`](../theories/AllardBesicovitchMeasures.v#L186) | Used in the proof of the estimate. |
| 2.8(1) | H^k on U is the Hausdorff measure of the metric space U; it is Borel regular and agrees with H^k over R^n on subsets of U. | [`allard_2_8_1_borel_regular`](../theories/AllardRectifiabilityPreliminaries.v#L72), [`allard_hausdorff_measure_preimage`](../theories/AllardRectifiabilityPreliminaries.v#L53) | Formalised. |
| 2.8(2) | The densities of a Borel regular measure on U, with the quotient μ(B(a, r))/(α(k) r^k). | [`allard_metric_ball_density_formula`](../theories/AllardRectifiabilityPreliminaries.v#L86) | Formalised. |
| 2.8(2)(a)–(c) | The upper and lower estimates μ(A) ≤ 2^k t H^k(A) and t H^k(A) ≤ μ(A), and the vanishing density of μ⌞A off A. | [`allard_2_8_2_a`](../theories/AllardRectifiabilityPreliminaries.v#L116), [`allard_2_8_2_b`](../theories/AllardRectifiabilityPreliminaries.v#L135), [`allard_2_8_2_c`](../theories/AllardRectifiabilityPreliminaries.v#L159) | Formalised. |
| 2.8(3) | Tan^k(μ, a) = ∩ {Tan(S, a) : S ⊆ U, Θ^k(μ⌞U∖S, a) = 0}. | [`allard_approximate_tangent_cone`](../theories/AllardRectifiabilityPreliminaries.v#L99) | Formalised. |
| rem:2.8(3) | Θ^k = 0 if and only if Θ^{*k} = 0; coincidence with Federer's Tan^k of 3.2.16; compact cones of zero density; monotonicity in μ. | [`allard_rem_2_8_3_tangent`](../theories/AllardApproximateTangentCones.v#L134), [`allard_tangent_cone_outside`](../theories/AllardApproximateTangentCones.v#L61), [`allard_rem_2_8_3_compact`](../theories/AllardApproximateTangentCones.v#L157), [`allard_rem_2_8_3_mono`](../theories/AllardApproximateTangentCones.v#L179) | Formalised; the first assertion is Federer's `metric_density_zero_iff_upper_zero`. |
| 2.8(4) | A ⊆ U is (H^k, k) rectifiable if H^k(A) < ∞ and there are T_i ∈ G(n, k) and maps F_i : im T_i → R^n of class 1 with T_i ∘ F_i the identity of im T_i and H^k(A ∖ ⋃ im F_i) = 0. | [`is_allard_rectifiable`](../theories/AllardRectifiabilityEquivalence.v#L81), [`allard_class_one_section`](../theories/AllardRectifiabilityEquivalence.v#L67) | Formalised for U = R^n; see the divergences. |
| new:rectifiable_equiv | Allard's (H^k, k) rectifiability is that of Federer 3.2.14. | [`new_rectifiable_equiv`](../theories/AllardRectifiabilityEquivalence.v#L380), [`allard_rectifiable_measure_rectifiable`](../theories/AllardRectifiabilityEquivalence.v#L162), [`measure_rectifiable_allard_rectifiable`](../theories/AllardRectifiabilityEquivalence.v#L337), [`class_one_section_family`](../theories/AllardClassOneSectionExtension.v#L599) | Formalised for U = R^n and k ≤ n; see the divergences. |
| 2.8(4)(a) | Θ^k(H^k⌞E, ·) is H^k almost equal to the characteristic function of E. | [`allard_2_8_4_a`](../theories/AllardRectifiabilityEquivalence.v#L464) | Formalised for U = R^n. |
| 2.8(4)(b) | Tan^k(H^k⌞E, ·) is an H^k⌞E measurable function with values in G(n, k). | [`allard_2_8_4_b`](../theories/AllardRectifiabilityEquivalence.v#L484) | Formalised for U = R^n; see the divergences. |
| 2.8(5) | If μ is a Radon measure with 0 < Θ^{*k}(μ, x) < ∞ and Tan^k(μ, x) ⊆ im T for some T ∈ G(n, k), for μ almost all x, then compact subsets of {a < Θ^{*k}(μ, ·) < b} are (H^k, k) rectifiable, {0 < Θ^{*k}(μ, ·) < ∞} is countably (H^k, k) rectifiable, and μ = H^k⌞Θ^k(μ, ·). | [`allard_2_8_5_a`](../theories/AllardRectifiabilityCriterion.v#L530), [`allard_2_8_5_b`](../theories/AllardRectifiabilityCriterion.v#L556), [`allard_2_8_5_c`](../theories/AllardRectifiabilityCriterion.v#L856) | Formalised for U = R^n and k ≤ n, with the corrected first conclusion of rem:2.8(5); see the divergences. |
| rem:2.8(5) | Allard's first conclusion, for compact subsets of {0 < Θ^{*k}(μ, ·) < ∞}, is false; a counterexample in R^2. | [`allard_2_8_5_a`](../theories/AllardRectifiabilityCriterion.v#L530) | The corrected statement is formalised; the counterexample is not. |

## 2.2: Hom(V, W) as an inner product space

Let V and W be finite dimensional inner product spaces; in the formal
statements V carries a basis `b` with `is_basis b`, and the inner products
are `B` and `C` with `is_inner_product B` and `is_inner_product C`. Federer's
inner product of Hom(V, W) (1.7.9) is `hom_inner hB hC hb`, its norm is
`hom_norm hB hC hb` and the operator norm is `hom_operator_norm hB hC hb`.
The theorem [`allard_2_2_hom_inner`](../theories/AllardHomInnerProduct.v#L118) identifies `hom_inner` with
f • g = trace(f^* ∘ g), and [`allard_2_2_norm_comparison`](../theories/AllardHomInnerProduct.v#L135) gives
‖f‖ ≤ \|f\| ≤ (dim V)^{1/2} ‖f‖, where dim V is the length of `b`.

The map ω · b of Allard 2.3(4) is [`rank_one_map`](../theories/AllardHomInnerProduct.v#L156): for `omega : Hom V R^o`
and `y : W`, `rank_one_map omega y` is [v ↦ ω(v) y]
([`rank_one_mapE`](../theories/AllardHomInnerProduct.v#L161)). The identity (ω · y) • A = ω(A^*(y)) is
[`rank_one_map_hom_inner`](../theories/AllardHomInnerProduct.v#L169).

The same file contains the auxiliary results
[`orthonormal_basis_exists_finite`](../theories/AllardHomInnerProduct.v#L70), [`orthonormal_expansion`](../theories/AllardHomInnerProduct.v#L84) and
[`trace_orthonormal`](../theories/AllardHomInnerProduct.v#L94); the last computes the trace in an orthonormal basis.

## 2.2(1) and 2.2(2)

The theorem [`allard_2_2_1`](../theories/AllardExteriorPowers.v#L32) states, for f ∈ Hom(V, V) and t ∈ R,

    det(1_V + t f) = Σ_{i=0}^{m} t^i trace(∧_i f),

where `m` is the length of the basis `e` of V, `det h2 he` is Federer's
determinant (1.3.4) and `exterior_trace h2 he f i` is trace(∧_i f) (1.4.5).

The theorem [`allard_2_2_2`](../theories/AllardExteriorPowers.v#L56) states that the adjoint of ∧_k f, for the
inner products of ∧_k V and ∧_k W of Federer 1.7.5, agrees at every point
with ∧_k(f^*).

## 2.3: orthogonal projectors and G(n, k)

For a finite dimensional inner product space V, the predicate
`is_orthogonal_projector hB hb k S` ([`is_orthogonal_projector`](../theories/AllardOrthogonalProjectors.v#L61)) states
S ∘ S = S, S^* = S and trace S = k. For an orthonormal family
u : {1, …, k} → V, the map [`frame_projector`](../theories/AllardOrthogonalProjectors.v#L68) is
[x ↦ Σ_i (x • u_i) u_i]. The theorem [`orthogonal_projector_frame`](../theories/AllardOrthogonalProjectors.v#L192) states
that S is an orthogonal projector of rank k if and only if S is the frame
projector of an orthonormal family of k vectors. The results
[`orthogonal_projector_symmetric`](../theories/AllardOrthogonalProjectors.v#L175) and [`orthogonal_projector_idempotent`](../theories/AllardOrthogonalProjectors.v#L181)
extract the pointwise identities, and [`frame_projector_image`](../theories/AllardOrthogonalProjectors.v#L237) identifies
the image.

### 2.3(1)–(5)

The section `Projector` of
[AllardOrthogonalProjectors.v](../theories/AllardOrthogonalProjectors.v)
fixes V, its inner product `B`, its basis `b` and an orthogonal projector
`S` of rank `k` (hypothesis `hS : is_orthogonal_projector hB hb k S`). The
five identities are

- [`allard_2_3_1`](../theories/AllardOrthogonalProjectors.v#L254): `B (S x) (S y) = B (S x) y`;
- [`allard_2_3_2`](../theories/AllardOrthogonalProjectors.v#L261): `inner_norm hB (S x) ^+ 2 = B (S x) x`;
- [`allard_2_3_3`](../theories/AllardOrthogonalProjectors.v#L268): `hom_inner hB hB hb ident S = k%:R /\ hom_norm hB hB hb S ^+ 2 = k%:R`;
- [`allard_2_3_4`](../theories/AllardOrthogonalProjectors.v#L285): `hom_inner hB hB hb (rank_one_map omega v) S = omega (S v)`;
- [`allard_2_3_5`](../theories/AllardOrthogonalProjectors.v#L296): `hom_inner hB hB hb f S = hom_inner hB hB hb (adj f) S /\ hom_inner hB hB hb f S = tr (hom_comp f S)`.

Outside the section each takes the arguments `hB hb hS` followed by the
points; for S ∈ G(n, k) use `hS = projection_grassmannP S`.

### G(n, k)

Write `HE` for Hom(R^n, R^n) with the metric of its inner product,
`inner_metric_space (hom_inner_productP hBn hBn hbn)`, where `hBn` is
`euclidean_inner_productP R n` and `hbn` is `coordinate_basisP R n`. Then

    orthogonal_projectors R n k : set HE
    projection_grassmann R n k : metricType R

where [`orthogonal_projectors`](../theories/AllardGrassmann.v#L66) is the set of orthogonal projectors of rank
k and [`projection_grassmann`](../theories/AllardGrassmann.v#L71) is this set as a metric subspace of `HE`.
A member `S : projection_grassmann R n k` has the underlying map
`set_val S : Hom (R_n R n) (R_n R n)`, and `projection_grassmannP S` proves
`is_orthogonal_projector hBn hbn k (set_val S)`. Conversely
[`projection_grassmann_of`](../theories/AllardGrassmann.v#L82) packs a proof of that predicate into a member;
[`projection_grassmann_ofE`](../theories/AllardGrassmann.v#L87) computes its value and
[`projection_grassmann_ext`](../theories/AllardGrassmann.v#L93) is extensionality. The distance is
\|S − T\| ([`projection_grassmann_distanceE`](../theories/AllardGrassmann.v#L107)).

The set is closed ([`orthogonal_projectors_closed`](../theories/AllardGrassmann.v#L159)), bounded
([`orthogonal_projectors_bounded`](../theories/AllardGrassmann.v#L199)) and compact
([`orthogonal_projectors_compact`](../theories/AllardGrassmann.v#L212)); hence G(n, k) is compact
([`projection_grassmann_compact`](../theories/AllardGrassmann.v#L220)), Hausdorff
([`projection_grassmann_hausdorff`](../theories/AllardGrassmann.v#L226)), locally compact
([`projection_grassmann_locally_compact`](../theories/AllardGrassmann.v#L232)), complete
([`projection_grassmann_complete`](../theories/AllardGrassmann.v#L237)) and separable
([`projection_grassmann_separable`](../theories/AllardGrassmann.v#L243)). The continuity of
[S ↦ S • T] is [`hom_inner_continuous`](../theories/AllardGrassmann.v#L125).

### Correspondence with Federer's G(n, k)

Federer's G(n, k) of 1.6.2, with the topology of 2.7.16, is
`euclidean_grassmann_space R n k`. The map [`subspace_projector`](../theories/AllardGrassmannSubspaces.v#L172) sends a
subspace W to its orthogonal projection `grassmann_projection W`
([`grassmann_projection_orthogonal_projector`](../theories/AllardGrassmannSubspaces.v#L79)), and
[`projector_subspace`](../theories/AllardGrassmannSubspaces.v#L185) sends S to its image
([`orthogonal_projector_image`](../theories/AllardGrassmannSubspaces.v#L118)). The theorem
[`allard_2_3_identification`](../theories/AllardGrassmannSubspaces.v#L241) states that the two maps are mutually inverse
and continuous.

### G_k(R^n)

The space [`grassmann_bundle`](../theories/AllardGrassmann.v#L254) is `grassmann_bundle R n k : metricType R`,
the product R^n × G(n, k) with the distance
max{\|x − y\|, \|S − T\|} ([`grassmann_bundle_distanceE`](../theories/AllardGrassmann.v#L260)). It is locally
compact ([`grassmann_bundle_locally_compact`](../theories/AllardGrassmann.v#L267)) and separable
([`grassmann_bundle_separable`](../theories/AllardGrassmann.v#L276)). Its members are pairs `(x, S)` with
`x : R_n R n` and `S : projection_grassmann R n k`.

## 2.4 and 2.4(1)

Let L ∈ Hom(R^n, R^p) and let u : {1, …, k} → R^n be orthonormal. The
theorem [`allard_2_4`](../theories/AllardJacobians.v#L227) states

    J_k(L ∘ S) = |L(u_1) ∧ ⋯ ∧ L(u_k)|,

where S is the frame projector of u, J_k is Federer's
`euclidean_linear_jacobian k` (the norm ‖∧_k(L ∘ S)‖ of 3.2.1) and the right
side is the norm of `e_lambda (fun i => L (u i)) (ord_tuple k)` in ∧_k R^p.
The theorem [`allard_2_4_gram`](../theories/AllardJacobians.v#L243) expands the square as
Σ_σ sign(σ) Π_i L(u_{σ(i)}) • L(u_i).

The theorem [`allard_2_4_1`](../theories/AllardJacobians.v#L280) reads

```coq
Theorem allard_2_4_1 (f : Hom Rn Rn) (S : projection_grassmann R n k) :
  has_real_curve_derivative
    (fun t => euclidean_linear_jacobian k
      (hom_comp (hom_of_linear (linear_id Rn) + t *: f) (set_val S : Hom Rn Rn))) 0
    (hom_inner hBn hBn hbn f (set_val S)).
```

that is, the derivative of [t ↦ ‖∧_k((1 + t f) ∘ S)‖] at 0 is f • S.
The curve lemmas [`real_curve_derivative_sum`](../theories/AllardJacobians.v#L59),
[`real_curve_derivative_prod_two_zero`](../theories/AllardJacobians.v#L114) and
[`real_curve_derivative_quadratic`](../theories/AllardJacobians.v#L136) support the proof.

## new:projection_formula

Let L ∈ Hom(R^n, R^p) and S ∈ Hom(R^n, R^n) with S ∘ S = S and S^* = S.
The operator [`projection_formula_operator`](../theories/AllardProjectionFormula.v#L52) is

    A = S ∘ L^* ∘ L ∘ S + 1_{R^n} − S,

with L^* = `euclidean_rectangular_adjoint L`. The theorem
[`projection_formula_operator_injective`](../theories/AllardProjectionFormula.v#L119) states that A is injective if and
only if L(x) = 0 and S(x) = x imply x = 0. Given `hA : injective A`,
[`projection_formula_inverse`](../theories/AllardProjectionFormula.v#L150) is A^{-1}, the inverse in Federer's linear
group of R^n, and [`projection_formula_map`](../theories/AllardProjectionFormula.v#L155) is

    P = L ∘ S ∘ A^{-1} ∘ L^* ∈ Hom(R^p, R^p).

The map P is symmetric ([`projection_formula_map_symmetric`](../theories/AllardProjectionFormula.v#L208)), idempotent
([`projection_formula_map_idempotent`](../theories/AllardProjectionFormula.v#L227)) and has image L[im S]
([`projection_formula_map_image`](../theories/AllardProjectionFormula.v#L232)). If S is an orthogonal projector of rank
k, then [`projection_formula_jacobian`](../theories/AllardProjectionFormula.v#L281) states that L | im S is injective if
and only if J_k(L ∘ S) > 0, and [`projection_formula_orthogonal_projector`](../theories/AllardProjectionFormula.v#L320)
states that P is an orthogonal projector of rank k on R^p.

The continuity part is in
[AllardProjectionContinuity.v](../theories/AllardProjectionContinuity.v).
The set [`projection_formula_domain`](../theories/AllardProjectionContinuity.v#L150), written
`projection_formula_domain R n p`, is the set of (L, S) ∈ Hom(R^n, R^p) ×
Hom(R^n, R^n) for which A is injective. It is open
([`projection_formula_domain_open`](../theories/AllardProjectionContinuity.v#L182)), and for S ∈ G(n, k) the theorem
[`projection_formula_domainE`](../theories/AllardProjectionContinuity.v#L156) states that (L, S) belongs to it if and only
if J_k(L ∘ S) > 0. The map [`projection_formula_on`](../theories/AllardProjectionContinuity.v#L196) sends a point of the
domain, with the relative topology, to P; it is continuous
([`projection_formula_continuous`](../theories/AllardProjectionContinuity.v#L209)), and its value lies in G(p, k) whenever
S ∈ G(n, k) ([`projection_formula_onP`](../theories/AllardProjectionContinuity.v#L201)). The set
{(L, S) ∈ Hom(R^n, R^p) × G(n, k) : J_k(L ∘ S) > 0} is open
([`projection_formula_grassmann_open`](../theories/AllardProjectionContinuity.v#L259)). The continuity of [(L, S) ↦ P] on
this open subset of Hom(R^n, R^p) × G(n, k) is not stated as a separate
theorem. Since G(n, k) carries the relative topology of Hom(R^n, R^n), it
follows by composing the continuous inclusion of that subset into the domain
with [`projection_formula_on`](../theories/AllardProjectionContinuity.v#L196).

## new:charts: the tangent projector

[AllardProjectionSmooth.v](../theories/AllardProjectionSmooth.v) proves the smoothness assertion of
new:charts. Let X be a finite dimensional normed real vector space, A ⊆ X,
L : X → Hom(R^n, R^p) and S : X → Hom(R^n, R^n), and suppose that
A(L(x), S(x)) is injective for x ∈ X. The map
[`allard_projection_formula_map`](../theories/AllardProjectionSmooth.v#L84) is [x ↦ P(L(x), S(x))]. If L and
S are of class k on A, then so is this map
([`projection_formula_norm_class`](../theories/AllardProjectionSmooth.v#L111)); if they are of class ∞, so is
the map ([`projection_formula_norm_class_all_orders`](../theories/AllardProjectionSmooth.v#L290)). The operator
A(L(x), S(x)) is built from L(x), S(x) and L(x)^* by composition, addition
and subtraction. Its inverse is the inversion of the Banach algebra of
continuous operators of R^n, which is of class ∞ by Federer 3.1.11, p. 220,
transported to Hom(R^n, R^n) with the operator norm along the isometry of
the two spaces. The Hilbert and operator norms of Hom(R^n, R^n) are
equivalent ([`euclidean_operator_inner_norm_class`](../theories/AllardProjectionSmooth.v#L41)).

By [`smooth_euclidean_raw_differential`](../theories/AllardProjectionSmooth.v#L316), a map f : R^m → R^n of
class ∞ on A has a field Df : R^m → Hom(R^m, R^n) of class ∞ on A whose
values at the points of A are the differentials of f.

Let (W, ψ, φ) be a chart of M at a. The theorem
[`allard_chart_tangent_projector_smooth`](../theories/AllardProjectionSmooth.v#L378) gives the differential
field Dφ of φ and a map P : R^n → Hom(R^n, R^n) of class ∞ on R^n such that,
for x ∈ W ∩ M and L(x) = Dφ(ψ(x)), the map P(x) is an orthogonal projector of
rank m with image Tan(M,x), and

    P(x) = L(x) ∘ Q ∘ L(x)^*

for a two-sided inverse Q of L(x)^* ∘ L(x). The map P is
[x ↦ P(L(x), 1)] of new:projection_formula, since A(L, 1) = L^* ∘ L.

On a class-two submanifold, the same projection formula gives a
class-one tangent projector. In a straightening chart, the differential
of the inverse chart sends the fixed model plane to the actual tangent
plane. Apply the projection formula to this differential and the fixed
model projector. The resulting local field agrees with the canonical
projector by uniqueness of the orthogonal projection. The perpendicular
projector is the identity minus the tangent projector. These finite-class
fields supply the projector setup in MK2 Remark 4.1.
[AllardFiniteTangentProjector.v](../theories/AllardFiniteTangentProjector.v) ·
[AllardFiniteTangentProjectorClass.v](../theories/AllardFiniteTangentProjectorClass.v)

## 2.6(2): the weak topology and 2.6(2)(a)–(d)

[AllardWeakTopology.v](../theories/AllardWeakTopology.v) and
[AllardWeakConvergence.v](../theories/AllardWeakConvergence.v) work on a
topological space X; from 2.6(2)(a) on, X is a locally compact metric space
with a countable dense subset D, the setting of 2.6(2). For a function μ on
the subsets of X and f ∈ K(X), the number μ(f) ([`radon_value`](../theories/AllardWeakTopology.v#L44)) is the
integral of f with respect to μ (Federer 2.4.2) if this integral is a real
number, and 0 otherwise. For a Radon measure μ the integral of every
f ∈ K(X) is real (Federer 2.5.13).

The weak topology is the initial topology of the map
[μ ↦ (μ(f))_{f ∈ K(X)}] into the product R^{K(X)} ([`allard_weak_map`](../theories/AllardWeakTopology.v#L220),
[`allard_weak_space`](../theories/AllardWeakTopology.v#L228)). This map is the composite of
[μ ↦ [f ↦ μ(f)]] with the coordinates that define the topology of Federer
2.5.19, so the last assertion of rem:2.6(2) holds by construction. The
theorem [`allard_2_6_2_weak_topology`](../theories/AllardWeakTopology.v#L286) states Allard's definition: a set
U is open if and only if each μ ∈ U lies in a finite intersection, contained
in U, of sets {ν : a < ν(f) < b} with a, b ∈ R and f ∈ K(X)
([`allard_weak_strip`](../theories/AllardWeakTopology.v#L232)).

For locally compact Hausdorff X, [`radon_value_unique`](../theories/AllardWeakTopology.v#L145) and
[`radon_value_representation`](../theories/AllardWeakTopology.v#L159) show that [μ ↦ [f ↦ μ(f)]] is injective
on the Radon measures of Federer 2.2.5 and maps them onto the functionals on
K(X) that are additive, homogeneous and nonnegative on nonnegative
functions (Federer 2.5.13 and 2.5.14). The theorems
[`allard_radon_value_unique`](../theories/AllardWeakTopology.v#L565), [`allard_radon_value_representation`](../theories/AllardWeakTopology.v#L578)
and [`allard_radon_open_supremum`](../theories/AllardWeakTopology.v#L593) restate them for Allard's Radon
measures, with the formula

    μ(V) = sup {μ(f) : f ∈ K(X), 0 ≤ f ≤ 1, spt f ⊆ V}    for open V.

The proof of [`allard_2_6_2_a`](../theories/AllardWeakTopology.v#L421) follows the blueprint. For f ∈ K(X) with
f ≥ 0, N(f) = sup im f · (B(G_1) + ⋯ + B(G_p)) for a finite subcover
G_1, …, G_p of spt f. Federer's compactness theorem 2.5.19
(`daniell_variation_bounded_compact`) gives a compact set of Daniell
integrals. The set of (a) is the image of its closed subset of functionals
that are nonnegative on nonnegative functions and bounded by B(G) on the test
functions of G ∈ 𝒢. A set whose image is compact is compact in an initial
topology ([`initial_topology_compact`](../theories/AllardWeakTopology.v#L190)). The theorem
[`allard_2_6_2_b`](../theories/AllardWeakTopology.v#L254) restates the definition for sequences; for filters it
is [`allard_weak_cvg`](../theories/AllardWeakTopology.v#L238).

In [`allard_2_6_2_c`](../theories/AllardWeakConvergence.v#L366) the lower and upper limits are mathcomp's
`limn_einf` and `limn_esup` of sequences of extended real numbers;
[`limn_einf_ge`](../theories/AllardExtendedLimits.v#L80) and [`limn_esup_le`](../theories/AllardExtendedLimits.v#L92) characterise them through
eventual bounds. The forward implication follows the blueprint. For the
reverse implication the blueprint applies Fubini's theorem and Fatou's
lemma; [`allard_weak_cvg_nonnegative`](../theories/AllardWeakConvergence.v#L199) uses finitely many layers instead.
Let f ∈ K(X), 0 ≤ f ≤ M, m a positive integer and h = M/m. The layers

    g_j = inf {f − inf {f, j h}, h}    for j = 0, 1, 2, …

([`allard_layer`](../theories/AllardWeakConvergence.v#L31)) belong to K(X), satisfy 0 ≤ g_j ≤ h, g_j = h on
{f ≥ (j + 1) h} and g_j = 0 on {f ≤ j h}, and

    f = g_0 + ⋯ + g_{m−1} = g_0 + ⋯ + g_m

([`allard_layer_sum`](../theories/AllardWeakConvergence.v#L72)). The sets {f > t} are open, and the sets
{f ≥ t} with t > 0 are compact. Comparison of g_j with these sets
([`radon_value_le_measure`](../theories/AllardWeakTopology.v#L338), [`radon_value_ge_measure`](../theories/AllardWeakTopology.v#L364)) gives, for every
ε > 0 and every j, the inequalities

    μ_i(g_j) > μ(g_{j+1}) − ε,    μ_i(g_{j+1}) < μ(g_j) + ε

for all large i, together with μ(g_0) ≤ h μ(spt f) and
μ_i(g_0) < h (μ(spt f) + 1) for all large i. Summation over j < m yields

    μ(f) − h μ(spt f) − m ε ≤ μ_i(f) < μ(f) + h (μ(spt f) + 1) + m ε

for all large i, and m is chosen with h (μ(spt f) + 1) small. A general
f ∈ K(X) is the difference of sup {f, 0} and sup {−f, 0}.

In [`allard_2_6_2_d`](../theories/AllardWeakConvergence.v#L476), Bdry A = Clos A ∖ Int A, and the limit is taken in
the extended real numbers ([`ereal_cvg_eventual_bounds`](../theories/AllardExtendedLimits.v#L146)). The proof is
that of the blueprint: μ(Int A) = μ(A) = μ(Clos A) < ∞, and (c) applies to
the open set Int A and the compact set Clos A.

## new:countable_dense, 2.6(3) and new:weak_metric

In these items X is a locally compact metric space with a countable dense
subset Q, as in 2.6(2).

The proof of [`new_countable_dense`](../theories/AllardCountableDense.v#L490) replaces the quotients of the
blueprint by maxima of tents. For c ∈ X and r > 0 the tent
([`allard_tent`](../theories/AllardCountableDense.v#L115)) is

    τ_{c,r}(x) = inf {1, sup {0, 2 − |x − c|/r}}    for x ∈ X;

it equals 1 on B(c, r) and vanishes off U(c, 2 r). With an enumeration
u_0, u_1, … of Q, radii r_n = (n + 1)^{-1} and a finite list s of pairs
(k, m) for which the closed balls B(u_k, 2 r_n) are compact, the tent sums
([`allard_tent_sum`](../theories/AllardCountableDense.v#L285)) are

    F_{N,n,s}(x) = sup ({0} ∪ {m (N + 1)^{-1} τ_{u_k, r_n}(x) : (k, m) ∈ s}).

Uniform continuity of f ∈ K(X) with f ≥ 0, a Lebesgue number of a cover of
spt f by compact balls and a finite subcover give F_{N,n,s} with
0 ≤ f − F_{N,n,s} ≤ 3 (N + 1)^{-1}
([`allard_tent_sum_approx`](../theories/AllardCountableDense.v#L384)); the support of F_{N,n,s} is compact.
The functions l_j are the tent sums with N = 0 that equal 1 on a compact set
([`allard_tent_cutoff`](../theories/AllardCountableDense.v#L448)), and D consists of the differences of
two tent sums; the empty tent sum is 0, so each l_j belongs to D. For
f ∈ K(X) one approximates sup {f, 0} and sup {−f, 0} from below with
N = 3 i − 1, so that 3 (N + 1)^{-1} = i^{-1}, and chooses l_j equal to 1 on
spt f. Off spt f both approximants vanish, since they lie between 0 and
sup {±f, 0}.

In [`allard_2_6_3`](../theories/AllardMeasureDerivative.v#L376) the family is a function [r ↦ μ_r] from R to Allard's
Radon measures on X with μ_r(A) ≤ μ_s(A) for A ⊆ X and r < s. Monotonicity
of the family gives μ_r(f) ≤ μ_s(f) for 0 ≤ f ∈ K(X)
([`radon_value_measure_mono`](../theories/AllardMeasureDerivative.v#L65), by the layers of 2.6(2)(c)), hence

    |Δ_h(f) − Δ_h(g_i)| ≤ i^{-1} Δ_h(l_j),
    Δ_h(g) = h^{-1} (μ_{r+h}(g) − μ_r(g))    for 0 ≠ h ∈ R.

Federer 2.9.19 (`monotone_real_derivative_exists_ae`) gives the derivative
of [r ↦ μ_r(g)] for g ∈ D at L^1 almost all r
([`allard_family_ae`](../theories/AllardMeasureDerivative.v#L203)), and D is countable. At such r let a_i and λ be the
limits of Δ_h(g_i) and Δ_h(l_j) as h → 0. The limit of Δ_h(f) is

    inf {a_i + i^{-1} λ : i = 1, 2, …}

([`allard_derivative_exists`](../theories/AllardMeasureDerivative.v#L301)); the limits form a linear functional on K(X),
nonnegative on nonnegative functions, and rem:2.6(2) gives the Radon
measure μ'(r).

The metric ϱ of new:weak_metric ([`allard_weak_metric`](../theories/AllardWeakMetric.v#L128)) is the supremum
of the partial sums

    s_n(μ, ν) = Σ_{i=1}^{n} 2^{-i} inf {1, |μ(d_i) − ν(d_i)|},

which is the sum of the series. The estimates s_m ≤ s_n + 2^{-n} and
2^{-i} inf {1, |μ(d_i) − ν(d_i)|} ≤ ϱ(μ, ν) give the two inclusions of
neighbourhoods. A ϱ-ball about μ contains the weak neighbourhood
{ν : |ν(d_i) − μ(d_i)| < ε/4 for i ≤ n} with 2^{-n} < ε/2
([`allard_weak_metric_nbhs`](../theories/AllardWeakMetric.v#L478)). Conversely, for a Radon measure μ, f ∈ K(X) and
j, g_i as in new:countable_dense,

    |ν(f) − μ(f)| ≤ i^{-1} (μ(l_j) + ν(l_j)) + |ν(g_i) − μ(g_i)|,

and l_j, g_i ∈ D; hence ν(f) is close to μ(f) whenever ϱ(μ, ν) is small
([`allard_weak_metric_value`](../theories/AllardWeakMetric.v#L415)). With 2.6(2) this shows that every weak
neighbourhood of μ contains the Radon measures of a ϱ-ball
([`allard_weak_metric_ball`](../theories/AllardWeakMetric.v#L512)), and that ϱ(μ, ν) = 0 implies μ = ν
([`allard_weak_metric_eq`](../theories/AllardWeakMetric.v#L554)). Both inclusions hold on all Radon measures, not
only on M. The theorem [`new_weak_metric`](../theories/AllardWeakMetric.v#L573) states, for the set M of
2.6(2)(a), the metric axioms on M, the agreement of the neighbourhoods
of each μ ∈ M relative to M, and the existence, for every sequence in M, of a
strictly increasing φ and μ ∈ M with lim_{k→∞} μ_{φ(k)} = μ weakly. The
last assertion uses the compactness of M (2.6(2)(a)): a cluster point μ ∈ M
of the sequence has members of the sequence with arbitrarily large index in
every ϱ-ball about μ. The theorem [`new_countable_dense_enumeration`](../theories/AllardWeakMetric.v#L355)
supplies the enumeration D = {d_1, d_2, …}.

The sequential result of 2.6(2)(a) applies to varifolds with uniformly
bounded total mass over an open domain U. It uses the singleton open cover
of the locally compact Grassmann bundle over U. Applying 2.6(2)(c) to the
inverse images under the base projection gives the lower bound on open
sets and the upper bound on compact subsets of U for the weights.
[AllardLocalWeakSelection.v](../theories/AllardLocalWeakSelection.v),
[AllardLocalWeightWeakBounds.v](../theories/AllardLocalWeightWeakBounds.v)

## 2.7(2)

The proof is also exposed with its open-set lower-bound premise. This
is the consequence of weak convergence used on the restricted weights
in 5.4. [AllardBesicovitchMeasures.v](../theories/AllardBesicovitchMeasures.v)

[AllardBesicovitchMeasures.v](../theories/AllardBesicovitchMeasures.v) states 2.7(2) for measures over R^n,
as in the varifold setting of sections 2 and 3. The limit μ and the
measures μ_i are Radon measures over R^n, and the ν_i are Borel regular
measures over R^n. A Radon measure ν on U gives the Borel regular measure
[A ↦ ν(A ∩ U)] over R^n, so the hypothesis on the ν_i covers Allard's. The
convergence lim μ_i = μ in U ([`allard_weak_limit_in`](../theories/AllardBesicovitchMeasures.v#L135)) means
μ_i(f) → μ(f) for every f ∈ K(R^n) with spt f ⊆ U. The ball B(x, r) is
closed, and dist(x, R^n ∖ U) is the extended real distance of Federer
2.3.2(8), which is ∞ if U = R^n. The set A(i, p) is
[`allard_ratio_set`](../theories/AllardBesicovitchMeasures.v#L127) for μ_i and ν_i, and spt(μ_i⌞A(i, p))
is Federer's support of the restricted measure, a closed subset of R^n.

The estimate (1) ([`allard_2_7_2_estimate`](../theories/AllardBesicovitchMeasures.v#L186)) holds for every pair
of Borel regular measures μ, ν over R^n, with the integer B(n) of 2.7(1).
For x ∈ U ∖ A(p) a radius r_x is chosen with B(x, r_x) ⊆ U and
ν(B(x, r_x)) > p μ(B(x, r_x)). The sets Z_k = (U ∖ A(p)) ∩ B(0, k) increase
to U ∖ A(p), and continuity from below of the regular measure μ (Federer
2.1.5(1)) reduces the estimate to Z_k. If r_x ≥ 2k for some x ∈ Z_k, then
Z_k ⊆ B(x, r_x). Otherwise 2.7(1), with the radius bound 2k + 1, gives B(n)
disjointed subfamilies of {B(x, r_x) : x ∈ Z_k} covering Z_k, each
countable by Federer 2.8.15. Then μ(Z_k) is at most the sum of μ(C) over
the members C of these families, and the disjointness of the balls in U
bounds each family's share by p^{-1} ν(U).

For the theorem [`allard_2_7_2`](../theories/AllardBesicovitchMeasures.v#L477) let B(i, p) be the interior
of ∩_{j ≥ i} (U ∖ spt(μ_j⌞A(j, p))). Since R^n has a countable base,
(μ_i⌞A(i, p))(R^n ∖ spt(μ_i⌞A(i, p))) = 0
([`allard_support_complement_null`](../theories/AllardBesicovitchMeasures.v#L333)), hence
μ_i(B(i, p)) ≤ μ_i(U ∖ A(i, p)). The lower semicontinuity of 2.6(2)(a)(c)
is used in the form: if G ⊆ U is open and c < μ(G), then c < μ_i(G) for
all large i ([`allard_weak_limit_in_open`](../theories/AllardBesicovitchMeasures.v#L295)); its proof is that
of 2.6(2)(c) with test functions supported in G. With
L = liminf_{i→∞} ν_i(U), this gives μ(B(i, p)) ≤ p^{-1} B(n) L, then
μ(∪_i B(i, p)) ≤ p^{-1} B(n) L, and μ(E) = 0 for
E = ∩_{p ≥ 1} ∪_i B(i, p), because L < ∞. A point x ∈ U ∖ E lies outside
∪_i B(i, p) for some p; then for every ε > 0 and every i some j ≥ i and
some point of spt(μ_j⌞A(j, p)) at distance less than ε from x exist, and
liminf_{i→∞} dist(x, spt(μ_i⌞A(i, p))) = 0
([`limn_einf_le_frequently`](../theories/AllardBesicovitchMeasures.v#L74)). The theorem states the
conclusion as μ(U ∩ {x : no positive integer p satisfies
liminf_{i→∞} dist(x, spt(μ_i⌞A(i, p))) = 0}) = 0.

## 2.8(1)–(3)

[AllardRectifiabilityPreliminaries.v](../theories/AllardRectifiabilityPreliminaries.v) treats a measure on an open set
U ⊆ R^n as a function on the subsets of the metric space U (`metric_subset
U`); the measure is not extended to R^n. Thus H^k on U is the Hausdorff
measure of Federer 2.10.2 over the metric space U, whose covering sets are
subsets of U, as in Allard 2.8(1). It is a Borel regular measure on U
([`allard_2_8_1_borel_regular`](../theories/AllardRectifiabilityPreliminaries.v#L72)), and for A ⊆ U it agrees with the
Hausdorff measure of A over R^n
([`allard_hausdorff_measure_preimage`](../theories/AllardRectifiabilityPreliminaries.v#L53)).

The densities Θ_*^k(μ, a), Θ^{*k}(μ, a) and Θ^k(μ, a) of 2.8(2) are
Federer's `lower_metric_density`, `upper_metric_density` and
`metric_density` of 2.10.19 over U, with the quotient

    μ(B(a, r)) / (α(k) r^k)

([`allard_metric_ball_density_formula`](../theories/AllardRectifiabilityPreliminaries.v#L86)); here α(k) is Federer's
`euclidean_unit_ball_volume R k`, the Lebesgue measure of the unit ball of
R^k. The density Θ^k(μ, a) is a partial function, defined where the upper
and lower densities agree.

Let μ be a Borel regular measure on U, A ⊆ U and 0 < t < ∞. The theorems
[`allard_2_8_2_a`](../theories/AllardRectifiabilityPreliminaries.v#L116), [`allard_2_8_2_b`](../theories/AllardRectifiabilityPreliminaries.v#L135) and
[`allard_2_8_2_c`](../theories/AllardRectifiabilityPreliminaries.v#L159) state 2.8(2)(a)–(c):

- if Θ^{*k}(μ, x) < t for x ∈ A, then μ(A) ≤ 2^k t H^k(A);
- if μ(U) < ∞ and Θ^{*k}(μ, x) > t for x ∈ A, then t H^k(A) ≤ μ(A);
- if A is μ measurable and μ(A) < ∞, then Θ^k(μ⌞A, x) = 0 for H^k almost
  all x ∈ U ∖ A.

They follow from Federer 2.10.19(1), (3) and (4). In (b), Federer's
`finite_upper_density_hausdorff_bound` supplies the Borel hull and open
approximation of the blueprint's proof; in (c), the conclusion for the
spherical measure passes to H^k because H^k ≤ S^k (Federer 2.10.6).

The cone [`allard_approximate_tangent_cone`](../theories/AllardRectifiabilityPreliminaries.v#L99) is Tan^k(μ, a) of
2.8(3):

    Tan^k(μ, a) = ∩ {Tan(S, a) : S ⊆ U, Θ^k(μ⌞U∖S, a) = 0},

with Tan(S, a) the tangent cone of Federer 3.1.21 in R^n and the density
taken over U.

## 2.8(4)

[AllardRectifiabilityEquivalence.v](../theories/AllardRectifiabilityEquivalence.v) states 2.8(4) for U = R^n. A
pair (T, F) consists of T ∈ G(n, k) and a map F : im T → R^n of class 1
on the whole of im T with T(F(z)) = z for z ∈ im T
([`allard_class_one_section`](../theories/AllardRectifiabilityEquivalence.v#L67)); im T carries the restricted inner
product. A set E is (H^k, k) rectifiable in Allard's sense
([`is_allard_rectifiable`](../theories/AllardRectifiabilityEquivalence.v#L81)) if H^k(E) < ∞ and there are pairs
(T_i, F_i), i ∈ N, with H^k(E ∖ ⋃_i im F_i) = 0.

The theorem [`new_rectifiable_equiv`](../theories/AllardRectifiabilityEquivalence.v#L380) proves blueprint
new:rectifiable_equiv for k ≤ n: E is (H^k, k) rectifiable in Allard's
sense if and only if it is (H^k, k) rectifiable in the sense of Federer
3.2.14. For the first implication,
[`allard_section_image_countably_rectifiable`](../theories/AllardRectifiabilityEquivalence.v#L101) composes F with an
orthogonal map of R^k onto im T and covers the image by countably many
Lipschitz images of subsets of R^k; [`allard_rectifiable_measure_rectifiable`](../theories/AllardRectifiabilityEquivalence.v#L162)
concludes. For the second, Federer 3.2.29 puts H^k almost all of E into
countably many k dimensional submanifolds of class 1. Each point of such a
submanifold B has an orthogonal graph chart (Federer 3.1.19(5)): an open
set T, the orthogonal projection p of R^n onto R^k with orthogonal adjoint
j, and a map g of class 1 on p[T] which inverts p on B ∩ T.

[AllardClassOneSectionExtension.v](../theories/AllardClassOneSectionExtension.v) turns a chart into sections. The
map j ∘ p is a member of G(n, k) ([`graph_section_plane`](../theories/AllardClassOneSectionExtension.v#L108)). For c ∈ R^k
and r > 0 with B(c, 2r) ⊆ p[T], a cutoff χ of class ∞ with support in
U(c, 2r) and χ = 1 near B(c, r) gives

    F(z) = z + χ(p(z)) (g(p(z)) − z)    for z ∈ im(j ∘ p)

([`graph_section_extension`](../theories/AllardClassOneSectionExtension.v#L196)). The map F is of class 1 on im(j ∘ p)
([`graph_section_extension_class_one`](../theories/AllardClassOneSectionExtension.v#L250)), (j ∘ p)(F(z)) = z
([`graph_section_extension_identity`](../theories/AllardClassOneSectionExtension.v#L309)), and F(j(u)) = g(u) for
u ∈ U(c, r) ([`graph_selected_section_on_small_ball`](../theories/AllardClassOneSectionExtension.v#L521)). Countably many
such balls cover p[T] ([`countable_graph_ball_cover`](../theories/AllardClassOneSectionExtension.v#L559)), so countably
many sections cover B ∩ T ([`class_one_section_family`](../theories/AllardClassOneSectionExtension.v#L599)), and countably
many charts cover B ([`submanifold_allard_sections`](../theories/AllardRectifiabilityEquivalence.v#L272)). The theorem
[`measure_rectifiable_allard_rectifiable`](../theories/AllardRectifiabilityEquivalence.v#L337) enumerates all these
sections together with the inclusion of im T_0 for a fixed T_0 ∈ G(n, k)
([`allard_inclusion_section`](../theories/AllardRectifiabilityEquivalence.v#L183)); the hypothesis k ≤ n makes G(n, k)
nonempty.

Let E be H^k measurable and (H^k, k) rectifiable in Allard's sense. The
theorem [`allard_2_8_4_a`](../theories/AllardRectifiabilityEquivalence.v#L464) states that Θ^k(H^k⌞E, x) exists and equals
1 for x ∈ E and 0 for x ∉ E, for H^k almost all x ∈ R^n. The theorem
[`allard_2_8_4_b`](../theories/AllardRectifiabilityEquivalence.v#L484) states that Tan^k(H^k⌞E, x) ∈ G(n, k) for H^k almost
all x ∈ E and that [x ↦ Tan^k(H^k⌞E, x)] is H^k⌞E measurable. Both pass to
Federer's rectifiability by the first implication and apply the results of
[docs/section3.md](section3.md) on locally rectifiable sets.

## rem:2.8(3)

[AllardApproximateTangentCones.v](../theories/AllardApproximateTangentCones.v) proves the remark. Let μ be a measure
on U ⊆ R^n, a function on the subsets of the metric space U, and let μ' be
its image under the inclusion of U in R^n (Federer 2.1.2), a measure over
R^n vanishing on R^n ∖ U. The closed balls of U are the traces on U of the
closed balls of R^n. Hence the densities of μ⌞(U ∩ T) over U and of μ'⌞T
over R^n agree at every radius
([`allard_restricted_density_transfer`](../theories/AllardApproximateTangentCones.v#L118)), and Tan^k(μ, a) of 2.8(3)
equals Federer's Tan^k(μ', a) of 3.2.16 for a ∈ U
([`allard_rem_2_8_3_tangent`](../theories/AllardApproximateTangentCones.v#L134)). This proof needs neither the openness of U
nor the identity Tan(S, a) = Tan(S ∪ (R^n ∖ U), a), which is proved
separately for open U ([`allard_tangent_cone_outside`](../theories/AllardApproximateTangentCones.v#L61)). Federer 3.2.16
then gives Θ^{*k}(μ⌞{a + t v : 0 < t < ∞, v ∈ C}, a) = 0 for every compact
subset C of R^n ∖ Tan^k(μ, a) ([`allard_rem_2_8_3_compact`](../theories/AllardApproximateTangentCones.v#L157)). If μ ≤ ν,
then Tan^k(μ, a) ⊆ Tan^k(ν, a) ([`allard_rem_2_8_3_mono`](../theories/AllardApproximateTangentCones.v#L179)). The
equivalence of Θ^k(ν, a) = 0 and Θ^{*k}(ν, a) = 0 is Federer's
`metric_density_zero_iff_upper_zero`.

## 2.8(5)

[AllardRectifiabilityCriterion.v](../theories/AllardRectifiabilityCriterion.v) states 2.8(5) for U = R^n and k ≤ n.
Let μ be a Radon measure over R^n in Allard's sense such that, for μ almost
all x, 0 < Θ^{*k}(μ, x) < ∞ and Tan^k(μ, x) ⊆ im T for some T ∈ G(n, k).
Then:

- every compact subset of {x : a < Θ^{*k}(μ, x) < b} is (H^k, k)
  rectifiable whenever 0 < a < b ([`allard_2_8_5_a`](../theories/AllardRectifiabilityCriterion.v#L530)); this is the
  corrected statement of rem:2.8(5);
- {x : 0 < Θ^{*k}(μ, x) < ∞} is countably (H^k, k) rectifiable in the
  sense of Federer 3.2.14 ([`allard_2_8_5_b`](../theories/AllardRectifiabilityCriterion.v#L556));
- μ(A) is the upper integral of Θ^k(μ, ·) over A with respect to H^k, for
  every A ⊆ R^n ([`allard_2_8_5_c`](../theories/AllardRectifiabilityCriterion.v#L856)).

For a natural number j let Y_j be the set of x with |x| ≤ j and
(j + 1)^{-1} < Θ^{*k}(μ, x) < j + 1, a Borel set
([`allard_stratum_measurable`](../theories/AllardRectifiabilityCriterion.v#L349)). Federer 2.10.19, applied to
μ⌞B(0, j + 1), whose upper density agrees with that of μ on B(0, j), gives
(j + 1)^{-1} H^k(S) ≤ μ(S) ≤ 2^k (j + 1) H^k(S) for S ⊆ Y_j
([`allard_stratum_comparison`](../theories/AllardRectifiabilityCriterion.v#L371)). At μ almost all a ∈ Y_j,
Θ^{*k}(μ⌞Y_j, a) = Θ^{*k}(μ, a) > 0 by Federer 2.9.11, and the cone
X(a, ∞, V, 1/2) of Federer 3.3.1 about the orthogonal complement V of im T
has zero density ([`allard_cone_zero_density`](../theories/AllardRectifiabilityCriterion.v#L179)), by Federer 3.2.16 as
in rem:2.8(3). Federer 3.3.17 shows that Y_j is (μ⌞Y_j, k) rectifiable,
and the comparison makes it (H^k, k) rectifiable
([`allard_stratum_rectifiable`](../theories/AllardRectifiabilityCriterion.v#L420)). Every compact subset of
{a < Θ^{*k}(μ, ·) < b} lies in some Y_j, and {0 < Θ^{*k}(μ, ·) < ∞} lies in
their union ([`allard_strata_cover`](../theories/AllardRectifiabilityCriterion.v#L506)); the first two conclusions
follow.

For the third, let D_j = Y_j ∖ (Y_0 ∪ ⋯ ∪ Y_{j−1}). The sets D_j are
disjoint and have the same union as the sets Y_j
([`allard_piece_disjoint`](../theories/AllardRectifiabilityCriterion.v#L599), [`allard_piece_cover`](../theories/AllardRectifiabilityCriterion.v#L611)). The measure
μ⌞D_j is absolutely continuous with respect to H^k⌞D_j, and the
Radon–Nikodym theorem (Federer 2.9.2, 2.9.5 and 2.9.7) gives
μ⌞D_j = (H^k⌞D_j)⌞g_j, where g_j equals H^k⌞D_j almost everywhere the
derivate along centred closed balls. By 2.8(4)(a), Θ^k(H^k⌞D_j, x) = 1 for
H^k almost all x ∈ D_j; hence Θ^k(μ⌞D_j, x) = g_j(x) there (Federer 2.9.8),
and μ⌞D_j = H^k⌞Θ^k(μ⌞D_j, ·) ([`allard_piece_density`](../theories/AllardRectifiabilityCriterion.v#L641)). By 2.8(2)(c),
applied to D_j and to B(0, j + 1) ∖ D_j, Θ^k(μ⌞D_j, ·) agrees H^k almost
everywhere with the extension by zero of Θ^k(μ, ·) from D_j
([`allard_piece_agreement`](../theories/AllardRectifiabilityCriterion.v#L707)). Moreover H^k{x : Θ^{*k}(μ, x) = ∞} = 0
([`allard_infinite_density_null`](../theories/AllardRectifiabilityCriterion.v#L571)), and Θ^k(μ, x) = 0 at the points
outside the union of the sets D_j where Θ^{*k}(μ, x) < ∞
([`allard_density_outside`](../theories/AllardRectifiabilityCriterion.v#L800)). Thus Θ^k(μ, ·) exists and is nonnegative
H^k almost everywhere ([`allard_density_locus`](../theories/AllardRectifiabilityCriterion.v#L820)), μ and H^k⌞Θ^k(μ, ·)
agree on every D_j, and both vanish outside their union; Federer's
`measure_disjoint_local_agreement` concludes.

[AllardDensityIdentification.v](../theories/AllardDensityIdentification.v) supplies the steps through Federer 2.9.
Its first four declarations copy results that the Federer project has
proved for 4.1.28 in modules not yet in the registered Federer build; they
carry the prefix `allard_` and should become imports once those modules are
registered. The theorem
[`allard_relative_derivate_metric_density_one`](../theories/AllardDensityIdentification.v#L240) is the step through
Federer 2.9.8, [`allard_carrier_metric_density_identification`](../theories/AllardDensityIdentification.v#L297) identifies
the density, and [`allard_finite_absolute_continuous_density`](../theories/AllardDensityIdentification.v#L400) adapts
Federer's Radon–Nikodym theorem over the normed space R^n to its inner
metric space.

## Interface for Allard section 3

Import

```coq
From Allard Require Import AllardHomInnerProduct AllardExteriorPowers
  AllardOrthogonalProjectors AllardGrassmann AllardGrassmannSubspaces
  AllardJacobians AllardProjectionFormula AllardProjectionContinuity.
```

and use these objects.

- G(n, k): `projection_grassmann R n k : metricType R`, compact by
  [`projection_grassmann_compact`](../theories/AllardGrassmann.v#L220); underlying map `set_val S`; defining
  properties `projection_grassmannP S`; construction
  `projection_grassmann_of hS`.
- G_k(R^n): `grassmann_bundle R n k : metricType R`, locally compact
  ([`grassmann_bundle_locally_compact`](../theories/AllardGrassmann.v#L267)) and separable
  ([`grassmann_bundle_separable`](../theories/AllardGrassmann.v#L276)).
- The inner product S • T and the norm \|S\| of Hom(R^n, R^n):
  `hom_inner hBn hBn hbn` and `hom_norm hBn hBn hbn`.
- The identities 2.3(1)–(5): `allard_2_3_1 hBn hbn (projection_grassmannP S)` and so on.
- The first variation of area, 2.4(1): `allard_2_4_1 f S`.
- The Jacobian ‖∧_k(L ∘ S)‖: `euclidean_linear_jacobian k (hom_comp L (set_val S))`.
- Subspaces: `projector_subspace S : euclidean_grassmann_space R n k`, with
  `allard_2_3_identification` to move between the two models.
- The projection formula: `projection_formula_map hA` for
  `hA : injective (projection_formula_operator L S)`, with
  `projection_formula_orthogonal_projector`, `projection_formula_jacobian`,
  `projection_formula_continuous` and `projection_formula_grassmann_open`.

## Divergences

The [divergence register](divergences.md) lists every divergence from
Allard's text and from the blueprint. In brief:

- G(n, k) is defined by S ∘ S = S, S^* = S and trace S = k, following the
  blueprint; the equivalence with Allard's description is
  [`orthogonal_projector_frame`](../theories/AllardOrthogonalProjectors.v#L192), and [`allard_2_3_identification`](../theories/AllardGrassmannSubspaces.v#L241) relates
  it to Federer's G(n, k).
- The metric of G(n, k) is \|S − T\|, and G_k(R^n) carries the maximum of the
  distances of its factors.
- The identities 2.3(1)–(5) are proved for an arbitrary finite dimensional
  inner product space.
- Of 2.4, rank-one and determinant identities are proved through an explicit
  factorisation and the intrinsic adjoint-composite formula, including zero maps
  and empty determinants.
- The proof of 2.4(1) differentiates the Leibniz expansion of the Gram
  determinant.
- The projection formula is stated for X = R^n and Y = R^p; P depends on a
  proof that A is injective, and continuity is stated on the open set of
  (L, S) ∈ Hom(R^n, R^p) × Hom(R^n, R^n) for which A is invertible.
- Section 2.5 is complete: the charts, the smooth tangent projection, the
  fields of 2.5(a)–(d), 2.5(1)–(3), and the equivalence of Allard's chart
  condition with Federer's smooth-submanifold predicate. Tan(M, g) and Nor(M, g) and the vectors h(M; a, S) are
  characterised by predicates with proved existence and uniqueness,
  because a chosen function would need the sealed interface of the
  conventions.
- 2.6(1) is proved for every topological space. The weak topology of 2.6(2)
  is defined on all functions on the subsets of X, and μ(f) is 0 where the
  integral of f is not a real number. The reverse implication of 2.6(2)(c)
  uses finitely many layers of f instead of Fubini's theorem and Fatou's
  lemma.
- The countable family of new:countable_dense is built from maxima of tents
  instead of quotients. In 2.6(3) the limit of the difference quotients is
  identified as an infimum instead of through upper and lower limits. The
  metric of new:weak_metric is the supremum of its partial sums, and its
  topological assertion is the agreement of neighbourhoods in M.

### Class-two submanifolds in the application to MK2

For MK2 Lemma 3.2 the manifold has class two and the normal field is
local. The construction in Allard 2.5(1) gives a symmetric bilinear
second fundamental form with the same signed pairing against the
relative derivative of every differentiable local normal field.
Differentiate the inner product of that field with the inverse chart
differential, restricted to the straightened plane, and project the
second derivative to the normal space.
[AllardFiniteSecondFundamentalForm.v](../theories/AllardFiniteSecondFundamentalForm.v)

For MK2 Definition 3.14, every normal vector at the base point extends
to a class-one normal field on a straightening-chart neighbourhood.
The inverse derivative adjoint carries the vector to the normal space
of the reference plane. The varying straightening derivative adjoints
pull it back to the submanifold. Testing the defining identity with the
normal field that extends the difference of two form values proves
uniqueness on the two tangent arguments.
[AllardFiniteSecondFundamentalFormUnique.v](../theories/AllardFiniteSecondFundamentalFormUnique.v)
