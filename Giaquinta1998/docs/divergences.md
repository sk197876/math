# Divergences from Giaquinta, Modica and Souček

This register lists the places where the formalisation of M. Giaquinta,
G. Modica and J. Souček, *Cartesian Currents in the Calculus of Variations
II*, Springer, 1998, Chap. 2, Sec. 4.3, Lemma 1, pp. 232–234 [GMS98],
departs from the printed text or from the blueprint
(`blueprint/gms_blueprint.tex`) in a statement or a proof. The kinds are
those of `Federer1969/docs/divergences.md`:

- **Proof route.** A different argument from that of [GMS98] or of the
  blueprint.
- **Hypothesis or convention.** A changed hypothesis, a stronger or more
  general statement, or a convention made explicit.
- **Interpretation.** An explicit reading of notation needed to state the
  formal claim.
- **Not formalised.** A part of an item that is not formalised.

References: [Fed69] Federer, *Geometric Measure Theory*; [GT01] Gilbarg
and Trudinger, *Elliptic Partial Differential Equations of Second Order*;
[EG92] Evans and Gariepy, *Measure Theory and Fine Properties of
Functions*; [Giu03] Giusti, *Direct Methods in the Calculus of
Variations*.

## Lemma 1

| Item | Kind | Divergence | Rocq |
| --- | --- | --- | --- |
| Lemma 1 | Not formalised | The trace assertions are not formalised: the trace of u on ∂B(a,r), its membership in W^{1,p}(∂B(a,r)), property (2) and part (iii). Kolasiński (2026), Lemma 3.6, uses only (i) and the continuity in (ii). | — |
| Lemma 1 | Hypothesis or convention | Sobolev functions are those of [GT01, §7.5]: f ∈ L^p(L^n ⌞ D) and the weak partial derivatives of [GT01, (7.16)] lie in L^p(L^n ⌞ D); a map into R^m is Sobolev when its coordinates are (`is_vector_sobolev_map` of GT2001). The open set D is given through `norm_domain_interior` at each of its points. | `gms_4_3_lemma_1` |
| Lemma 1 | Hypothesis or convention | The dimension is n with 0 < n (so n ≥ 1, not n ≥ 2) and 1 < p, n − 1 < p. The radius r_a is any positive number with U(a, r_a) ⊆ D, not the distance from a to the complement of D. | `gms_4_3_lemma_1` |
| Lemma 1 | Hypothesis or convention | For maps into R^k only the maps [z ↦ (u(z) • e_j) b] with u ∈ W^{1,p}(D, R^m) and b ∈ R^k are treated, as needed by Kolasiński (2026), Lemma 3.6 (with b = e_1). General maps into R^k are not formalised (blueprint, proof of thm:main by coordinates). | `gms_4_3_lemma_1_coordinate_holder`, `gms_4_3_lemma_1_coordinate` |
| Lemma 1 | Interpretation | A Lebesgue value (blueprint def:lebesgue) is defined with open balls U(x, s) and the L^1 norms of [GT01] on L^n ⌞ U(x, s): for every ε > 0 there is δ > 0 with ‖δ(f, y)‖_{1, U(x,s)} ≤ ε α(n) s^n for 0 < s < δ. Approximate limits are those of [Fed69, 2.9.12] for L^n and the centred closed balls of [Fed69, 3.1.2]. | `gms_lebesgue_value`, `gms_metric_lebesgue_value` |
| Lemma 1(ii) | Hypothesis or convention | The Hölder estimate \|ũ(x) − ũ(x')\| ≤ K \|x − x'\|^{1−(n−1)/p} is proved for x, x' ∈ ∂B(a, r) with \|x − x'\| < δ, where K and δ depend on r. It is stated for any approximate limits y, y' of u at x, x' (they are unique by [Fed69, 2.9.12]). This local form gives the continuity used by Kolasiński. | `gms_4_3_lemma_1` |
| Lemma 1(i) | Proof route | [GMS98] recall dim_H(D ∖ L_u) ≤ n − p from their first volume. The formalisation proves H^1(E) = 0 for E = {Θ^{*1}(μ, x) = ∞}, μ = L^n ⌞ \|Du\|^p on D, by [Fed69, 2.10.19(3)] with V = R^n and [Fed69, 2.10.2(2)], following the method of [EG92, 4.8 Theorem 1, Step 1]; only the finiteness of the upper density is used. The radii are then null by [Fed69, 2.10.11]. This route gives (i) at the points of D ∩ ∂B(a, r), without U(a, r_a) ⊆ D. | `gms_energy_hausdorff_null`, `gms_lebesgue_points_hausdorff_null`, `gms_hausdorff_null_radii`, `gms_4_3_lemma_1_lebesgue` |
| Lemma 1(i) | Proof route | The Lebesgue value at a point with finite energy density is the limit of the means on dyadic balls, constructed as a supremum (blueprint lem:decay); the mean oscillation estimate is [GT01, (7.45)] with Hölder's inequality. The decay estimate ∫_{U(x,s)} \|f − y\| ≤ C s^γ α(n) s^n, γ = 1 − (n−1)/p, with C depending only on n, p and the energy bound, is part of the lemma. | `gms_decay_lebesgue_value`, `gms_decay_lebesgue_estimate`, `gms_energy_decay_estimate` |
| Lemma 1(i) | Proof route | Chebyshev's inequality for the passage from Lebesgue values to approximate limits is taken from [Giu03, 2.3]. | `gms_lone_chebyshev`, `gms_lebesgue_value_approximate_limit` |
| Lemma 1(ii) | Proof route | [GMS98] prove the Hölder continuity with averages u_k of u, Fatou's lemma in polar coordinates and the Morrey–Sobolev theorem on pieces of spheres. The formalisation uses none of these (and so neither regularisations nor graph charts of spheres, as planned earlier). For L^1 almost all r the energy [ρ ↦ μ(B(a, ρ))] is differentiable at r [Fed69, 2.9.19], which gives μ(U(x, s)) ≤ T s for all x ∈ ∂B(a, r) and small s (blueprint lem:shell). The decay estimate then holds at every point of the sphere with one constant, and comparing the means on U(x, 2d) and U(x', d), d = \|x − x'\|, gives the Hölder estimate (blueprint lem:compare), as in Morrey's Dirichlet growth theorem [GT01, Theorem 7.19]. The same radii give (i) on the whole sphere. S. Kolasiński accepted this route . | `gms_shell_density`, `gms_campanato_compare`, `gms_4_3_lemma_1` |
| Lemma 1 | Proof route | The vector case is obtained from the scalar one: the Lebesgue value and the approximate limit of [z ↦ f(z) b] are y b, and the Hölder constant is multiplied by \|b\|. | `gms_lebesgue_value_scale`, `gms_4_3_lemma_1_coordinate_holder` |
