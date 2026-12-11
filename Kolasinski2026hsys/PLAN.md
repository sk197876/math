# Plan: formalisation of Theorem 4.7 of “Regularity for H-systems of bounded distortion”

S. Kolasiński, *Regularity for H-systems of bounded distortion*. Bare numbers refer to the items and displays of the manuscript.

## 1. The target

Theorem 4.7. Suppose `0 ≤ h < ∞`, `H` and `u` are as in 2.4, `0 ≤ R_0 < ∞`,
`n^{n/2} ≤ κ < ∞`, and `|Du(x)|^n ≤ κ |J u(x)|` for `L^n` almost all `x ∈ U` with
`|u(x)| > R_0`. Then `u ∈ L^∞(U(0,ρ), R^{n+1})` for `0 < ρ < 1`.

In Rocq the statement takes `R : realType`, `n` with `2 ≤ n`, the Borel function
`H` with `|H| ≤ h`, Borel representatives `u : R^n → R^{n+1}` and
`Du : R^n → Hom(R^n, R^{n+1})` forming a weak solution in the sense of 2.4, and
concludes, for `0 < ρ < 1`, that some `C` satisfies `|u(x)| ≤ C` for `L^n` almost
all `x ∈ U(0,ρ)`. Since `u` is measurable, this is `u ∈ L^∞(U(0,ρ), R^{n+1})`.
Theorem 4.7 is stated with the hypotheses of the manuscript and without additions.

## 2. Layout

| Folder (logical name) | Content | Reads |
| --- | --- | --- |
| `Kolasinski2026hsys/` (new) | the manuscript: 2.1–2.8, 3.2–3.10, 4.1, 4.4, 4.6, 4.7 | Federer, Allard, DPDRG, DPGPR, GT2001, Giusti2003, Hajlasz2000, Giaquinta1998 |
| `Hajlasz2000/` (new) | Hajłasz [Haj00], Theorem 12 with the parts of Lemmas 5 and 10 it uses | Federer, GT2001 |
| `Giaquinta1998/` (new) | Giaquinta–Modica–Souček [GMS98, vol. II], Chap. 2, Sec. 4.3, Lemma 1 | Federer, GT2001, Giusti2003 |
| `GT2001/` (additions) | Gilbarg–Trudinger, Lemma 7.2 for `p = 1`, Lemmas 7.5–7.7, and three consequences of §7.5 | Federer |

## 3. Dependency graph of the manuscript

Arrows point to what an item uses. Items not listed are not needed for 4.7:
1, 2.3 is a definition, 2.6, 3.1, 3.5, 3.9, 4.3, 4.5 are standing hypotheses or
strategy remarks, 4.2 is realised by the proof of 4.1, and 4.8, 4.9 come after 4.7.

```
4.7 ─┬─ 4.6 ─┬─ 3.10 ─┬─ [Haj00, Theorem 12]                       (to formalise, Hajlasz2000)
     │       │        ├─ 2.1, 2.5(1), 2.7, 2.8 (convexity), 3.4(1)
     │       │        ├─ cut-off × Sobolev map, zero extension      (Giusti2003 + GT 7.4)
     │       │        └─ Federer 2.10.2(1), 2.2.3, 3.2.3(2), 3.2.14
     │       ├─ 3.8(1) ── 3.7 ── 3.6 (second part)
     │       ├─ 4.1 ─┬─ [DGPR26, Theorem 1.1]                       (DPGPR2026, rectifiable case)
     │       │       ├─ 3.2(2)
     │       │       └─ 2.8 (λ ≥ (2κ²)^{-1}, Λ ≤ 1)
     │       ├─ 4.4 ── Federer 2.9.19
     │       ├─ 2.8 (σ_1 ≤ 1), 3.2, 3.4(2), 2.1(2)
     │       └─ smooth cut-off γ with |γ'| ≤ 2(s−t)^{-1}             (new small lemma)
     ├─ 3.6 ─┬─ 2.4, 2.1(2), 2.2, 3.4(2)
     │       ├─ vector chain rule (“the proof of [GT01, Lemma 7.5] applies”)
     │       ├─ compact support ⇒ W_0^{1,n}                          (GT2001 addition)
     │       ├─ [GT01, (7.13), Lemma 7.2] for p = 1 on J = (0,1)       (GT2001 addition)
     │       ├─ [GMS98, Chap. 2, Sec. 4.3, Lemma 1] with p = n          (to formalise, Giaquinta1998)
     │       └─ Federer 2.4.14, 2.6.2, 2.9.12, 2.9.13, 3.2.13
     ├─ 3.7, 3.8, 3.4(1)
     ├─ Federer 2.2.5 (μ(R^{n+1} ∖ spt μ) = 0)
     ├─ vector chain rule on U(0,ρ')
     └─ [GT01, (7.45)]: Du = 0 a.e. on a ball ⇒ u a.e. constant    (GT2001 addition)

2.8 ── 2.5(2), 2.7, Federer 1.7.3, [Bha97, Problem III.6.1, section I.2] (DPGPR def:sv)
2.5 ── 2.1, Hadamard's inequality and AM–GM                        (Federer)
2.1 ── Federer 1.7.5, 1.7.8, 3.2.1, [All72, 2.2, 2.3]              (Federer, DPGPR)
2.2 ── [DS58, V.8.4, I.6.12]                                       (Federer)
3.4 ── 3.3, 2.5(1), Federer 2.2.2(1), 2.4.7, 2.5.6, 2.5.13, 2.5.14
3.2 ── Federer 2.4.7, 2.5.12, 2.5.14 (vector form), 4.1.5
```

| Item | What 4.7 needs from it | Uses | Notes |
| --- | --- | --- | --- |
| 2.1 | `J(A)`, `Y(A)`, (1), (2), (3), `σ_k`, `|∧_n A| = |J(A)|`, `J(A) • A(v) = 0` | Federer 1.7.5 (`exterior_operator_norm`, `top_hom_inner_determinant`), 1.7.8 (`hodge_vector_wedge`, `hodge_vector_square`, `hodge_vector_norm`), DPGPR `dgpr_rank_one_inner` | `σ_k` is DPGPR's `dgpr_sv` (the same supremum of infima). |
| 2.2 | countable family in `C^1_c` dense along subsequences | Federer `compact_metric_function_space_separable` ([DS58, V.8.4]), `metric_subset_separable` ([DS58, I.6.12]) | |
| 2.4 | weak solutions | GT2001 weak derivatives, componentwise | vector maps are handled by components, as in MK2 `mk2_6_2_vector_w1p`, rewritten in Kolasinski2026 so that it need not import MK2 |
| 2.5 | (1), (2) | Federer `exterior_product_norm_bound` (Hadamard), `finite_arithmetic_geometric_mean` | |
| 2.7, 2.8 | `Ψ_κ` compact convex, symmetric, `trace X = 1`, `σ_1(X) ≤ 1`, `σ_n(X) ≥ (2κ²)^{-1}` | 2.5(2), Federer `symmetric_orthonormal_eigenbasis`, DPGPR `dgpr_hull_compact`, `dgpr_sv_singular` | the identity `σ_1(X) = ‖X‖` is not in DPGPR and will be proved |
| 3.2 | variation measure of `T : K(R^d, W) → R`, (1), (2) | Federer `radon_vector_variation_representation` (2.5.14, vector form), 2.4.7 | DPGPR covers only functionals on `D(R^n, Y)` |
| 3.3, 3.4 | `μ_ρ`, `Σ_ρ`, `τ_ρ`; (1) for Borel sets; (2) | Federer `compact_support_radon_representation`, `measure_increasing_convergence`, `metric_borel_closed_approximation` | `μ_ρ` is obtained, as in the text, from the Daniell integral by 2.5.14: four layers of `CONVENTIONS.md` |
| 3.6 | (1), the a.e. identity (3), existence of `v`, (2) for a.e. `ρ` | see graph | the longest proof of the manuscript |
| 3.7, 3.8 | uniqueness of `v`, compactness of `K_ρ`, (1) | 3.6 | |
| 3.10 | `M`, `θ`, `X` and (2) | see graph | |
| 4.1 | the inequality (3) for `Ψ_κ` with constant `Γ_κ` | DPGPR `dgpr_theorem_1_1_rectifiable`, `dgpr_bounded_variation_measure`, `hom_operator_norm_comparison` | DPGPR bounds the Hilbert–Schmidt norm: pass `Λ_HS = d^{1/2} Λ`; `Γ = dgpr_compact_case_constant d (dgpr_upper_entropy_constant d λ Λ_HS)`, explicit, depending only on `d`, `λ`, `Λ`; `ν` enters through its restriction to `D(R^d, R^d)` |
| 4.4 | the conclusion | Federer 2.9.19: `induced_measure_pair_exists`, `monotone_stieltjes_derivative_ae` (F' exists and is ≥ 0 a.e.), `real_bv_absolute_derivative_interval_integral` with `monotone_curve_variation_eq` (gives 4.4(2): ∫_0^t F' ≤ F(t) − F(0)) | |
| 4.6 | the lower mass bound with the constant `(4 n^{1/2} Γ_κ)^{-n}` | see graph | the exact constant needs a cut-off with `0 ≤ −γ' ≤ 2(s−t)^{-1}`; Federer's cut-offs carry unspecified constants, so a cut-off is built from Federer's `ScalarUnitCutoff` by integrating a normalised plateau |
| 4.7 | — | see graph | |

## 4. External results

### 4.1 Available

- **Federer.** Items 1.7.3, 1.7.5, 1.7.8, AM–GM, 2.2.2(1), 2.2.3, 2.2.5, 2.4.6, 2.4.7,
  2.4.10, 2.4.14, 2.5.6, 2.5.12–2.5.14, 2.6.2, 2.8 (5r covering), 2.9.5, 2.9.8,
  2.9.9, 2.9.12, 2.9.13, 2.9.19, 2.10.2(1), 2.10.11, 2.10.19, 2.10.43, 2.10.44,
  3.1.6, 3.2.3, 3.2.5, 3.2.13, 3.2.14, 4.1.1, 4.1.5. Qualifications that matter:
  - 3.2.13 (`polar_sphere_integral_formula`) is stated only for summable real
    functions. It suffices: it is applied to `|Du|^{n-1}`, `|Du|^n` and to
    bounded multiples of them on `U`.
  - There is no construction of the approximately continuous representative of
    2.9.12. It is defined from `measure_approximate_limit`.
  - 2.9.19 has no single lemma `∫_a^b F' ≤ F(b) − F(a)` for monotone `F`. It is
    the combination of `monotone_stieltjes_derivative_ae` and
    `monotone_curve_variation_eq`.
  - 2.10.19 has no corollary “`ψ(A) = 0` implies `H^s(A) = 0`”. It is derived
    from `federer_2_10_19_3`.
- **DPGPR2026.** Theorem 1.1 for countably rectifiable `M`
  (`dgpr_theorem_1_1_rectifiable`), variation measures of bounded distributions,
  singular values (`dgpr_sv`, `dgpr_sv_singular`, `dgpr_sv_eigen`, standing in for
  [Bha97]), norms on `Hom` (`DgprHomNorms.v`), rank-one maps of [All72, 2.3(4)]
  (`dgpr_rank_one`), compact convex hulls, the product rule
  `D(φ g) = φ Dg + Dφ · g`, and the measures `(H^k ⌞ M) ⌞ θ`.
- **GT2001.** Weak derivatives in every dimension, `n = 1` included.
  - Lemma 7.3 (`gt_7_3_mollification`).
  - The closure part of Theorem 7.4 (`gt_7_4_weak_derivative_of_local_lone_limit`).
  - Zero test density (`gt_7_3_zero_test_density`).
  - (7.18) for bounded Lipschitz multipliers.
  - (7.45) on full balls for `L^2` data (`gt_7_45_weak_ball_mean_poincare_lone`).
  - Theorem 7.17 for class-1 functions on balls, with `p >` dimension
    (`gt_7_17_ball_class_one_holder`).
  - Convergence of mollifications in `W^{1,p}` on interior sets for `p > 1`.
- **Giusti2003.** `giusti_3_10_compact_gradient_sequence` (cut-off times Sobolev
  function, zero extension, class-1 approximants), and
  `giusti_3_4_finite_mass_lp_inclusion`.

### 4.2 To be formalised

**(A) Hajłasz [Haj00, Theorem 12]** (pp. 237–238), area-formula part (`n ≤ m`),
in `Hajlasz2000/`. The statement includes closed sets `F_1 ⊆ F_2 ⊆ ⋯` such that
`f|F_i` is Lipschitzian and `R^n ∖ ⋃_i F_i` is `L^n` null. Proof as in [Haj00]:
- The decomposition of the first paragraph of the proof of Lemma 10 (p. 236). It
  rests on two facts:
  - The pointwise inequality `|f(x) − f(y)| ≤ C |x − y| (M|∇f|(x) + M|∇f|(y))` at
    Lebesgue points. Hajłasz cites it from Bojarski–Hajłasz (Studia Math. 1993). It is proved by the telescoping argument from
    (7.45) on balls.
  - `M|∇f| < ∞` almost everywhere, from Federer 2.9.5 and 2.9.8.

  The approximation statements (1), (2) of Lemma 10 and Stein's maximal theorem
  are not needed.
- Lemma 5 is Federer 2.10.43/2.10.44.
- The area formula for Lipschitz maps is Federer 3.2.3 and 3.2.5.
- The step “`J f_k = J f` a.e. on `F_k`” uses Lemma 7.7 of [GT01] for `f − f_k`,
  together with Federer 3.1.6 and the agreement of classical and weak derivatives
  of Lipschitz maps (GT2001).
- The passage `k → ∞` is Federer 2.4.7.

Planned divergence: `1 < p < ∞` (the case `p = 1` would need (7.45) for
`W^{1,1}`); the manuscript uses `p = n`.

**(B) Giaquinta–Modica–Souček [GMS98, vol. II, Chap. 2, Sec. 4.3, Lemma 1]**
(pp. 232–234), parts (i) and the continuity in (ii), for `u ∈ W^{1,p}(D, R^n)`,
`p > n − 1`, in `Giaquinta1998/`. Proof as in [GMS98]:
- “`dim_H(D ∖ L_u) ≤ n − p`”, which GMS recall from vol. I. It is proved by the method of Evans–Gariepy [EG92, section 4.8,
  Theorem 1, steps 1–2]: `H^s(D ∖ L_u) = 0` for `s > max{0, n − p}`, by Federer
  2.10.19 and (7.45). Part (i) follows by Federer 2.10.11 applied to
  `[x ↦ |x − a|]`.
- Lebesgue points are points of approximate continuity (Federer 2.9.12).
- Mollifications `u_k → u` in `W^{1,p}` near `∂B(a,r)` (GT2001), and
  `u_k(x) → ũ(x)` at Lebesgue points (Federer `smoothing_at_lebesgue_point`).
- Federer 3.2.13 and Fatou 2.4.6 give `liminf_k ∫_{∂B(a,r)} |Du_k|^p ≤ ∫_{∂B(a,r)} |Du|^p < ∞`
  for a.e. `r`.
- Morrey's inequality on `∂B(a,r)` for class-1 functions with `p > n − 1`.
  GMS use the flat theorem on pieces of the sphere. It is proved from GT2001's
  Theorem 7.17 in dimension `n − 1` and graph charts of spherical caps, with
  Federer 3.2.5 for the charts and a chaining over finitely many caps.

Planned divergence: GMS's `u_k(x)` is the mean of `u` over
`B(a, r_a) ∩ B(x, 1/k)`, which is not of class 1; the formalisation uses GT's
smooth mollifier.

**(C) Gilbarg–Trudinger, in `GT2001/`.**
- Lemma 7.2 and (7.13) for `p = 1`, by Federer's
  `compact_summable_full_convolution_lone`. Used in 3.6 on `J = (0,1) ⊆ R^1`
  and in Lemma 7.5.
- Lemma 7.5 (chain rule), Lemma 7.6 (`u^+`, `u^-`, `|u|`), Lemma 7.7
  (`Du = 0` a.e. on level sets), for `W^1(Ω)`.
- Three consequences of §7.5:
  - A compactly supported element of `W^{1,p}(U)` lies in `W_0^{1,p}(U)`, via
    Giusti 3.10 and Federer `elliptic_class_one_test_approximation`.
  - `ζ u ∈ W^{1,p}(R^n)` with `D(ζ u) = ζ Du + Dζ · u` for `ζ ∈ D(U)`.
  - `Du = 0` a.e. on a ball implies `u` a.e. constant, from (7.45) and
    `L^n ⊆ L^2`.
- The vector chain rule for `ψ` of class 1 with bounded `Dψ` goes into
  Kolasinski2026hsys, since the manuscript asserts it in 3.6 and 4.7 with the remark
  that GT's proof applies.

**(D) De Philippis–Gennaioli–Pigati–Rindler [DGPR26, Theorem 1.1]** without
rectifiability: decision needed (section 6).

### 4.3 Cited but not used in the deduction

[Men16, Theorem 4.2] (model for 3.6), Federer 5.1.6 and 4.4.2(2), [All72, 8.3],
[Men09, 2.5] (analogies in 4.3), [FKLV18] (4.8), [Alm00, T.1(9)] (notation), and
the citations of section 1. None is formalised.

## 5. Order of work

1. Scaffolding of `Kolasinski2026hsys/`, `Hajlasz2000/`, `Giaquinta1998/`. LaTeX blueprints, one per new folder, matching each step of
   the proofs to a Federer item, a library declaration or a new lemma, as for
   Allard1972 and DPGPR2026.
2. In parallel (at most three workers):
   - (a) 2.1, 2.5, 2.7, 2.8;
   - (b) GT2001 additions;
   - (c) 2.2, 3.2–3.4, 4.4, the cut-off of 4.6.
3. Hajlasz2000, Theorem 12 (needs GT 7.7).
4. Giaquinta1998, Lemma 1 (needs GT2001 mollification and Morrey, Federer 2.10.19).
5. 3.6–3.8 (needs (B), GT 7.2 for `p = 1`, the vector chain rule).
6. 3.10, 4.1, 4.6, 4.7; assumptions audit; `docs/`.

The largest pieces are (B), 3.6 and 3.10. Rough size: Kolasinski2026hsys of the
order of DPGPR2026 (about 90 files), Hajlasz2000 and Giaquinta1998 a few dozen
files each, GT2001 about a dozen.

## 6. Decision: rectifiability in 4.1 (Option R, chosen )

DPGPR2026 formalises [DGPR26, Theorem 1.1] only for countably `(H^m, m)`
rectifiable `M`. DGPR remove that hypothesis by Arroyo-Rabasa–De Philippis–Hirsch–Rindler
[GAFA 29 (2019)], Proposition 3.1 ([DGPR26, Remark 1.2]). That proposition rests
on their Theorem 1.3 and the Fourier-analytic structure theory of A-free measures
of De Philippis–Rindler. Paragraph 4.1 states the inequality for Borel `M`
without rectifiability.

- **Option R.** Prove in 3.10, in addition, that `M` is countably `(H^n, n)`
  rectifiable. This follows from the statement of [Haj00, Theorem 12]:
  `M ⊆ u[A] ⊆ ⋃_i f[F_i]` with `f|F_i` Lipschitzian, and Federer 3.2.14. Then
  state 4.1 for countably rectifiable `M` and apply `dgpr_theorem_1_1_rectifiable`.
  Theorem 4.7 is unchanged. 4.1 gains a hypothesis and 3.10 a conclusion; both
  are recorded in `docs/divergences.md`.
- **Option G.** Formalise [ADHR19, Proposition 3.1] (with Theorem 1.3 and the
  structure theorem it uses) and the general Theorem 1.1. This is a separate
  project, larger than the rest of this plan.
