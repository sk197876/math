# Divergences from the manuscript

Bare numbers refer to the items and displays of S. Kolasiński, *Regularity for
H-systems of bounded distortion* (`hsys-michael-simon.tex`).

## 4.1: Option R (rectifiable `M`)

Decision of the user,  (PLAN.md, section 6). Paragraph 4.1
states the inequality of [DGPR26, Theorem 1.1] for every Borel set
`M ⊆ R^d` with `H^m(M) < ∞`. DPGPR2026 formalises that theorem only for
countably `(H^m, m)` rectifiable `M` (`dgpr_theorem_1_1_rectifiable`);
removing the hypothesis would require [ADHR19, Proposition 3.1] and the
structure theory of `A`-free measures. The Rocq statements of 4.1
(`hsys_4_1_bound` in `theories/HsysDgpr.v`) therefore carry the additional
hypothesis `is_countably_measure_m_rectifiable HK m M`. The rectifiability
of the set `M` of 3.10 will be proved there from the closed sets of
[Haj00, Theorem 12] on which `u` is Lipschitzian and Federer 3.2.14, so
that Theorem 4.7 keeps the hypotheses of the manuscript.

Two further differences of form, which do not weaken the statement:

- `λ` and `Λ` enter as bounds, `0 < λ ≤ σ_m(X)` and `σ_1(X) ≤ Λ` for
  `X ∈ Ψ`, with the constant `Γ = hsys_dgpr_constant d λ Λ`, instead of as
  the exact infimum and supremum. The manuscript's statement is the
  special case of the exact values; 4.6 uses the bounds
  `λ ≥ (2κ²)^{-1}`, `Λ ≤ 1` of 2.8. The constant is
  `dgpr_compact_case_constant d (dgpr_upper_entropy_constant d λ (d^{1/2} Λ))`:
  DPGPR bounds the Hilbert–Schmidt norm `|A|`, and
  `|A| ≤ d^{1/2} ‖A‖ = d^{1/2} σ_1(A)` (Federer 1.7.9, 2.1).
- In `hsys_4_1_bound` the total variation `‖ν‖(R^d)` is replaced by an
  arbitrary upper bound `B` of the supremum 4.1(1). By 3.2(2) the least
  such bound is `‖ν‖(R^d)`, so the two forms are equivalent.

## 2.1, 2.5: statement forms

- `|J(A)| = |⋀_n A|` is `hsys_J_norm` (`theories/HsysNotationFacts.v`), with
  the Jacobian `euclidean_linear_jacobian` of Federer 3.2.1. The identity
  `J(A) • A(v) = 0` of 2.1 and the Hodge identity 2.1(3) are not
  formalised; no later item uses them.
- 2.1(2) is stated for a covector `ω ∈ Hom(R^k, R)` with a gradient `g`
  (`ω(w) = g • w`), which is how `Dφ(y)` and `grad φ(y)` enter it.
- 2.5(1) is proved in the form `n^{n/2} |J(A)| ≤ |A|^n`
  (`hsys_hadamard_amgm`, valid for every `n`), and 2.5(2) in the form
  `|J(A)| |v| ≤ |A(v)| |A|^{n-1}` (`hsys_hadamard_smallest_mul`, valid also
  for `A = 0`); the manuscript forms with `n^{-n/2}` and `|A|^{1-n}` follow
  (`hsys_hadamard_amgm_div` for `n > 0`, `hsys_hadamard_smallest` for
  `A ≠ 0`).

## 2.7, 2.8: Ψ_κ

- Ψ_κ is a set in `real_norm_metric_space` of the Hilbert–Schmidt norm on
  `Hom(R^{n+1}, R^{n+1})`, the type of the set `K` in DPGPR's record
  `dgpr_main_hypotheses`; the convex hull is Federer's `convex_hull`
  (2.10.2(1)).
- Third paragraph: the manuscript takes a convergent subsequence of the
  admissible maps `N_k`; the formalisation takes a cluster point of the
  sequence in the compact unit ball (`finite_norm_closed_ball_compact`)
  and passes to the limit in each condition by an ε-argument
  (`hsys_distortion_admissible_closed`). The closedness is proved for the
  set of all `X` admitting an admissible `N` with 2.8(2), which contains
  the convex hull of the generators.
- Last paragraph: the unit eigenvector `e` for the largest eigenvalue of
  `N` is chosen with `arg_maxP`; `W` is spanned by the other eigenvectors of
  an orthonormal eigenbasis, which equals `{w : w • e = 0}`.
- The properties of Ψ_κ need `0 < n` (stated as `(0 < n <= n.+1)%N` where
  `σ_n` is DPGPR's `dgpr_sv` with `k = n`); the manuscript has `n ≥ 2`.
  The hypothesis `n^{n/2} ≤ κ` (as `Num.sqrt n%:R ^+ n <= kappa`) is used
  only for `Ψ_κ ≠ ∅`.
- `hsys_Psi_dgpr_hypotheses` packages 2.8 as the five hypotheses on `K` of
  `dgpr_main_hypotheses` with `λ = (2κ²)^{-1}` and with `Λ = 1` as a bound
  of the Hilbert–Schmidt norm `|X| ≤ trace X = 1` (no factor `d^{1/2}`).

## 4.4: statement form

`hsys_ode` (`theories/HsysOde.v`) is 4.4 for `b > 0`; the case `b = 0`,
where `(2bc)^{-1} = ∞`, is the separate theorem `hsys_ode_b0`. The function
`f` is a map `R → R` with the hypotheses of 4.4 on `(0, r]`, and `f^{1/n}`
is `real_power` (Federer 2.4.12). The proof follows the manuscript.

## 3.2: polar representation 3.2(1)

The proof of 3.2(2) follows the manuscript (`hsys_3_2_2_total`, with the
functions `f_j` of `theories/HsysPushCutoffs.v` and Federer 2.4.7). The
polar representation 3.2(1) (`hsys_3_2_1`) is the last paragraph of
Federer 2.5.14 for the separable space `Hom(W, R)`; `η` takes values in
the dual space `weak_dual_space` of the Federer library, normalised by the
dual norm.

## 3.3, 3.4: standing hypotheses and the statements of 3.4

- The standing hypotheses of 3.1 for 3.3 and 3.4 are the record
  `hsys_push_hypotheses u Du ρ` (`theories/HsysPushSetting.v`): `u` and
  `Du` are Borel maps and `|Du|^n` is `L^n ⌞ U(0, ρ)` summable. The last
  condition is what 3.3 and 3.4 use of `u ∈ W^{1,n}(U, R^{n+1})`;
  `hsys_push_hypotheses_of_weak_solution` (`theories/HsysPushSummable.v`)
  derives the record from `hsys_weak_solution`, Borel measurability of
  `u` and `Du`, `0 < n` and `ρ ≤ 1`, through the bound
  `|A|^n ≤ (n(n+1))^{n/2} Σ_{i,j} |A(e_i)_j|^n` (Federer 1.7.9) and
  Gilbarg–Trudinger, Lemma 7.2.
- `μ_ρ(f)` is defined as the upper integral of Federer 2.4.2 of
  `f(u(x)) |Du(x)|^n` over `U(0, ρ)` (`hsys_mu_value`); for
  `f ∈ K(R^{n+1})` it is the integral (`hsys_mu_value_integral`).
- The Radon measure `μ_ρ` (`hsys_mu_measure`) is the measure associated by
  Federer 2.5.14 with the monotone Daniell integral `μ_ρ`
  (`hsys_daniell_radon`, four layers `HsysDaniellRadon*.v`); it is unique
  (`hsys_daniell_radon_eq`).
- The proof of 3.4(1) follows the manuscript: for open `V` the functions
  `φ_j` (`hsys_open_cut`, `theories/HsysPushCutoffs.v`) and Federer 2.4.7
  on both sides (`hsys_3_4_open_integral`), then closed and Borel sets
  (`hsys_open_agreement_borel`, with Federer 2.2.2(1)). The right-hand
  side of 3.4(1), as a function of `E`, is represented by the image measure
  `u_#(L^n ⌞ U(0, ρ) ⌞ |Du|^n)` (`hsys_push_image`). 3.4(1) is stated as
  `is_measure_subset_integral (L^n ⌞ U(0, ρ)) (u^{-1}[E]) |Du|^n (μ_ρ(E))`
  (`hsys_3_4_1`), and also as `μ_ρ(E) = u_#(L^n ⌞ U(0,ρ) ⌞ |Du|^n)(E)`
  (`hsys_3_4_image`).
- `Σ_ρ(F)` and `τ_ρ(g)` of 3.3 (`hsys_Sigma_value`, `hsys_tau_value`,
  `theories/HsysPushBounds.v`) are upper integrals of Federer 2.4.2, like
  `μ_ρ(f)`. 3.4(2) (`hsys_3_4_2_Sigma`, `hsys_3_4_2_tau`) states that the
  integrands are summable and bounds `|Σ_ρ(F)|`, `|τ_ρ(g)|` by the
  integrals `∫ |F| dμ_ρ`, `h n^{-n/2} ∫ |g| dμ_ρ`; it assumes `2 ≤ n`, used
  in `|A|^{n-2} |A|^2 = |A|^n`, and, for `τ_ρ`, the hypothesis
  `hsys_coefficient h H` of 2.4. The forms used in 3.6 and 4.6 are
  `hsys_3_4_2_Sigma_sup` and `hsys_3_4_2_tau_sup`, with an upper bound `c`
  of `|F|` or `|g|` in place of the supremum and `μ_ρ(R^{n+1})` written as
  `fine (μ_ρ setT)`.

## 2.1, 2.2: the space C^1_c and its separability

- `C^1_c(R^k, R^N)` (`hsys_C1c g Dg`, `theories/HsysC1c.v`) is a predicate
  on a pair: a map `g` and a field `Dg` of linear maps such that `g` is of
  class 1 with differential `Dg` in the sense of Federer 3.1.11
  (`is_norm_class_one_field`) and `closure {g ≠ 0}` is compact. The
  differential is carried as data because the formalisation has no
  differential operator; by Federer 3.1.1 it is determined by `g`. The
  norm `sup im(|g| + |Dg|)` of 2.1 is `hsys_C1c_norm`, a supremum over
  `R^k`.
- 2.2 (`hsys_C1c_separable`, `theories/HsysSeparable.v`) follows the
  manuscript. The compact metric space `cball 0 j × {1, …, (k+1)N}` is
  the subset `B(0, j) × {1, …, (k+1)N}` of `R^k × R` with the maximum
  metric (Federer 2.2.10); the space of continuous real functions on it
  is the space `K(Y)` of Federer 2.5.20, separable by
  `compact_metric_function_space_separable` (Federer 2.5.20, which is
  [DS58, V.8.4]); the image of the subspace has a countable dense subset by
  `metric_subset_separable` ([DS58, I.6.12]). The function attached to `g`
  is `Σ_m max{0, 1 − |t − m|} c_m(y)`, whose value at `(y, m)` is the
  `m`-th coordinate `c_m(y)` of `g(y), Dg(y)(e_1), …, Dg(y)(e_k)`; the
  coordinates are indexed by `'I_N + 'I_k × 'I_N`. Only the continuity of
  the inverse of the embedding is used, in the form
  `sup im(|g − h| + |Dg − Dh|) ≤ (k+1)N · sup |code g − code h|`
  (`hsys_code_bound`); linearity and continuity of the embedding itself
  are not needed and are not proved.
- The conclusion "each `g` is the limit of a subsequence" is stated with an
  increasing index map `s` and convergence in `hsys_C1c_norm`. The union
  of the countable dense subsets is enumerated with each member repeated
  infinitely often (Cantor pairing); the subsequence is then chosen
  recursively. These steps are implicit in the text.
- For 4.6 the interface provides `hsys_C1c_product` (a product `φ g` with
  `φ` of class 1, differential `φ Dg + Dφ · g`, as `dgpr_rank_one`) and
  `hsys_test_C1c` (a smooth compactly supported test map of
  `theories/HsysDgpr.v` belongs to `C^1_c`).

## 3.6, 3.7, 3.8: statement forms

- `∂U(0, ρ)` is `hsys_sphere ρ = {x : |x| = ρ}`; `H^{n-1}` is Federer's
  `hausdorff_measure (n - 1)` on `R^n` with its inner metric, the measure
  of the polar formula 3.2.13 in the library.
- `β_ρ(g)` (`hsys_beta_value`, `theories/HsysSphereValues.v`) is the upper
  integral of Federer 2.4.2 with respect to `H^{n-1} ⌞ ∂U(0, ρ)`, the same
  convention as `Σ_ρ`, `τ_ρ` (section 3.3 above).
- The map `v` of 3.6 is a map of `R^n` into `R^{n+1}` whose restriction to
  the sphere is continuous (`{within ∂U(0, ρ), continuous v}`); only its
  values on the sphere enter. The four properties of `v` asserted in 3.6
  form the predicate `hsys_sphere_trace H u Du ρ v`; `∫ |Du|^n dH^{n-1} <
  ∞` is the finiteness of the upper integral.
- 3.7: `hsys_regular H u Du ρ` is `0 < ρ < 1 ∧ ∃ v, hsys_sphere_trace …`
  (`theories/HsysRegular.v`). `K_ρ` is `hsys_K v ρ = v[∂U(0, ρ)]`,
  attached to the map `v`; the statements of 3.8 hold for every such `v`.
- 3.8: compactness of `K_ρ` (`hsys_K_compact`, also in the norm topology,
  `hsys_K_compact_norm`) and 3.8(regular) (`hsys_regular_identity`) follow
  the text. The uniqueness of `v` is `hsys_regular_unique`
  (`theories/HsysRegularUnique.v`): two maps as in 3.6 agree at every
  point of `∂U(0, ρ)`. The positivity of `H^{n-1} ⌞ ∂U(0, ρ)` on non-empty
  relatively open subsets of `∂U(0, ρ)` (`hsys_sphere_open_positive`) is
  the assertion `H^m(A) > 0` for non-empty relatively open subsets `A` of
  an `m`-dimensional submanifold of class 1, made in the proof of Federer
  4.1.31(2), p. 390 (`submanifold_relative_open_hausdorff_nonzero`),
  applied to the sphere, an `(n - 1)`-dimensional submanifold of class 1
  of `R^n` for `ρ > 0` (`euclidean_origin_sphere_class_one`). The text's
  one-line justification is filled in as follows: `u = v` and `u = v'` at
  `H^{n-1}` almost all points of `∂U(0, ρ)`, and `v`, `v'` are continuous
  on `∂U(0, ρ)`; hence every point `x` of `∂U(0, ρ)` with `v(x) ≠ v'(x)`
  has a relatively open neighbourhood in `∂U(0, ρ)` that is `H^{n-1}`
  null, which contradicts the positivity.

## 3.10: statement form, Option R and the proof

The principal theorem is `hsys_3_10` (`theories/HsysStructure.v`). The proof
follows the text. The steps live in `theories/HsysStructureCutoff.v`,
`HsysStructureSets.v`, `HsysStructureArea.v`, `HsysStructureReduce.v`,
`HsysStructureDensity.v`, `HsysStructureRectifiable.v`,
`HsysStructureUpsilon.v` and `HsysStructureIdentities.v`.

- Option R (section 4.1 above): an additional conclusion is that `M` is
  countably `(H^n, n)` rectifiable (`is_countably_measure_m_rectifiable`,
  Federer 3.2.14(3)). Let `N = R^n ∖ ⋃_i F_i`, where the `F_i` are the
  closed sets of [Haj00, Theorem 12] on which `f` is Lipschitzian. Then
  `M ⊆ u[A] ⊆ ⋃_i f[F_i ∩ U(0, ρ)]`, since `f = u` on `U(0, ρ)`. This is a
  countable union of Lipschitzian images of bounded subsets of `R^n`
  (`hsys_structure_image_rectifiable`, `hsys_structure_M_rectifiable`).
- `hsys_3_10` takes a proof `hP` of `hsys_push_hypotheses u Du ρ` as an
  argument, because `μ_ρ = hsys_mu_measure hP` depends on it. The
  hypotheses follow from the others by
  `hsys_push_hypotheses_of_weak_solution`. The standing hypotheses of 3.1
  appear as in `hsys_theorem_4_7_statement`; `0 ≤ h` and `0 ≤ R_0` are
  kept but not used. The hypothesis (eq:structure:hyp) is stated on
  `U = U(0, 1)`.
- `θ : R^{n+1} → R` and `X : R^{n+1} → Hom(R^{n+1}, R^{n+1})` are total.
  The bound `θ ≥ n^{n/2}` and `X ∈ Ψ_κ` are asserted on `M`, and
  measurability is with respect to `H^n ⌞ M`. Here `θ = fine ∘ θ_0`
  (`hsys_structure_theta`) and `X = θ^{-1} Υ` (`hsys_structure_X`). One
  conclusion is added, needed by 4.1: `θ` is `H^n ⌞ M` summable. It follows
  from the first identity with `E = R^{n+1} ∖ B(0, R_0)`.
- `∫_{E ∩ M} … dH^n` and `∫_M … dH^n` are integrals with respect to
  `measure_restrict HN (E ∩ M)` and `measure_restrict HN M` (Federer
  2.4.10). The set `E` is Borel for the norm topology of `R^{n+1}`; this
  topology has the same Borel sets as the inner metric (`hsys_borel_TZ`).
  The condition `spt F ∩ B(0, R_0) = ∅` is written as
  `closure {F ≠ 0} ∩ {y : |y| ≤ R_0} = ∅`, and the proof uses it only
  through `F(y) = 0` for `|y| ≤ R_0`.
- The cut-off `ζ` is the radial cut-off of Federer 3.1.23 (see the header
  of `HsysStructureCutoff.v`). The conclusion `Df = Du` holds at every
  point of `U(0, ρ)`, not only almost everywhere, because `Dζ = 0` on the
  open ball.
- [Haj00, Theorem 12] enters through `hajlasz_theorem_12_closed_sets` and
  `hajlasz_theorem_12_area_nonnegative` / `_summable`, with
  `N = R^n ∖ ⋃_i F_i`; thus `A = P ∩ ⋃_i F_i` (`hsys_structure_A`).
- In (eq:structure:area), `ψ` is a function on `R^n`. The integral over
  `A` is the integral over `R^n` of `1_A ψ` (`hsys_structure_cut`). The
  sum over `A ∩ u^{-1}[{y}]` is the fibre sum of `1_A ψ`, namely
  `fibre_nonnegative_sum` or `fibre_numerical_integrand` (Federer
  2.1.1). The `L^n ⌞ A` measurability of `ψ` is stated as the `L^n`
  measurability of `1_A ψ`. `θ_0` is the extended-real `nonnegative_sum`,
  and `card` is `counting_measure`. On finite fibres, the sums defining
  `θ_0(y)` and `Υ(y)` are taken over `fset_set (A ∩ u^{-1}[{y}])`.
- The text applies (eq:structure:area) "to the coordinates of `Q`". This
  needs the summability of `Q_i |J u|`, which comes from
  `|Q_i| |J u| ≤ C |Du|^n` and (eq:structure:A) with
  `E = R^{n+1} ∖ B(0, R_0)` (`hsys_structure_Q_coordinate_area`). The
  coordinates are those of `hom_rank_one_base`.

## 3.1: Borel representatives

Paragraph 3.1 fixes Borel representatives of `u` and `Du`.
`hsys_borel_representatives` (`theories/HsysBorelRepresentatives.v`)
proves that they exist. It applies Federer 2.3.6 (`lusin_borel_version_metric`)
to `L^n ⌞ U`, which is Borel regular and finite. The maps `u` and `Du` are
`L^n ⌞ U` measurable through their coordinates (Federer 2.3.2(7), 3.1.4).
The representatives `ū`, `Dū` agree with `u`, `Du` at `L^n` almost all
points of `U`, and they again form a weak solution
(`hsys_weak_solution_almost_equal`). `Dū` is Borel for the norm topology
of `Hom(R^n, R^{n+1})`, as in `hsys_push_hypotheses`.
`hsys_4_7_of_borel` states that 4.7 for Borel `u` and `Du` implies
`hsys_theorem_4_7_statement`. The hypothesis on `|Du|^n ≤ κ |J u|` and the
conclusion `u ∈ L^∞(U(0, ρ), R^{n+1})` are transferred by
`hsys_distortion_almost_equal` and `hsys_essentially_bounded_almost_equal`.

## 4.6: the cut-off `φ`

`hsys_4_6_cutoff` (`theories/HsysRadialCutoff.v`) gives `φ`, its
differential field `Dφ` of class 1 and its gradient explicitly, with
`Dφ(y)(w) = w • grad φ(y)` (Federer 3.1.1). `spt φ` is the closure of
`{y : φ(y) ≠ 0}` (Federer 2.5.13); its compactness is an added conclusion.
Class `∞` is `norm_class_all_orders` (Federer 3.1.11). The norm is of
class `∞` on `R^{n+1} ∖ {0}` by Federer 5.2.10 with `λ = 1`; near `a` the
function `φ` is constant.

## 4.7: the proof after the lower mass bound

`hsys_4_7_from_lower_mass` (`theories/HsysBoundedTail.v`) is the proof of
4.7 from the choice of `W` onwards. 4.6 and the existence of a regular `ρ'`
(4.5) are not yet available. The lower mass bound is therefore a
hypothesis, in the form in which the proof uses it:
`μ_ρ' U(a, 1) ≥ c_0` whenever `a ∈ spt μ_ρ'`, `dist(a, K) > 1` and
`|a| - R_0 > 1`. Differences of form:

- `dist(a, K) > 1` is written as `|a - k| > 1` for `k ∈ K`, and `W` uses
  `{y : |y - k| ≤ 1 for some k ∈ K}` for `{y : dist(y, K) ≤ 1}`. For
  compact `K` these agree. `c_0 > 0` is arbitrary; the text's value
  `(4 n^{1/2} Γ_κ)^{-n} min {1, h^{-1}}^n` enters only through 4.6. The
  theorem assumes `ρ' ≤ 1` instead of `ρ' < 1`, and does not assume that
  `ρ'` is regular; regularity is used only by 4.6. It takes a proof `hP`
  of `hsys_push_hypotheses u Du ρ'`, as `hsys_3_10` does.
- In the packing argument the points `a_1, …, a_N` form a sequence. A
  maximal `N` exists (`ex_maxnP`) because `N ≤ μ_ρ'(R^{n+1}) / c_0`
  (`hsys_support_packing`, `theories/HsysBoundedPacking.v`).
- `γ = 1 - γ_0`, where `γ_0` is the cut-off of 4.6 for `t = R_1` and
  `s = R_1 + 1`. Thus `γ(τ) = 0` for `τ ≤ R_1` and `γ(τ) = 1` for
  `τ ≥ R_1 + 3/4`, hence for `τ ≥ R_1 + 1`. `ψ` is treated through its
  components `ψ_j(y) = γ(|y|) y_j` (`hsys_4_7_psi`,
  `theories/HsysBoundedPsi.v`). Class `∞` is proved for each component.
  "`Dψ` is bounded" is the bound `|Dψ_j(y)(e_i)| ≤ 1 + 2 (R_1 + 1)`, the
  form needed by `gt_7_5_vector_chain_rule_lp`.
- "The proof of [GT01, Lemma 7.5] applies to vector valued maps": the
  formal vector chain rule `gt_7_5_vector_chain_rule_lp` (GT2001) applies
  to scalar functions `f` of class 1 on `R^{n+1}`. It is applied to each
  `ψ_j`. It gives `w_j ∈ W^{1,n}(U(0, ρ'))` with
  `D_i w_j = Dψ_j(u)(Du(e_i))`, which is `Dw = Dψ(u) ∘ Du` in coordinates.
  The restriction of `u` to `U(0, ρ')` uses Giusti 10.3 and
  `gt_ball_lp_restriction` (`hsys_vector_sobolev_ball_restrict`).
- 4.7(alt) is `hsys_4_7_alt`. The step from
  `∫_{U(0,ρ') ∩ u^{-1}[R^{n+1} ∖ spt μ_ρ']} |Du|^n dL^n = 0` to
  `Du = 0` almost everywhere on that set is Federer 2.4.12
  (`nonnegative_integral_zero_almost_equal`).
- (7.45) is used through its consequence `gt_7_45_ball_zero_gradient_constant`
  (GT2001): a function in `W^{1,2}` of a ball whose weak gradient vanishes
  almost everywhere is almost everywhere constant. The components of `w`
  lie in `W^{1,n}(U(0, ρ'))`, so the proof first uses
  `L^n(U(0, ρ')) ⊆ L^2(U(0, ρ'))` (`hsys_lp_two_of_lp_n`): for `n > 2` this
  is Giusti 2003, section 3.4 (`giusti_3_4_finite_mass_lp_inclusion`), and
  for `n = 2` the spaces coincide. Convexity of the ball enters only
  through (7.45) on balls.
- `u ∈ L^∞(U(0, ρ), R^{n+1})` is `hsys_essentially_bounded`, as in
  `hsys_theorem_4_7_statement`. The bound
  `|u(x)| ≤ max {R_1 + 1, |c|}` holds at `L^n` almost all points of
  `U(0, ρ') ⊇ U(0, ρ)`.

## 3.6(1): statement form and proof

The principal theorems are `hsys_3_6_test` and `hsys_3_6_test_bounded`
(`theories/HsysSphereTest.v`). Their statements are
`hsys_3_6_test_statement` and `hsys_3_6_test_bounded_statement`
(`theories/HsysSphereTestStatement.v`). The steps live in
`theories/HsysSphereOmega.v`, `HsysSphereTestFunction.v`,
`HsysSphereTestIdentity.v` and `HsysSphereFubini.v`.

- A test function `ϱ ∈ D(J, R)`, `J = {s : 0 < s < 1}`, is a function
  `ϱ : R → R` of class `∞` (Federer 3.1.11) with `ϱ(s) = 0` whenever
  `s ∉ {s : a ≤ s ≤ b}`, for some `0 < a ≤ b < 1`. This is
  `spt ϱ ⊆ {s : a ≤ s ≤ b} ⊆ J`; the restriction of such a function to `J`
  is an element of `D(J, R)` in the sense of Federer 4.1.1, and every
  element of `D(J, R)` extended by `0` is such a function. The standing
  hypotheses of 3.1 are `2 ≤ n`, `0 ≤ h`, `hsys_weak_solution h H u Du` and
  the Borel measurability of `u` and `Du`; `0 ≤ h` is kept but not used in
  `hsys_3_6_test`.
- The equality 3.6(1) is stated as the existence of a number `A` that is
  the integral of both sides, with respect to `L^1 ⌞ J` and `L^n ⌞ U`
  (Federer 2.4.10). Thus both integrands are proved summable.
- `ω` (`hsys_sphere_omega`) satisfies `ω(t) = ∫_{sup {t, 0}}^1 ϱ dL^1` for
  `t ≤ 1`, the integral being taken over `{s : sup {t, 0} ≤ s ≤ 1}`; for
  `t > 1` the text's integral and `ω(t)` both vanish, since `t ≥ b`. The
  function `ω` is `P(1) - P(sup {t, 0})` for the primitive `P` of Federer
  3.2.33. The library constructs `P` for densities with values in
  `{s : 0 ≤ s ≤ 1}`, so it is applied to `(ϱ + C) / (2 C)`, where `C > 0`
  and `C ≥ sup im |ϱ|`. The derivative `ω'(t) = -ϱ(t)` is proved for every
  `t ∈ R`, not only for `t ∈ J`.
- The function `[x ↦ ω(|x|)]` is proved of class `∞` on `R^n`, and its
  restriction to `U` is used. Its support lies in the compact set
  `{x : |x| ≤ b} ⊆ U` (`hsys_omega_radial_support`).
- `g ∘ u ∈ W^{1,n}(U, R^{n+1})` with `D(g ∘ u) = Dg(u) ∘ Du` is
  [GT01, Lemma 7.5] applied to each coordinate `[y ↦ g(y)_j]`, whose
  derivative is bounded because `g ∈ C^1_c(R^{n+1}, R^{n+1})`
  (`hsys_compose_sobolev`). `ψ ∈ W^{1,n}_0(U, R^{n+1})` follows from
  [GT01, (7.18)] for the product with the cut-off `[x ↦ ω(|x|)]` of
  compact support in `U` (`gt_7_5_vector_cutoff_product`), and
  `ψ ∈ L^∞(U, R^{n+1})` from the boundedness of `ω` and `g`
  (`hsys_sphere_psi`).
- Testing 2.4(1) with `ψ` gives `hsys_sphere_three_integrals`. The first
  two integrals of the text form one integral there, the left side of
  2.4(1). The first integral is summable by Fubini's theorem below, and the
  second is the difference of the first and the left side of 2.4(1).
- Fubini's theorem, Federer 2.6.2(4), is applied to the product measure
  `(L^n ⌞ U) × (L^1 ⌞ J)` (Federer 2.6.1) and the function
  `[(x, s) ↦ χ(x, s) F(x) ϱ(s)]`, where `χ` is the characteristic function
  of `{(x, s) : |x| < s}` and `F` is the integrand of `Σ_s(Dg)` or of
  `τ_s(g)` (`hsys_sphere_fubini`). That set is the union over rational `q`
  of the rectangles `{x : |x| < q} × {s : q < s}`, hence measurable by
  Federer 2.6.2(2). The function is dominated by `|F(x) ϱ(s)|`, which is
  summable by Federer 2.6.4. The sections are identified through 3.4(2),
  which gives `Σ_s(Dg) = ∫_{U(0, s)} F dL^n`, or `τ_s(g) = ∫_{U(0, s)} F
  dL^n`, for `s ∈ J`, and through
  `ω(|x|) = ∫_{J ∩ {s : s > |x|}} ϱ dL^1` for `x ∈ U`. The latter follows
  from the formula for `ω`, since `{s : |x| ≤ s ≤ 1}` and
  `J ∩ {s : s > |x|}` differ by an `L^1` null set (`hsys_omega_section`).
- The text asserts the boundedness of `[J ∋ t ↦ Σ_t(Dg) - τ_t(g)]` without
  proof. The proof of `hsys_3_6_test_bounded` uses 3.4(2):
  `|Σ_t(Dg)| ≤ ∫ |Dg| dμ_t` and `|τ_t(g)| ≤ h n^{-n/2} ∫ |g| dμ_t`, and
  `∫ f dμ_t ≤ sup im f · ∫_U |Du|^n dL^n` for `f ∈ K(R^{n+1})` with
  `f ≥ 0` (`hsys_mu_sup_bound`). The continuity of this function belongs to
  the second part of 3.6 and is not proved here.
- `hsys_unit_ball_mass` (`HsysSphereTestFunction.v`) repeats the proof of
  `hsys_ball_finite_mass` of `HsysSpherePolar.v`, a file of another worker
  that was not registered when this part was written.

## 3.6, second part: statement form and proof

The principal theorem is `hsys_3_6_sphere` (`theories/HsysSphere.v`): for
`L^1` almost all `ρ ∈ J` there is `v` with `hsys_sphere_trace H u Du ρ v`.
`hsys_regular_above` (same file) is the first sentence of the proof of 4.7:
for `0 < ρ < 1` there is a regular `ρ'` with `ρ < ρ' < 1`. It has the form
of the hypothesis of `hsys_4_7_from_regular_radii`. The steps live in
`theories/HsysSpherePolar.v` (polar coordinates),
`HsysSphereIntegrand.v` (the integrand of `β_ρ` and `f_g`),
`HsysSphereContinuity.v` (continuity of `Σ_t(Dg) - τ_t(g)`),
`HsysSphereRegularise.v` ([GT01, Lemma 7.2] on `J`), `HsysSphereAe.v`
(3.6(sphere:ae)), `HsysSphereTrace.v` (`ũ` and [GMS98]),
`HsysSphereRepresentative.v` (`u = ũ` and `∫ |Du|^n < ∞` on almost all
spheres) and `HsysSphere.v` (the set `T` and the final paragraph). The
hypotheses are those of 3.6(1). The proof uses `hsys_3_6_test` and
`hsys_3_6_test_bounded` through `hsys_3_6_testP` and
`hsys_3_6_test_boundedP`.

- `f_g` is the total function `hsys_sphere_integral (hsys_sphere_integrand
  Du u g)`. Its value at `t` is the real part (`fine`) of the upper
  integral of the integrand over `H^{n-1} ⌞ ∂U(0, t)`. The text defines
  `f_g(t)` only when `∫_{∂U(0,t)} |Du|^{n-1} dH^{n-1} < ∞`. Where the
  integrand is summable, `f_g(t)` is its integral
  (`hsys_sphere_integral_value`); this holds for `L^1` almost all `t ∈ J`,
  which is all that is used. `β_ρ(g)` with `v = u` is `f_g(ρ)` by
  definition (`hsys_beta_sphere_integral`).
- The integration in polar coordinates [Fed69, 3.2.13] is used in the form
  `hsys_polar_ball`: if `G` is `L^n ⌞ U` summable with integral `a`, then
  `G` is `H^{n-1} ⌞ ∂U(0, r)` summable for `L^1` almost all `r ∈ J`, and
  `[r ↦ ∫_{∂U(0,r)} G dH^{n-1}]` is `L^1 ⌞ J` summable with integral `a`.
  It is applied to the integrand of the right side of 3.6(1), to
  `|Du|^n`, and to the characteristic function of `{x : u(x) ≠ ũ(x)}`.
- "Since `U` is bounded, `|Du|^{n-1}` is `L^n ⌞ U` summable": the text
  names no method; this is proved by the inequality
  `|A|^{n-1} ≤ 1 + |A|^n` on a measure of finite total mass
  (`hsys_hom_norm_pred_summable`). The later step "Since
  `H^{n-1}(S) < ∞`, Hölder's inequality [Fed69, 2.4.14] gives
  `∫_S |Du|^{n-1} dH^{n-1} < ∞`" follows the text
  (`hsys_hom_norm_pred_holder`): Federer 2.4.14
  (`holder_inequality_and_equality`) with the exponents `n/(n-1)` and
  `n`, applied to `|Du|^{n-1}` and the constant `1`. The finiteness of
  `H^{n-1}(S)` is `hsys_sphere_hausdorff_finite`.
- The inequality `|Du(x)(|x|^{-1} x)| ≤ |Du(x)|` of the last paragraph is
  used in the form `|F_g(x)| ≤ c |Du(x)|^{n-1}` for the integrand `F_g`
  of `β_ρ(g)` and `f_g`, where `c` bounds `|g|`
  (`hsys_sphere_integrand_bound`). It is used both for the summability of
  `f_g` and for the bound on `β_ρ(g)`.
- The text asserts without proof that `[J ∋ t ↦ Σ_t(Dg) - τ_t(g)]` is
  continuous. `hsys_Sigma_tau_continuous` proves this from 3.4(2), which
  gives `Σ_t(Dg) - τ_t(g) = ∫_{U(0,t)} Φ dL^n` with `Φ` `L^n ⌞ U`
  summable. Continuity in `t` follows from the absolute continuity of the
  integral (Federer 2.4.11) and
  `L^n(U(0, t) ∖ U(0, s)) = α(n) (t^n - s^n)` for `0 < s ≤ t`
  (`hsys_annulus_measure`). The boundedness is `hsys_3_6_test_bounded`.
- The step from 3.6(1) to 3.6(sphere:ae) follows the text. [GT01,
  Lemma 7.2] concerns open subsets of `R^n`; it is applied in `R^1`
  through the identification of `R` with `R^1` (Federer 2.6.5)
  (`hsys_gt_7_2_interval`). The regularisation of
  `w = [t ↦ Σ_t(Dg) - τ_t(g) - f_g(t)]` at `x` with radius `h` is
  `∫_J ϱ w dL^1` for the test function `ϱ(s) = ψ_h(x - s)`, where `ψ_h`
  is the mollifier of [GT01, (7.13)]. If the closed interval of radius `h`
  about `x` lies in `J`, then `ϱ` is a test function of the form used in
  `hsys_3_6_test_statement`, and the integral vanishes by 3.6(1) and the
  polar formula for its right side. The `L^1 ⌞ J` measurability of
  `[t ↦ Σ_t(Dg) - τ_t(g)]` follows from its continuity on the open set
  `J`, and its summability from its boundedness and `L^1(J) = 1`
  (`hsys_Sigma_tau_summable`). These facts are implicit in the text.
- `ũ` is not defined as a global object. The statements hold for every map
  `ũ` whose value at `x` is the approximate limit of `u` at `x` (Federer
  2.9.12, with the centred closed balls of 3.1.2) whenever this limit
  exists. Such a map exists by the axiom of choice
  (`hsys_approximate_representative`), and the proof of `hsys_3_6_sphere`
  takes one. "`ũ` is defined and continuous on `∂U(0, t)`" becomes
  `{within ∂U(0, t), continuous ũ}`. [GMS98, Chap. 2, Sec. 4.3, Lemma 1]
  (`gms_4_3_lemma_1_coordinate_holder`) is applied with `p = n`, centre
  `0`, radius `1` and `b = e_1`, to `u(x) • e_i` for each `i`, as in the
  text. For `L^1` almost all `t` it gives at every point of `∂U(0, t)` an
  approximate limit of each of these maps, and a local Hölder bound between
  approximate limits at points of `∂U(0, t)`. Hence `ũ` is continuous on
  `∂U(0, t)` coordinatewise (`hsys_trace_continuous`). `u = ũ` at `L^n`
  almost all points (Federer 2.9.13) is `hsys_representative_ae`.
- "`u = ũ` at `H^{n-1}` almost all points of `∂U(0, t)` for `L^1` almost
  all `t`" (`hsys_sphere_representative_ae`): the characteristic function
  `G` of `{x : u(x) ≠ ũ(x)}` has `L^n ⌞ U` integral `0`. By the polar
  formula, `[t ↦ ∫_{∂U(0,t)} G dH^{n-1}]` is nonnegative with integral
  `0`, hence vanishes for `L^1` almost all `t ∈ J` (Federer 2.4.12,
  `nonnegative_integral_zero_almost_equal`). For such `t`, `G = 0` at
  `H^{n-1}` almost all points of `∂U(0, t)` by the same lemma. The text
  states this conclusion in one sentence.
- The countable family of the last paragraph is `hsys_C1c_separable`
  (2.2). The set `T` is the intersection of the sets of 3.6(sphere:ae)
  for `g_1, g_2, …` (Federer 2.1.2, countable unions of null sets) with
  the three sets of the preceding paragraph.
- The final continuity argument is `hsys_sphere_extend`. For
  `X(g) = Σ_ρ(Dg) - τ_ρ(g) - β_ρ(g)` it proves the linearity
  `X(g - g') = X(g) - X(g')`, the bound `|X(g)| ≤ C · sup im(|g| + |Dg|)`,
  and `X(g_k) = 0` for every `k`. Hence `|X(g)| ≤ C ε` for every `ε > 0`.
  The bound combines
  `|Σ_ρ(Dg)| ≤ μ_ρ(R^{n+1}) sup |Dg|` (`hsys_3_4_2_Sigma_sup`),
  `|τ_ρ(g)| ≤ h n^{-n/2} μ_ρ(R^{n+1}) sup |g|` (`hsys_3_4_2_tau_sup`) and
  `|β_ρ(g)| ≤ sup |g| ∫_S |Du|^{n-1} dH^{n-1}`, as in the text. The
  linearity of `Σ_ρ` is `hsys_Sigma_value_sub` (`theories/HsysPushLinear.v`);
  that of `τ_ρ` is `hsys_tau_sub` (`theories/HsysSphere.v`), and that of
  `β_ρ` follows from the additivity of the integral. The text speaks of
  continuous dependence on `g` and leaves these steps implicit.
- `β_ρ(g)` is taken with `v = ũ`. It equals `f_g(ρ)` because `u = ũ` at
  `H^{n-1}` almost all points of `S` (Federer 2.4.10). The integrand with
  `v = ũ` is not shown to be Borel: its integral is identified through the
  almost-everywhere equality with the integrand for `v = u`
  (`measure_integral_almost_equal`).
- `hsys_regular_above`: the set `{ρ' : ρ < ρ' < 1}` has `L^1` measure
  `1 - ρ > 0` (Federer 2.5.17), so it is not contained in the `L^1` null
  set `J ∖ {ρ' : ρ' is regular}`.

## 4.6: statement form and proof

`hsys_4_6` (`theories/HsysLowerMass.v`); the functionals of the proof are
in `theories/HsysLowerMassFunctionals.v`, the estimates and the
application of 4.1 in `theories/HsysLowerMassBound.v`, auxiliary facts in
`theories/HsysLowerMassSetup.v`, and the linearity of `Σ_ρ` and `τ_ρ` in
`theories/HsysPushLinear.v`.

- Statement. The hypotheses of 3.1 are those of `hsys_3_10`, with the
  proof `hP` of `hsys_push_hypotheses u Du ρ` that defines `μ_ρ`. "`ρ`
  is regular" is `0 < ρ < 1` together with a map `v` satisfying
  `hsys_sphere_trace H u Du ρ v` (the definition `hsys_regular`), and
  `K_ρ = hsys_K v ρ`. `dist(a, K_ρ) ≥ r` is written as `r ≤ |a - k|` for
  `k ∈ K_ρ`; the two are equivalent. `min {r, h^{-1}}` with
  `h^{-1} = ∞` for `h = 0` is `hsys_min_inv r h`. `Γ_κ` is `hsys_Gamma n κ`,
  the constant `hsys_dgpr_constant` of 4.1 for `d = n + 1`,
  `λ = (2κ²)^{-1}` and `Λ = 1`. The conclusion is an inequality in the
  extended reals.
- `f(t)` is the real number `μ_ρ U(a, t)` (`hsys_lower_mass_f`); `μ_ρ` is
  finite by 3.4. `f(t) > 0` follows from `a ∈ spt μ_ρ` by the
  characterisation of the support (Federer 2.2.1).
- The estimate leading to 4.4(ode:hyp) is `hsys_lower_mass_step`. It holds
  for every `t < s` such that (lower-mass:away) holds on `U(a, s)`. The
  proof of `hsys_4_6` applies it for `0 < t < s ≤ r`.
- The integral `∫_M θ g • X(grad φ) dH^n` in `ν(g)` is the upper integral
  of Federer 2.4.2, as for `Σ_ρ` and `τ_ρ`. For `g ∈ K(R^{n+1}, R^{n+1})`
  the text uses `∫_M θ g • X(grad φ) dH^n = Σ_ρ(Dφ · g)` inside the
  computation of `ζ(Dg)`. The formal proof states this identity
  separately (`hsys_lower_mass_nu_integral`). It applies
  3.10(structure) to `Dφ · g` with 2.1(rank-one); the identity also gives
  the summability of the integrand. `Dφ · g ∈ K(R^{n+1}, Hom(R^{n+1},
  R^{n+1}))` holds because `Dφ` is continuous and `Dφ(y) = 0` for
  `y ∉ spt φ` (`hsys_lower_mass_rank_one_KH`).
- The text calls `ζ` and `ν` linear. The formal proof needs only the
  linearity of `ν` (`hsys_lower_mass_nu_linear`). It follows from the
  identity above and the linearity of `Σ_ρ` and `τ_ρ` on `K`
  (`hsys_Sigma_value_add`, `hsys_tau_value_add` and the scale lemmas).
  These come from the integral representations of 3.4(2) (Federer 2.4.4).
- "Suppose `g ∈ D(R^{n+1}, R^{n+1})`": `hsys_lower_mass_divergence`
  proves `ζ(Dg) = -ν(g)` for every `g ∈ C^1_c(R^{n+1}, R^{n+1})`. It is
  applied to the test maps of 4.1 through `hsys_test_C1c` and the
  uniqueness of differentials (Federer 3.1.1).
- (lower-mass:rep) (`hsys_lower_mass_rep`): the integral over
  `M ∩ U(a, s)` is the integral with respect to `H^n ⌞ (U(a, s) ∩ M)`.
  It follows from 3.10(structure) for `φ F` and `φ = 0` off `U(a, s)`.
- The bound of `ν(g)` (`hsys_lower_mass_nu_bound`). The inequality
  `|g • X(grad φ)| ≤ |grad φ|` on `M` combines `‖X(y)‖ = σ_1(X(y)) ≤ 1`
  (2.8, `hsys_sv_one`) with the Cauchy–Schwarz inequality.
  `∫_{M ∩ {y : t < |y - a| < s}} θ dH^n` is taken as the integral over
  `M` of `θ` times the indicator of `E = {y : t < |y - a| < s}`. By
  3.10(structure) for the Borel set `E`, this integral equals `μ_ρ(E)`.
  Since `U(a, t)` and `E` are disjoint subsets of `U(a, s)`,
  `μ_ρ(E) ≤ f(s) - f(t)`. The text leaves this step implicit.
  3.4(stress:bounds) gives `|τ_ρ(φ g)| ≤ h n^{-n/2} ∫ |φ g| dμ_ρ`; then
  `∫ |φ g| dμ_ρ ≤ ∫ φ dμ_ρ ≤ f(s)`.
- "Hence `ν` satisfies 4.1(DGPR:sup), and, by 4.1,
  `‖ν‖(R^{n+1}) ≤ …`": `hsys_4_1_bound` takes the bound of `ν(g)` for
  `|g| ≤ 1` directly. It yields 4.1(DGPR) with this bound in place of
  `‖ν‖(R^{n+1})`, so the intermediate statement on `‖ν‖` does not appear.
  `hsys_4_1_bound` takes the composite of (lower-mass:rep) and
  `ζ(Dg) = -ν(g)`: `∫ ϑ Dg • X d(H^n ⌞ (U(a, s) ∩ M)) = -ν(g)` for the
  test maps `g`.
- Hypotheses of 4.1 that the text leaves implicit: `M ∩ U(a, s)` is Borel,
  has finite `H^n` measure and is countably `(H^n, n)` rectifiable
  (Option R) as a subset of `M`. The function `φ θ` is
  `H^n ⌞ (U(a, s) ∩ M)` summable, being measurable (`φ` is continuous,
  `θ` measurable by 3.10) and dominated by `θ` there
  (`hsys_restrict_dominated_summable`). `X` is measurable with respect to
  the restricted measure.
- `H^n(M ∩ U(a, s)) ≤ n^{-n/2} f(s)` is obtained as
  `n^{n/2} H^n(M ∩ U(a, s)) ≤ ∫_{M ∩ U(a,s)} θ dH^n = f(s)` (Federer
  2.4.4). The inequality `∫_{M ∩ U(a,s)} φ θ dH^n ≥ f(t)` is obtained by
  comparing `φ θ` with `θ` times the indicator of `U(a, t)` and applying
  3.10(structure) to `U(a, t)`. The powers `f(s)^{1/n}` and
  `H^n(…)^{1/n}` are `real_power` (Federer 2.4.12).
- Last sentence. With `c = 2 n^{-1/2} Γ_κ` and `b = h n^{-n/2} / 2`, the
  proof uses `2 n c = 4 n^{1/2} Γ_κ` and, for `h > 0`, the inequality
  `(2 b c)^{-1} ≥ (4 n^{1/2} Γ_κ)^{-1} h^{-1}` instead of the value of
  `(2 b c)^{-1}` (`hsys_lower_mass_constants`). For `h > 0` it applies
  `hsys_ode`, the case `b > 0` of 4.4. For `h = 0` it applies
  `hsys_ode_b0`, the case `b = 0` of 4.4.

## 4.7: assembly

`hsys_4_7_from_regular_radii` (`theories/HsysBounded.v`) takes the first
sentence of the proof ("By 3.6 there is a regular `ρ'` with
`ρ < ρ' < 1`") as a hypothesis. The hypothesis is stated for Borel
representatives `u`, `Du` with the hypotheses of 3.1. The hypothesis is
`hsys_regular_above` (second part of 3.6, `theories/HsysSphere.v`), and
Theorem 4.7, `hsys_theorem_4_7 : hsys_theorem_4_7_statement`
(`theories/HsysTheorem47.v`), is the application of
`hsys_4_7_from_regular_radii` to `hsys_regular_above`. The rest follows
the text. `K = K_ρ'` is compact (`hsys_K_compact_norm`), and `c_0` is
`(4 n^{1/2} Γ_κ)^{-n} min {1, h^{-1}}^n > 0`. 4.6 with `r = 1` gives the
lower mass bound: `dist(a, K) > 1` gives `1 ≤ |a - k|` for `k ∈ K`, and
`|a| - R_0 > 1` gives `1 ≤ |a| - R_0`. The proof concludes with
`hsys_4_7_from_lower_mass` and `hsys_4_7_of_borel`; the proof
`hP` of `hsys_push_hypotheses u Du ρ'` comes from
`hsys_push_hypotheses_of_weak_solution`.
