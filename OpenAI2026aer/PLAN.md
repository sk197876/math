# Plan: formalisation of “Almost-everywhere regularity of stationary integral varifolds”

Source: OpenAI, *Almost-everywhere regularity of stationary integral varifolds*,
OpenAI Math Release preprint, 23 September 2026, 77 pages; folder
`preprints/Almost-everywhere-regularity-of-stationary-integral-varifolds-September-23-2026/`
of the repository `openai/math` (`paper.pdf`, TeX sources in `build/`). Bare numbers
such as 2.4 or 7.3 refer to the items of this manuscript; its theorems, lemmas,
propositions, corollaries and remarks share one counter in each section. The plan
was prepared on 11 December 2026 from a reading of the manuscript and a survey of
`Federer1969/`, `Allard1972/`, `Kolasinski2026hor/`, `GT2001/`, `Giusti2003/`,
`Grafakos2014/`, `Whitney1934/`, `Federer1959/` and `DPGPR2026/`.

Sections 1–3 and 7–9 of the manuscript were read in full. Of sections 4–6 only the
statements, the citations and the passages around the citations were read. The
correctness of the manuscript was not checked; see section 6.

## 1. The target

Theorem 1.1. Suppose `m` and `n` are positive integers, `U` is an open subset of
`R^{m+n}`, `V ∈ IV_m(U)`, and `δV = 0`. Then `H^m(Sing V) = 0`.

Here `Sing V = spt‖V‖ ∖ Reg V`, and `Reg V` consists of those `p ∈ spt‖V‖` for
which there are an open neighbourhood `W ⊆ U` of `p`, an `m` dimensional
submanifold `Σ` of class `∞` of `R^{m+n}` with `h(Σ, ·) = 0`, and a positive
integer `q` with `V ⌞ (W × G(m+n, m)) = q v(W ∩ Σ)`.

Corollary 1.2. Suppose `V` is an integral `m` varifold in `R^{m+n+1}` with
`spt‖V‖ ⊆ S^{m+n}` and `δV(g) = 0` whenever `g` is a field of class 1 with
`g(x) • x = 0` for `x ∈ S^{m+n}`. Then `H^m(Sing_S V) = 0`, where regularity
refers to minimal submanifolds of the sphere.

In Rocq the statements use Allard's notions as formalised in `Allard1972/`
(`is_integral_varifold`, `is_stationary_in`, the first variation of 4.2, the
mean curvature of 2.5) and Federer's submanifolds of class `∞` (3.1.19). The
manuscript describes `V` by a countably `m` rectifiable set `E` and a locally
`H^m` summable multiplicity `θ`; the two descriptions agree by [All72, 3.5(1)],
and one bridge lemma records this. Both statements carry the hypotheses of the
manuscript and no additions.

Theorem 1.1 is the target of the subproject, which is complete when 1.1 is
proved. Corollary 1.2 is added afterwards (decision of 11 December 2026).

## 2. Layout

| Folder (logical name) | Content | Reads |
| --- | --- | --- |
| `OpenAI2026aer/` (new) | the manuscript: 2.1–2.10, 3.1, 4.1–4.3, 5.1–5.5, 6.1–6.4, 7.1–7.5, 8.1–8.4, 1.1, 1.2; Brouwer's fixed point theorem as a supporting lemma of 4.1 | Federer, Allard, MK2, GT2001, Giusti2003, Grafakos2014, Whitney1934, Federer1959, DPGPR2026, and the two folders below |
| `CalderonZygmund1952/` (new) | Calderón–Zygmund [CZ52], Chapter I, Lemma 1 for `p = 1` and the argument of Lemma 2 for `p = 1` and the kernels `D_i D_j Φ` | Federer, Giusti2003, GT2001, Grafakos2014 |
| `HytonenKairema2012/` (new) | Hytönen–Kairema [HK12], the adjacent dyadic systems of p. 2 in `R^n` | Federer, Giusti2003 |
| `Allard1972/` (not written by this subproject) | 4.6(2), 4.6(3), needed in 7.5 | Federer |

Every new folder follows `CONVENTIONS.md`: logical name equal to the folder
name, `theories/`, `tests/Assumptions.v`, `docs/` with `divergences.md`,
`blueprint/` and `Makefile` (`include ../tools/source_subproject.mk`). The folder name `OpenAI2026aer` (author, year,
initials of the title) was confirmed on 11 December 2026.

`Allard1972/` is being worked on by Codex (11 December 2026). This subproject
reads it and does not write in it.

The first step is a probe file importing Allard1972, MK2, GT2001, Giusti2003 and
Grafakos2014 together, as in `Kolasinski2026hsys/PLAN.md`, section 2: the folders
are compiled against different Federer build trees.

## 3. Dependency graph of the manuscript

```
section 2 (2.1–2.10) ──► 3.1 (statement) ◄── sections 4, 5, 6 (proof, induction on Q)
        │                      │
        ▼                      ▼
section 7 (7.1–7.5) ──► section 8 (8.1–8.4) ──► 1.1 ──► 1.2 (section 9)
```

| Item | Content | Uses | External input |
| --- | --- | --- | --- |
| 2.1 | monotonicity and mean value | | [All72, 5.1(1)–(3)]; the manuscript rederives it and compares [All87, Theorem 9] |
| 2.2 | first variation in normal coordinates of a graph `S` of class `J` | | [All72, 2.5, 4.2], nearest point projection ([Fed59, 4.1, 4.8], MK2 section 3) |
| 2.3 | Jacobian of the projection, integer counts `N`, measures `M, B, D, L, Λ, τ` | 2.2 | Federer 3.2.19, 3.2.20 |
| 2.4 | scalar potential estimate (weak `L^1`, distributional) | | [CZ52, Chapter I, Lemmas 1 and 2], Federer 5.2.5–5.2.11, mollification |
| 2.5, 2.6 | scalar mass, propagation of the integer | 2.2–2.4 | |
| 2.7 | configurations, higher moments, support heights | 2.1, 2.5 | |
| 2.8–2.10 | Gaussian weights, Gaussian mass identity, height tests | 2.1–2.3 | |
| 3.1 | signed-excess estimate | sections 4–6 | |
| 4.1 | contact measure on the entrance boundary | | Brouwer's fixed point theorem on the probability simplex, proved from Federer 4.1.14–4.1.16, 4.1.18 (the manuscript cites [Mil78, Theorem 2]); heat potential on a flat torus; weak compactness of probability measures |
| 4.2 | localisation of the signed source | 4.1 | |
| 4.3 | separated configurations | 3.1 for `q < Q`, 2.7, 4.1, 4.2 | Federer 2.8.14 |
| 5.1–5.5 | bottom boundary, future envelope, initialisation, barrier with finitely many mergers, bands of levels | section 2, 4.1–4.3 | Whitney's partition (method of [Whi34]) |
| 6.1 | ordered witness scales | 5.2–5.5 | |
| 6.2 | controlled-density fraction | 6.1, 5.4 | [HK12, p. 2] |
| 6.3 | dyadic packing | | |
| 6.4 | charging the contact measure | | Federer 2.8.4 |
| 7.1 | minimal fits and their compatibility | 3.1, section 2 | minimal surface system for graphs of small gradient, interior estimates; method of [BDLF25, sections 2, 6.3–6.4] |
| 7.2 | a failed fit forces separation | 7.1, 2.4, 2.7 | [CZ52] again through 2.4; method of [All87, Lemma 31] |
| 7.3 | glued centre of class `J` | 7.1, 7.2 | Whitney partition (Federer 3.1.13) |
| 7.4 | weights up to the boundary | 7.3, 3.1 | |
| 7.5 | regularity when the height vanishes | 7.3 | [All72, 4.6(3)], Federer 4.1.4, 5.2.15 and MK2 for the smoothness of minimal graphs |
| 8.1–8.3 | collar estimate, frequency inequalities, inward bootstrap | 3.1, 7.3, 7.4, section 2 | |
| 8.4 | vanishing height at a typical point | 8.1–8.3 | |
| 1.1 | completion | 7.5, 8.4 | Federer 3.2.19, 2.9.9, 2.9.13, [All72, 3.4, 3.5(1), 5.1(2)] |
| 1.2 | round spheres | 1.1 | Federer 3.2.20, 3.2.22, 3.2.23, 2.10.25 |

The rows for sections 4–6 record only what the statements and citations show.
The blueprint replaces them by an exact table. The references between the items
of the manuscript and between the items of the blueprint, extracted from the
TeX sources, are in `docs/dependencies.md` (diagrams and tables; generated by
`tools/depgraph.py`).

## 4. References to Simon replaced by references to Federer

The manuscript cites Simon's notes of 2018. Their numbering differs from that of
the 2014 edition; the locators below were checked against the 2018
text. Federer's items are cited by their numbers.

| Place | Simon 2018 | What is used | Replacement | Possible |
| --- | --- | --- | --- | --- |
| 2.3, proof | Chapter 3, (2.5) | area formula on a rectifiable set with multiplicity | Federer 3.2.20, with 3.2.19 for the approximate Jacobian | yes |
| 4.3, proof | Chapter 1, Lemma 4.5 | Besicovitch: bounded set, one ball at each point, bounded radii, bounded multiplicity | Federer 2.8.14, with 2.8.9 for `R^m` | yes; Simon gives no proof and refers to Federer |
| 6.4, proof | Chapter 1, Lemma 3.4 | disjoint selection; every ball meets a selected ball of at least half its radius | Federer 2.8.4 with `τ = 2`; 2.8.5 for the enlargements | yes; 2.8.4 states the blocking property itself |
| 1.1, completion | Chapter 3, Definition 1.7, Remark 1.8, Theorem 1.9 | approximate tangent planes and densities at almost all points; convergence of the dilated varifolds; density of `{θ ≠ Q}` | Federer 3.2.16, 3.2.19, 2.8.18, 2.9.9, 2.9.13; [All72, 3.4, 3.5(1)] for the dilated varifolds | yes, with Allard for the varifold limit |
| 1.2, proof | Chapter 3, §2, (2.4)–(2.6) | area formula for the cone over the varifold | Federer 3.2.20, 3.2.22, 3.2.23 | yes |
| 1.2, proof | Chapter 2, §1, Theorem 1.10 | `∫ H^m(A ∩ f^{-1}{r}) dr ≤ c H^{m+1}(A)` for `f = [z ↦ |z|]` | Federer 2.10.25 | yes; the same statement |
| 7.5, proof | Chapter 8, Theorem 4.1 (“compare”) | constancy of the multiplicity on a connected submanifold | [All72, 4.6(3)]; Federer 4.1.4 in a chart | no: Federer's book has no varifolds. Allard is the source |
| Introduction | Chapter 5, Theorem 6.1, Corollary 6.3, Remark 6.4; [Sim83] | Allard's regularity theorem, an open question | [All72, section 8] | no: background of 1972 and later, not used in any proof |

All seven replacements needed in proofs are available in `Federer1969/`
(`federer_2_8_4`, `federer_2_8_14`, `federer_2_10_25`, `federer_2_9_9`,
`federer_2_9_13`, `federer_3_2_19`, `federer_3_2_20`, `federer_3_2_22`,
`federer_3_2_23`, 4.1.4) and `Allard1972/` (3.4, 3.5(1), 5.1), except
[All72, 4.6(3)]. The derivation of the typical-point hypotheses from these items
follows the lemma on the hypotheses at almost every point in
`hor.tex` (section “The main theorem”).

## 5. External results

### 5.1 Available

- Federer: 2.8.4, 2.8.5, 2.8.9, 2.8.14, 2.8.18, 2.9.8, 2.9.9, 2.9.12, 2.9.13,
  2.10.25, 3.1.1, 3.1.13, 3.1.14, 3.2.3, 3.2.13, 3.2.16, 3.2.19, 3.2.20, 3.2.22,
  3.2.23, 4.1.2, 4.1.4, 4.1.7, 4.1.14–4.1.16, 4.1.18, 4.1.20, 5.1.1, 5.1.9,
  5.2.1–5.2.15.
- Allard1972: varifolds, weak topology and compactness 2.6(2), 2.5, 2.7, 2.8,
  3.1–3.5, 4.2, 4.3, 4.6(1), 4.10(1), 5.1(1)–(4). Several items are formalised
  for `M = U = R^n`; the probe of step 1 determines which statements must be
  extended to varifolds in an open set.
- Kolasinski2026hor (library `MK2`): reach and normal bundle of a graph
  (section 3), height controls tilt (section 4), second-order elliptic systems
  (sections 6, 7), and files on comparison graphs solving the minimal surface
  system and on the regularity of the area integrand. These serve 2.2, 2.7, 7.1
  and 7.5.
- GT2001: weak derivatives, Sobolev spaces, mollification, potential estimates
  (section 7.8), Morrey and Poincaré inequalities.
- Giusti2003: Theorem 2.10, the Calderón–Zygmund cube decomposition with
  half-open dyadic cubes (`giusti_2_10_calderon_zygmund`).
- Grafakos2014: Fourier transform, inversion, Theorem 2.2.14 (Parseval).
- Whitney1934, Federer1959 (4.1, nearest points and reach), DPGPR2026 (Euclidean
  heat kernel).
- MathComp-Analysis: `banach_fixed_point`.

### 5.2 To be formalised

**(A) Calderón–Zygmund [CZ52], Chapter I, Lemmas 1 and 2** (pp. 91–95 of 55
pages), in `CalderonZygmund1952/`. Used in 2.4 and, through 2.4, in 7.2.

- Lemma 1 for `p = 1`: for `0 ≤ f ∈ L^1(R^m)` and `y > 0`, non-overlapping cubes
  `I_k` with `y ≤` mean of `f` over `I_k` `≤ 2^m y`, with `f ≤ y` almost everywhere
  off `⋃ I_k`, and `|⋃ I_k| ≤ y^{-1} ∫ f`. This is derived from
  `giusti_2_10_calderon_zygmund`. The rearrangement function `β^f` of the printed
  statement is not needed.
- Lemma 2, the argument for `p = 1`: `f = h + g`, the `L^2` bound for `h`, the
  cancellation of `g` off the doubled cubes, and Chebyshev's inequality. It is
  formalised for the kernels `D_i D_j Φ`, where `Φ` is the fundamental solution
  of the Laplace operator on `R^m`. The `L^2` bound comes from Grafakos 2.2.14 and
  the multiplier `[ξ ↦ ξ_i ξ_j |ξ|^{-2}]`; the cancellation uses
  `|D D_i D_j Φ(x)| ≤ C |x|^{-m-1}`.
- Not needed: the general kernels `Ω`, the truncations and their convergence, the
  case `p > 1`, Theorem 1, and Chapters II and III.

Planned divergence: the kernel is `D_i D_j Φ` and not a general homogeneous
kernel with the Dini condition of [CZ52].

**(B) Brouwer's fixed point theorem, from Federer** (decision of 11 December
2026; the manuscript cites [Mil78, Theorem 2]). Used in 4.1. Federer's book does
not state the theorem. It is proved in `OpenAI2026aer/` as a supporting lemma of
4.1, and `docs/divergences.md` records the change of source. Milnor's note is not
formalised.

- No retraction. Suppose `1 ≤ n`, `B = B(0,1) ⊆ R^n`, and `r : R^n → R^n` is
  Lipschitzian with `r[B] ⊆ Bdry B` and `r(x) = x` for `x ∈ Bdry B`. Set
  `T = E^n ⌞ B`. Then `T` is flat by 4.1.18, and `spt r_# T ⊆ Bdry B` by 4.1.14
  (`current_compact_lipschitz_image_support`). Since `L^n(Bdry B) = 0`,
  `r_# T = 0` (`current_top_flat_null_support`, from 4.1.18). Since
  `spt ∂T ⊆ Bdry B` and `r` agrees with the identity there,
  `∂T = r_# ∂T = ∂ r_# T = 0` by 4.1.15
  (`current_flat_lipschitz_support_agreement`) and 4.1.14
  (`current_lipschitz_pushforward_boundary`). This contradicts
  `∂T(ω) = L^n(B)` for a form `ω` with `dω = dx_1 ∧ … ∧ dx_n` near `B`.
- Lipschitzian maps. If `g : B → B` is Lipschitzian without fixed point, then
  `r(x) = x + t(x)(x − g(x))`, with `t(x) ≥ 0` and `|r(x)| = 1`, is such a
  retraction: `t(x)` is the larger root of a quadratic polynomial whose
  discriminant is positive on `B`, since `|x| = 1` and `x • (x − g(x)) = 0` imply
  `g(x) = x`. The extension of `r` to `R^n` is Federer 2.10.43.
- Continuous maps. A continuous `f : B → B` without fixed point has
  `inf { |x − f(x)| : x ∈ B } > 0` and is uniformly approximated by Lipschitzian
  maps `B → B` (mollification of `f` composed with the nearest point retraction
  onto `B`; the values stay in the convex set `B`).
- The probability simplex. For a continuous map `f` of the simplex `Δ` into
  itself, apply the theorem to `f ∘ ρ` on a ball of the hyperplane containing
  `Δ`, where `ρ` is the nearest point retraction onto `Δ` of Federer 4.1.16
  (`euclidean_convex_nearest_map_exists`). A fixed point `x` lies in `Δ`, hence
  `ρ(x) = x` and `f(x) = x`.

All ingredients are in `Federer1969/`. Rough size: about ten files.

**(C) Hytönen–Kairema [HK12], p. 2**, in `HytonenKairema2012/`. Used in 6.2.
Only the remark of the introduction is used: the `3^n` systems
`D^t = { 2^{-k}([0,1)^n + j + (−1)^k t) : k ∈ Z, j ∈ Z^n }`, `t ∈ {0, 1/3, 2/3}^n`,
are nested, and every ball `B` lies in `(9/10) Q` for a cube `Q` of one system
with `diam Q ≤ C diam B`. The paper states this without proof and attributes it
to Garnett–Jones and Christ. None of its theorems is needed. The formalisation is
one Euclidean lemma with a new proof, following the sketch in the proof of 6.2.
Giusti2003's dyadic cubes give the case `t = 0`.

**(D) Allard [All72, 4.6(2), 4.6(3)]**, in `Allard1972/` (blueprint entries
`al:4.6(2)`, `al:4.6(3)`; not formalised on 11 December 2026). Used in 7.5.
Allard's regularity theorem needs the same items, and Codex is working on
`Allard1972/`. This subproject does not formalise them; 7.5 takes
[All72, 4.6(3)] from `Allard1972/` when it is there. The probe of step 1 also
lists the items of `Allard1972/` that are needed for varifolds in an open set
`U` and exist only for `U = R^n`; the list goes to the Allard work.

**(E) Analysis asserted in the manuscript without a source.** The blueprint
assigns each of these a source or a proof.

- Heat kernel on a flat torus, its smoothing of signed measures, and the
  zero-mean inverse of the Laplace operator (4.1). The manuscript uses Fourier
  series, which the library lacks; the periodised Euclidean kernel of DPGPR2026 is
  the alternative.
- Weak compactness of probability measures on a compact set and uniform
  convergence of potentials (4.1).
- Solvability and interior estimates for the minimal surface system and its
  linearisation at graphs of small gradient (7.1); Neumann series, Sobolev
  embedding and contraction arguments there.
- The gluing of local fits into a function of class `J` (7.3).
- The logarithmic-scale ordinary differential inequalities of 5.2–5.5 and
  8.2–8.3.
- For 1.2: stationarity of the cone over a varifold that is stationary in the
  sphere.

### 5.3 Cited but not used in the deduction

[BDLF25, Theorems 1.2 and 1.3] (higher-order rectifiability), [Men13, Theorem
3.6], [Kol26], [BDD25], [CS07], [All87, Theorems 9 and 23, Lemma 31], [Whi34]
(method only), [Mil78, Theorem 2] (replaced, see 5.2(B)), [OpenAI, Solomon–Yau,
Lemma 6.1], and the citations of the introduction. None is formalised. In particular the proof does not use the
rectifiability of class `∞` of Brena, De Lellis and Franceschini; the centre of
7.3 has finite order `J ≥ 6`.

## 6. State of the source

The manuscript is a preprint without referee report or formal verification. Its
proofs are terse. Sections 4–6 work with asymptotic relations (`o(1)`, `≪`,
`T^{o(1)}`, the iterated exponentials `F_Q`), with constants “fixed” in an order
that is partly implicit, and with phrases such as “harmless cutoff errors can be
absorbed”. Several statements (2.5, 2.7, 5.3, 5.4, 6.2) contain parts of their
own setting.

The formalisation therefore begins with a LaTeX blueprint in Federer's and
Allard's notation, written by the rules of the mathematical-writing guide. It
states every item with all quantifiers, fixes the order of the constants,
replaces the asymptotic relations by inequalities, and matches every step to a
Federer item, a library declaration or a new lemma. The blueprint is also the
first complete check of the argument. A gap found there is reported and stops
the Rocq work on the items depending on it.

## 7. Order of work

1. Scaffolding of the three new folders; probe of the build trees; top-level
   `README.md` row.
2. Blueprints of (A), (B), (C), and Rocq work on them. They are independent of
   the manuscript and of each other (at most two agents at a time; instruction of 11 December 2026).
3. Blueprint of sections 2 and 3 of the manuscript: setting, definitions of
   `N, M, B, D, L, Λ, τ`, statement of 3.1 with explicit constants.
4. Blueprint of sections 7 and 8 with 3.1 as a hypothesis. This shows what is
   needed of 3.1.
5. Blueprint of sections 4–6 (proof of 3.1).
6. Rocq, in the order: section 2; sections 7 and 8 with 3.1 as a hypothesis;
   sections 4–6; assembly of 1.1; assumptions audit; `docs/`.
7. After 1.1: blueprint and Rocq for section 9 (Corollary 1.2).

The statement “3.1 implies 1.1” of step 6 is an internal lemma. It is not listed
in `tests/Assumptions.v` or `README.md`; the only principal theorem is the
unconditional 1.1 (decision of 11 December 2026).

Rough size. (A): a few dozen files. (B): about ten. (C): about ten. The manuscript: 77 pages of compressed argument; it is larger than
`Kolasinski2026hor/` (488 files), and sections 4–6 account for more than half.

## 8. Decisions

Taken on 11 December 2026:

- The folder name is `OpenAI2026aer`.
- Brouwer's theorem is proved from Federer (5.2(B)); Milnor's note is not
  formalised.
- `Allard1972/` is left to the work in progress there (5.2(D)).

- Corollary 1.2 is not part of the first milestone. The subproject is complete
  when 1.1 is proved; 1.2 follows afterwards (step 7). Its proof needs objects
  that 1.1 does not: varifolds on the sphere that are stationary with respect to
  fields tangent to the sphere (`Allard1972/` formalises the first variation for
  `M = R^n`), regular points relative to the sphere, the cone over a varifold and
  its stationarity, and the slicing by Federer 2.10.25.
- While 3.1 is unproved, “3.1 implies 1.1” stays an internal lemma, with 3.1 as
  a hypothesis (a named `Prop`; no axiom and no `Admitted`). Nothing is listed as
  a principal theorem until 1.1 is unconditional.

Instructions of the user on the conduct of the work:

- 11 December 2026: “Write the blueprint.” The blueprint precedes all Rocq
  work (section 6).
- 11 December 2026: “run at most two agents” at a time.
- 11 December 2026: all references to Simon are replaced by references to
  Federer where possible (section 4); the needed parts of Calderón–Zygmund and
  Hytönen–Kairema are formalised (section 5.2); Milnor is replaced by Federer.
- 12 December 2026: all work is saved in this folder for later pickup and
  committed (`HANDOVER.md`).

Decisions taken by the coordinator while writing the blueprint, not yet
confirmed by the user: `HANDOVER.md`, section 5 (letters and macros, the form
of the setting and of the chart, the provisional statement of 3.1, the periodic
formalism replacing the torus, the division of sections 4, 5, 7 and 8 into
files).

No decision of the user is open.

## 9. Progress log

- 11 December 2026: plan written. No Rocq file and no blueprint yet.
- 11 December 2026: folder name confirmed; Brouwer's theorem moved from Milnor's
  note to Federer 4.1.14–4.1.16, 4.1.18; `Allard1972/` left to Codex.
- 11 December 2026: 1.1 fixed as the first milestone, 1.2 afterwards; the
  conditional form of 1.1 is not listed as a principal theorem.
- 11 December 2026: blueprint begun (section 10). Scaffolding of
  `blueprint/` in `OpenAI2026aer/`, `CalderonZygmund1952/`,
  `HytonenKairema2012/`; main file and header written.
- 11 December 2026, 17:40: state for resumption. Rules for workers:
  `WORKERS.md`. Drafts on disk, written by background agents and not yet
  reviewed: `../CalderonZygmund1952/blueprint/cz_blueprint.tex`,
  `../HytonenKairema2012/blueprint/hk_blueprint.tex`, `blueprint/brouwer.tex`.
  In progress: `blueprint/setting.tex` and `blueprint/local_variation.tex`
  (setting, 2.1–2.3); a status comment at the top of each file says what is
  missing. Next, at most two agents at a time: 2.4–2.6
  (`local_potential.tex`, needs the setting and the Calderón–Zygmund note);
  2.9, 2.10 (`local_gaussian.tex`); 2.7, 2.8 (`local_config.tex`, needs 2.4–2.6);
  the abstract items 4.1 (`contact.tex`, first part) and 6.3, 6.4
  (`packing.tex`, second part), which do not depend on the setting; then
  `signed.tex`, sections 7 and 8, the rest of sections 4–6, `summary.tex`.
  Every draft is reviewed against the manuscript before it counts as done.
  Nothing is committed.
- 11 December 2026, 17:45: three drafts delivered by their agents, each reported
  as complete, compiling and without `\gap` marks; none reviewed by a second
  reader yet.
  - `../CalderonZygmund1952/blueprint/cz_blueprint.tex` (18 pages): cube
    decomposition for `p = 1` from Giusti 2.10; weak type estimate (Theorem 5.4)
    for `D_i D_j(Φ * f)`, `f ∈ D(R^m)`, all `m ≥ 1`, with explicit constant. The
    `L^2` bound is the identity `Σ ∫ (D_i D_j(Φ * f))^2 = ∫ f^2`, by integration
    by parts; the Fourier route of the manuscript is not used.
  - `../HytonenKairema2012/blueprint/hk_blueprint.tex` (11 pages): partition,
    nestedness, covering property with `C(n) = (60/7) n^{1/2}`, version for a
    larger concentric ball.
  - `blueprint/brouwer.tex` (8 pages): no Lipschitzian retraction, Brouwer for
    Lipschitzian and for continuous maps, compact convex sets, the simplex. Its
    labels are `br:…` with equations `br:eq:…`.
  Still running: the agent for `setting.tex` and `local_variation.tex`.
- 11 December 2026, 19:30: after the reset of the usage limit the agent for
  `setting.tex` and `local_variation.tex` was resumed, and agents for
  `contact_measure.tex` (4.1) and `packing_charge.tex` (6.3, 6.4) were started.
  The user then limited the work to two agents at a time; the agent for
  `packing_charge.tex` was paused and is resumed when a place is free. The proof
  of the theorem on Lipschitzian retractions in `brouwer.tex` was read and found
  correct; the rest of that file is not reviewed.
- 11 December 2026, 20:05: `setting.tex` (standing setting, 539 lines) and
  `local_variation.tex` (2.1–2.3 with eight auxiliary lemmas, about 1920 lines)
  delivered; with `brouwer.tex` the main file compiles to 33 pages, the only
  warnings being references to sections not yet written. One `\gap`: existence,
  class and bounds of the normal frame in the radial gauge (`st:scaling-comments`).
  Reviewed by the coordinator: all of `setting.tex`; the statements of
  `lt:monotonicity`, `lt:new-tilt`, `lt:new-lift`, `lt:curvedvariation`,
  `lt:jacobian`; the proofs of `lt:new-class-one`, `lt:new-tilt`, `lt:new-lift`
  and `lt:curvedvariation` line by line (correct, constants included). Not
  reviewed: the proofs of `lt:monotonicity`, of the geometric lemmas
  (`lt:new-projection-field`, `lt:new-codazzi`, `lt:new-shape`,
  `lt:new-nearest`, `lt:new-divergence`) and of `lt:jacobian`.
  Decisions of the setting which later parts must respect: one geometric
  constant `\varkappa` with `\|\Xi\| \le \varkappa`,
  `\|\uD\Xi\| \le \varkappa^2`, `\varkappa |q - \pi(q)| \le 1/2`; `J \ge 3`
  only (a statement needing more derivatives says so); `S \subseteq \Omega`
  is not assumed; the chart domain is not tied to `l` (availability of a ball
  in scaled coordinates is a hypothesis of each statement); scaled measures
  carry the subscript `l`; `\gamma` may be infinite; estimates are stated
  coordinate free, and the passage to chart components is left to the
  statements that use components.
- 11 December 2026, 21:00: written by the coordinator: `signed.tex` (rate
  functions with proofs of the growth relations (3.2); statement of Theorem 3.1
  on a ball `\cball{x}{4r} \subseteq \dmn F \cap \cball{0}{4l}` with unscaled
  measures, which contains both the manuscript's form and its "interior
  rescaling in the inherited frames"; one `\gap` recording that the reading is
  to be confirmed by sections 4–8). `st:scaling` changed accordingly: `0` need
  not lie in `\dmn F`; hypotheses `eq:st:centre` (`\|\mathsf{C}(x) - 1\| \le
  \varkappa |x|`) and `eq:st:gauge-bound` (connection form of `Z` at most
  `\varkappa^2 |x|`) replace the normalisation at `0` and the radial-gauge
  equation; the `\gap` on the frame now asks for the existence of a frame with
  these bounds (orthonormalised projection of a constant frame; no differential
  equation). The rest of `brouwer.tex` (fixed points of Lipschitzian maps,
  approximation, the theorem, the two corollaries) and the weak type theorem of
  `cz_blueprint.tex` were read and found correct. Main file: 36 pages.
- 11 December 2026, 21:40: `packing_charge.tex` delivered (6.3 as the abstract
  inequality (6.22) with auxiliary lemmas on maximal members, retracing and
  paying families; 6.4 as a lemma on balls and its Gaussian form with explicit
  `L_0 = 2 (\log(2^{1+\vdim/2}\kappa))^{1/2}` and constant
  `2 \exp(9/2) (4 L_0)^{\vdim}`); no `\gap`. Reviewed by the coordinator: all
  statements and all proofs, line by line; correct. Federer 2.8.4 with
  `\tau = 2` suffices (2.8.5 is not needed). Left for
  `packing_completion.tex`: the bound (6.23) from 6.1, 6.2; the application of
  6.4 on the torus (lifting to periodic measures, for which the lemma on balls
  is the form to use). Agent for `local_potential.tex` (2.4–2.6) started. Main
  file with this part: 47 pages.
- 11 December 2026, 22:30: `contact_measure.tex` delivered (4.1 with all its
  preliminaries, 2030 lines; no `\gap`). Formalism: the torus is not formed;
  periodic functions, sets and measures on `\R^{\vdim}` with the cubic lattice
  of period `\ell`; signed measures as Daniell integrals of finite variation;
  the potential is defined by the kernel
  `\Upsilon_s = \int_s^\infty v (P_v - \ell^{-\vdim}) \ud v` instead of a
  Fourier series, its convergence coming from a contraction estimate for the
  periodised Gaussian `P_v`; regularity "class (2,1)". Reviewed by the
  coordinator: the statement and proof of `ct:contact`, the maximum principle
  `ct:new-maximum`, the decay lemma `ct:new-decay`, the lemma on the entrance
  boundary `ct:new-boundary`, the fixed-point lemmas `ct:new-finite`,
  `ct:new-weak-uniform`, `ct:new-selfmax`, and the comparison remark; correct.
  Also reviewed and correct: the proofs of the items of `lt:monotonicity` on
  the mass, the weak mean value inequality and the mean value inequality. Not
  reviewed: the lemmas on differentiation of integrals, on the Gaussian and
  its periodisation, on the kernel and the potentials, and on the two types of
  continuation sets. A statement of the
  manuscript is corrected: a point below an equality at a larger scale need not
  lie in the entrance boundary. Agent for `local_gaussian.tex` (normal frame,
  cut-off convention, 2.9, 2.10) started. Main file: 68 pages.
- 11 December 2026, 23:10: usage limit reached; work interrupted. The two
  running agents were stopped by the coordinator before they delivered:
  `local_potential.tex` (2.4–2.6) and
  `local_gaussian.tex` (normal frame, cut-off convention, 2.9, 2.10). Neither had written a file; both parts start afresh
  (see the next entry). The parts of sections 4, 5, 7 and 8 were split into smaller files
  (table in section 10; the list of `\inputpart` in `aer_blueprint.tex` is
  updated). Order of the next parts, two at a time: `local_config.tex` (after
  2.4–2.6), `contact_local.tex` (after 2.9), `packing_witness.tex`,
  `contact_separated.tex`, `contact_charging.tex`, `excess_envelope.tex`,
  `excess_initial.tex`, `excess_barrier.tex`, `packing_completion.tex`,
  `centre_*.tex`, `inward_*.tex`, `summary.tex`. No brief for these parts is
  written yet. Open `\gap` marks: the normal frame in `st:scaling-comments`
  and the provisional form of Theorem 3.1 in `sx:new-comments`.
- 12 December 2026: work saved for later pickup at the user's instruction.
  `HANDOVER.md` written (state of every part, review record, interrupted work,
  how to continue, decisions of the coordinator, points found in the
  manuscript). `docs/dependencies.md` generated by `tools/depgraph.py`; it shows
  that 5.3, 5.4 and 5.5 of the manuscript refer to one another and that the
  proof of 6.2 cites 3.1. The two stopped agents could not be made to write out
  their unfinished work (the request was refused by the safeguards of the
  model); nothing of `local_potential.tex` and `local_gaussian.tex` exists.
  The version of `setting.tex` before the change of `st:scaling` is kept as
  `drafts/setting.before-2026-12-11.tex`. Main file compiled: 68 pages. The
  folder and the two folders of the auxiliary notes are committed on the branch
  `claude`; nothing is pushed.

- 13 December 2026. Completed the 18 outstanding blueprint parts in the
  current session. All 33 numbered items through Theorem 1.1 retain their
  source labels and printed citations. The PDF has 131 pages. The new
  normal-frame lemma and the example on a parallel line settle the flat
  convention. The numerical choice of bands now precedes the propagation
  argument. The proof of 6.2 uses the physical hypothesis of 3.1, and the
  packing and periodic covering estimates conclude the induction. Sections
  7–8 give the regularity deduction at a typical point and the passage to
  Hausdorff measure. Section 10 of the blueprint records the external
  inputs.

- 15 December 2026. Took over the unfinished Rocq work of the ChatGPT checkout
  at the user's instruction: 48 modules for Lemmas 7.1 and 7.2 and the
  assembly of Theorem 1.1, repaired where necessary, registered, audited and
  checked by the kernel. [RegularityTheorem.v](theories/RegularityTheorem.v)
  proves Theorem 1.1 with only the three axioms of `boolp`; the subproject has
  reached its target (section 1). Corollary 1.2 was assessed as a large job
  (about ten pages of blueprint and 75 to 130 modules) and, at the user's
  instruction, not started.

## 10. Blueprint layout

The blueprint of the manuscript is `blueprint/aer_blueprint.tex`. It reads
`preambule.tex`, `macros.tex`, the common header `aer_header.tex`, and one file
per part. Every listed part is a required input. Sections 2–8 of the
blueprint correspond to sections 2–8 of the manuscript.

| File | Manuscript | Labels |
| --- | --- | --- |
| `setting.tex` | section 2: standing setting and notation (`local.tex`, lines 1–16, 63–133) | `st:` |
| `local_variation.tex` | 2.1–2.3 | `lt:` |
| `local_potential.tex` | 2.4–2.6 | `lt:` |
| `local_config.tex` | 2.7, 2.8 | `lt:` |
| `local_gaussian.tex` | Gaussian cut-off convention, 2.9, 2.10 | `lt:` |
| `signed.tex` | section 3: statement of 3.1 | `sx:` |
| `contact_measure.tex` | section 4: entrance boundary, 4.1 | `ct:` |
| `contact_local.tex` | 4.2 (localisation) | `ct:` |
| `contact_separated.tex` | 4.3: statement, nodes, stopping tests, exclusion of nearby hits (manuscript `contact.tex` 222–729) | `ct:` |
| `contact_charging.tex` | 4.3: Gaussian children, the two charging steps, thresholds (730–1033) | `ct:` |
| `excess_envelope.tex` | section 5: 5.1, 5.2 | `ex:` |
| `excess_initial.tex` | 5.3 | `ex:` |
| `excess_barrier.tex` | 5.4, 5.5 | `ex:` |
| `packing_witness.tex` | section 6: 6.1, 6.2 | `pk:` |
| `packing_charge.tex` | 6.3 (abstract inequality), 6.4 | `pk:` |
| `packing_completion.tex` | application of 6.3 to the witnesses, completion of the proof of 3.1 | `pk:` |
| `centre_fits.tex` | section 7: 7.1 | `ce:` |
| `centre_separation.tex` | 7.2 | `ce:` |
| `centre_glued.tex` | 7.3, 7.4, 7.5 | `ce:` |
| `inward_collar.tex` | section 8: 8.1 | `in:` |
| `inward_frequency.tex` | 8.2 | `in:` |
| `inward_bootstrap.tex` | 8.3, 8.4, completion of the proof of 1.1 | `in:` |
| `brouwer.tex` | Brouwer's fixed point theorem from Federer, 5.2(B) | `br:` |
| `summary.tex` | external results, dependencies, open points | |

Separate notes: `../CalderonZygmund1952/blueprint/cz_blueprint.tex` for 5.2(A) and
`../HytonenKairema2012/blueprint/hk_blueprint.tex` for 5.2(C).

Conventions. An item of the manuscript keeps the label of the manuscript's
source (`lt:potential`, `ct:contact`, `ex:barrier`, …), and its heading cites the
item of the manuscript. A new auxiliary item has a label `<prefix>:new-…`. A step
of the manuscript that could not be justified completely is stated as in the
manuscript and marked `\gap{…}`; `summary.tex` lists all marks. No item is
formalised in Rocq while a mark on which it depends is open.

## References

- [All72] W. K. Allard, “On the first variation of a varifold”, *Ann. of Math. (2)* 95 (1972), 417–491.
- [All87] W. K. Allard, “Notes on the theory of varifolds”, *Astérisque* 154–155 (1987), 73–93.
- [BDLF25] C. Brena, C. De Lellis and F. Franceschini, “`C^∞` rectifiability of stationary varifolds”, arXiv:2503.00649.
- [CZ52] A. P. Calderón and A. Zygmund, “On the existence of certain singular integrals”, *Acta Math.* 88 (1952), 85–139.
- [Fed59] H. Federer, “Curvature measures”, *Trans. Amer. Math. Soc.* 93 (1959), 418–491.
- [HK12] T. Hytönen and A. Kairema, “Systems of dyadic cubes in a doubling metric space”, *Colloq. Math.* 126 (2012), 1–33.
- [Mil78] J. Milnor, “Analytic proofs of the ‘hairy ball theorem’ and the Brouwer fixed point theorem”, *Amer. Math. Monthly* 85 (1978), 521–524. Cited by the manuscript; not formalised.
- [Whi34] H. Whitney, “Analytic extensions of differentiable functions defined in closed sets”, *Trans. Amer. Math. Soc.* 36 (1934), 63–89.
- L. Simon, *Introduction to Geometric Measure Theory*, lecture notes, 2018 (the version cited by the manuscript).
