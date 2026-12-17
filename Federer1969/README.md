# Federer: Geometric Measure Theory in Rocq

This project formalises Herbert Federer's *Geometric Measure Theory*
(1969), following the book's definitions, hypotheses, conventions, and
proofs as closely as possible. The development covers Chapters 1 and 2
with documented qualifications, and Chapter 3, subject to the deferrals
and qualifications in the section guides. All numbered assertions of
3.4.1–3.4.12 are validated. They cover
critical values and sharpness, analytic germs, Noetherianity and unique
factorization, Weierstrass division and preparation, finite analytic
stratification, compact component finiteness, analytic dimension, and the
geometry of regular and singular parts, tangent-hull dimension, and finite
homogeneous polynomial majorants, including their complex analytic
extensions and the required covering and dimension corrections.
The original real auxiliary compact-union assertion of 3.4.8(5) also has a
validated supplement for arbitrary proper ideals.
Sections 4.1–4.3 are complete within the documented scope.

The [geometric measure theory atlas](https://sk197876.github.io/math/atlas/) maps the Federer library. The [anisotropic Michael–Simon atlas](https://sk197876.github.io/math/DPGPR2026/atlas/) and the [H-system atlas](https://sk197876.github.io/math/Kolasinski2026hsys/atlas/) show which Federer declarations the two theorems use.

## Sources and principles

[Federer1969](docs/bibliography.md#federer1969) is the primary source, read
with [Federer1987Erratum](docs/bibliography.md#federer1987erratum).
The working erratum is transcribed in
[docs/references/federer-erratum.tex](docs/references/federer-erratum.tex).
The [bibliography](docs/bibliography.md) identifies source editions and
supporting papers. The [source guide](docs/references/README.md) records
consulted passages and links the original erratum scan included in the repository.

The development aims to be self-contained, using general topology, set
theory, and scalar algebra as background. External dependencies stay narrow;
the book's mathematical arguments are developed within the project.
Objects are specified by abstract laws or universal properties.
Constructions prove existence, opaque sealed modules hide the witnesses,
and later proofs use the public laws. An axiomatic specification is a
predicate to be proved, not an unproved project axiom.

Every mathematical declaration carries a source comment with the Federer item,
printed page, and a quotation or mathematical paraphrase. All departures from
the printed statements or proof routes are registered in
[docs/divergences.md](docs/divergences.md).

## Coverage and verification

Chapter 1 covers §§1.2–1.10 with the qualifications in the section
guides; 1.1.1, 1.1.2, and 1.1.4 are complete, and 1.1.3 is intentionally
deferred. Chapter 2 reaches the requested last proof, 2.10.48, with its
documented qualifications. Items 2.8.8–2.8.9 exclude book examples;
2.10.46 remains partial and deferred. The complete 2.10.6 comparison and
ratio assembly is proved. The Ward construction cited in 2.10.27 is
intentionally omitted at the user’s request. Item 2.10.49 is a historical remark.

Chapter 3 covers 3.1 and 3.3 with documented qualifications. Section 3.2
retains the deferred second paragraph of 3.2.40. Item 3.2.45 is complete
with its documented source correction, including original exponent
continuity, sharp comparisons, full convex and all-set section inequalities,
and measurable-first-factor product equality. This checkout records all
numbered assertions of 3.4.1–3.4.12 as validated.
The [fresh full-project rebuild, kernel check, and full audit](docs/checkpoints/chapter3-full-validation.json)
after that release passed, preserving every earlier assumption set.
The compact-cover supplement closes the original real
auxiliary proof limit in 3.4.8(5) and has its own validation record.

Chapter 4 covers all 34 items of [§4.1, Differential forms and currents](docs/chapter4/4.1.md).
The guide follows the development from test functions and distributions to
flat and rectifiable currents, Hodge duality, and Lie brackets. It records
source corrections and the hypotheses under which each conclusion holds.
The [section release](docs/checkpoints/4.1.34-validation.json) includes the
whole-library kernel check and the dependency audit for the final item.

Section 4.2 covers deformation and compactness. Section 4.3 covers flat
and integral slices, oriented tangent cones, and flat intersections with
the Kronecker index. The Sobolev and Hölder estimates cited in 4.3.11 are
proved in 4.5.15. [Deformations and compactness](docs/chapter4/4.2.md),
[slicing](docs/chapter4/4.3.md),
[Sobolev powers and Hölder representatives](docs/chapter4/4.5.md#item-4-5-15).

Chapter 5 includes [§§5.2.1–5.2.7](docs/chapter5/5.2.md#item-5-2-1).

The [section guides](docs/toc.md) give the precise scope of each item.
The [coverage completion record](docs/checkpoints/coverage-completion.md)
records completion of the proof obligations authorised after the Chapter 3
release and preserves the user’s explicit omissions.
The [Chapter 3 section-inequality supplement](docs/checkpoints/3.2.45-sections-supplement-validation.json) passes registered compilation, recursive kernel checking, and a dependency audit.

The [verification guide](docs/validation.md) preserves the detailed release
accounts, test scope, counts, durations, and remaining obligations. The complete
build record is [docs/verification.txt](docs/verification.txt); individual
reports are catalogued under [docs/checkpoints/](docs/checkpoints/README.md).
Only the three permitted MathComp boolp assumptions occur in the recorded
audits. Proof integrity requires ordinary compilation, recursive kernel
checking, and assumptions audits; known Rocq/Coq exploits and unchecked
bypasses are forbidden.

## Documentation and repository layout

Start at **[docs/toc.md](docs/toc.md)**. Each Federer subsection has its own
account in `docs/chapter1/` through `docs/chapter5/`, with entries for its numbered items. The maps are:

- [contents.md](docs/contents.md): Federer item numbers to source modules and declarations.
- [index.md](docs/index.md): book index entries to formalised notions.
- [symbols.md](docs/symbols.md): printed notation to formal notation.
- [divergences.md](docs/divergences.md): corrections, conventions and proof departures.
- [bibliography.md](docs/bibliography.md): bibliographical identities of cited sources.

`theories/` contains the library under the `Federer` namespace. `tests/`
contains compiled example suites and the assumptions audit. `_CoqProject` lists source files, namespaces and compiler flags. `tools/`
contains documentation generators and validation helpers.

For HTML copies of the Markdown documentation, use
`python3 docs/md_to_html.py docs/contents.md`. This separate converter
requires Python 3 and Pandoc and renders mathematics as offline MathML.
File and batch usage are described in [the documentation index](docs/toc.md#html-copies-of-markdown).

The [maintenance guide](docs/maintenance.md) defines the shared document
structure, writing rules, and link checks. The [verification guide](docs/validation.md)
separates historical release evidence from current coverage.

## Building and checking

See the [repository build instructions](../README.md#building-the-libraries) for the packages and project order. From this folder, run `make` to compile the registered sources, `make check` to check the proofs with the Rocq kernel, and `make audit` to inspect their assumptions.
