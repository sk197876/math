# Conventions for the geometric measure theory libraries

The Rocq libraries follow the definitions, hypotheses and proof routes of the cited works. The [repository guide](README.md) lists the projects and their dependencies.

## Use of the Federer library

- Read `Federer1969/docs/symbols.md` (notation → declarations),
  `Federer1969/docs/contents.md` (numbered item → files and names) and
  the section accounts `Federer1969/docs/chapterN/*.md`, which state the
  qualifications of each formalised item. `docs/divergences.md` records
  corrections of the printed book.
- Use only public interfaces. Never import a module whose name ends in
  `Construction` or `Witness`, or any module that the Federer
  documentation calls private; use the corresponding `Sealed`/interface
  module and the predicate laws.
- Search the source files in `Federer1969/theories/` and consult the section guides.
- Federer's measure theory, integrals, Lebesgue and Hausdorff measures,
  exponential, logarithm, π and derivatives are its own (MathComp
  analysis is not used for measures or integrals). Work with them.
- Euclidean space is `inner_metric_space (@euclidean_inner_productP R n)`
  over `R : realType`, as in `Federer1969/theories/ClosedRectifiableMinkowski.v`;
  linear maps are `Hom X Y` (`Federer.Hom`), the adjoint is `inner_adjoint`,
  the trace of an endomorphism `trace_Hom`. Confirm the details in the
  library before use.

## Encapsulation (as for Federer's book)

Every object whose definition involves a choice (a supremum, an integral
value chosen by description, a basis, an inverse, a limit, a measure
obtained from a representation theorem) is introduced in four layers:

1. `NameUP.v`: a predicate expressing the defining (universal or
   characteristic) property, and the consequences derived from it alone;
2. `NameConstruction.v`: a proof that an object with the property exists;
3. `NameSealed.v`: a `Module Type` signature exposing only the object and
   its laws, and an opaque module `Module Name : NameSignature` choosing
   the witness (see `Federer1969/theories/NormOperatorNorm*.v`);
4. `Name.v`: the public interface used by every later file.

Later files import only the interface (and the predicate file), never the
construction. Objects given by an explicit formula in already public
operations (for example the heat kernel p_s(z) = (4πs)^{-n/2} exp(−|z|²/(4s)))
may be ordinary definitions.

## Fidelity to the papers

- Follow the blueprints: `Allard1972/blueprint/allard_blueprint.tex`,
  `DPDRG2018/blueprint/dpdrg_blueprint.tex`,
  `DPGPR2026/blueprint/dgpr_blueprint.tex`. Formalise the items on the
  Michael–Simon path (marked MS in the Allard and DPDRG blueprints; all of
  the DPGPR blueprint) with the papers' hypotheses and conclusions. Do not
  weaken a statement or add a hypothesis without recording it in the
  subproject's `docs/divergences.md`, with the reason.
- Name principal results after the source numbering:
  `allard_2_4_1` for Allard 2.4(1), `allard_3_5_1_b` for 3.5(1)(b),
  `ddg_lemma_A_1`, `ddg_lemma_A_2`, `dgpr_lemma_3_1`,
  `dgpr_theorem_1_1_rectifiable`, `dgpr_theorem_1_6`. Name the lemmas of
  the blueprint that are new (marked “new”) descriptively and give the
  blueprint label in the comment.
- Every file starts with a comment naming the source and item; every
  definition and lemma has a comment `Source for [name]: ...` giving the
  paper, item and page (or the blueprint label for new lemmas), in the
  style of the Federer library. Follow the global mathematical-writing
  guide in comments and documentation (British English, Federer's
  notation).

## Soundness

Unfinished work stays outside
  `_CoqProject` or in scratch files.
- Add each principal theorem to the subproject's `tests/Assumptions.v`
  (`Print Assumptions name.`). Allowed axioms are only
  `boolp.propositional_extensionality`,
  `boolp.functional_extensionality_dep` and
  `boolp.constructive_indefinite_description`, as in Federer.
