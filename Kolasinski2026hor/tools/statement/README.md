# The statements of hor.tex and their declarations

The files of this folder generate `../../blueprint/hor_statements.tex` and the atlas
`../../atlas/`. The account lists the declarations of Kolasinski2026hor formalising the numbered
items of the manuscript `hor.tex`, the declarations of other subprojects
formalising the results cited in sections 3–10, and every declaration to which these refer in their
statements, down to Rocq and MathComp. Proofs are not followed. The scripts are those of
`../../../DPGPR2026/tools/statement` and `../../../DPGPR2026/tools/atlas` (see their READMEs);
`tool.py` runs them on this folder.

State on 14 December 2026: every declaration of the account is explained (`expl/`); the
explanations copied by `reuse.py` from the DGPR and hsys accounts were kept where the code is the
same. The roots are those of the reviewed map `item_map.json` (below). The kernel
probe has not been run: `probe.out` is empty, so structure instances are not listed and `compare` is
not meaningful. `project.py` sets `PROOF_CONTEXT` (see the README of the DGPR scripts): the section
variables and hypotheses used only in proofs are shown in the contexts of the lemmas.

Files written by hand: `project.py` (libraries, `.glob` directories, `ATLAS`), `sections.py`
(the sections of the account and `section_of`), `head.tex`, `tail.tex`, `sec_intro.tex`,
`sec_tree.tex`, `sec_external.tex`, `external.py` (the symbols of Rocq and MathComp; the last group
lists symbols whose meanings are still to be written), `expl/*.txt`.

`../../blueprint/blueprint.bib` holds the entries cited in the account, taken from
the bibliography `all-refs.bib` of the manuscript and the bibliographies of the DGPR and hsys accounts, and an entry for
`hor.tex`; `python3 bib.py` rewrites it from the keys cited in `hor_statements.tex`.

`item_map.json` is the map of the items of hor.tex to the declarations formalising them, reviewed on 14
December 2026 by reading the items and the Rocq statements: for each item, `roots` ([module, name, what it
formalises]; proof steps are not roots, even when named after the item), `principal` (the declaration
carrying the notes), `missing` (the assertions without a declaration, with the search made) and `remarks`.
`python3 item_map.py` writes `ITEMS` of `roots.py` from it. The atlas shows, in the box of an item, what
each declaration formalises and the parts not formalised.

`notes/N.M.tex` holds three notes on the item N.M of `hor.tex`: the Rocq statement in the notation
of the manuscript, the comparison with the item, and the features of the encoding (as
`sec_theorem_after.tex` of the hsys account); see the README of the DGPR scripts for the format.
`python3 check_notes.py [notes/N.M.tex ...]` checks their format, keys, references and formulas.
In the account `\vdim` is $k$, as in the DGPR and hsys accounts and in Allard's paper; the
explanations and notes of the declarations of Kolasinski2026hor write the dimension~$d$ of
`hor.tex` literally.

`fill_ctx.py [expl/FILE.txt ...] [--top N]` copies the explanation of a context line to the other
occurrences of the same line; a copied text naming a space `\R^x` is refused unless the letters of
`x` occur in the line, since one line can denote spaces of different dimensions in different files.

The proof view of the article: `hor_proofs.py` writes `hor_proofs.json`, the 57 proofs of hor.tex
(the id of a proof is the number of its item, followed by `-k` for the k-th proof of an item with
several). A click on a proof in the article shows the Rocq proofs of the declarations named in
`proofs/<id>.tex`, with its explanation; without that file, those of all declarations of the item.
`proofs/<id>.tex` begins with the lines `%% proof: <id>` and `%% decls: Module :: name, ...`, followed by
the explanation in LaTeX (as the notes, without miniremarks); a name of a step lemma written as code
becomes a link to it. `python3 check_proofs.py [proofs/ID.tex ...]` checks them. `tool.py atlas` writes
the proof scripts and the statements and proofs of the step lemmas they reach to `../../atlas/proofs.js`,
which the page loads on the first click on a proof (`proof_view` in `ATLAS` of `project.py`).

The article view of the atlas: `article.py` writes `../../atlas/article.js` from `hor.tex`, `hor.aux`
and `hor.bbl` (in the folder `HOR_SRC`) with Pandoc, with the numbers and references of the LaTeX
compilation, and the map of items to declarations (`ITEMS` of `roots.py`). `katex_macros.py`
writes `../../atlas/macros-hor.js`, the macros of `../../blueprint/macros.tex` for KaTeX, which
the page loads after `DPGPR2026/atlas/macros.js`; the macros of the account replace those of the
DGPR atlas of the same name.

Generated files: `hor_items.json`, `hor_cites.json` and `hor_proofs.json` (by `hor_items.py`,
`hor_cites.py` and `hor_proofs.py`, from `hor.tex` and `hor.aux`), `roots.py` (`ITEMS` by `item_map.py`; `CITED` was computed by matching
the locators of the citations with the names of declarations), `sec_index.tex`, the opening
miniremarks `sec_hor*.tex`, `sec_fed*.tex` and those of the other libraries, and `regions.tex`
(the regions of the atlas) by `secs.py`.

The manuscript (`hor.tex`, `hor.aux` and `all-refs.bib`) is read from the folder named by the
environment variable `HOR_SRC` (default `manuscript` in this folder). The `.glob` files are read
from the build trees of the libraries under `_build` at the root of the repository; set
`BUILD_ROOT` to use another location.

Regenerate:

```sh
python3 hor_items.py && python3 hor_cites.py && python3 hor_proofs.py   # after a change of hor.tex
python3 item_map.py                            # after a change of item_map.json
python3 tool.py closure                        # writes closure.pkl
python3 secs.py                                # sec_index.tex, section miniremarks, regions.tex
python3 tool.py items check                    # the explanations by lines
python3 check_notes.py                         # the notes on the items: "0 problems"
python3 check_proofs.py                        # the explanations of the proofs: "0 problems"
python3 tool.py gen ../../blueprint/hor_statements.tex
cd ../../blueprint && pdflatex hor_statements && bibtex hor_statements && \
  pdflatex hor_statements && pdflatex hor_statements
cd ../tools/statement && python3 tool.py atlas && python3 katex_macros.py && \
  node ../../../DPGPR2026/tools/atlas/check_tex.js tex-snippets.json ../../atlas/macros-hor.js  # "0 failures"
python3 article.py                             # after the atlas; "markers left 0"
LOCAL_LINKS=1 node ../../../DPGPR2026/tools/atlas/check_tex.js article-inline.json ../../atlas/macros-hor.js && \
  LOCAL_LINKS=1 DISPLAY=1 node ../../../DPGPR2026/tools/atlas/check_tex.js article-display.json ../../atlas/macros-hor.js  # "0 failures"
```
