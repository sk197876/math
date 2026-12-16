# The statements of aer.tex and their declarations

The files of this folder generate the atlas `../../atlas/` of OpenAI2026aer, as the folder
`Kolasinski2026hor/tools/statement` does for Kolasinski2026hor; the scripts are those of
`../../../DPGPR2026/tools/statement` and `../../../DPGPR2026/tools/atlas` (see their READMEs), run
through `tool.py`. The atlas has a map of the declarations, an article view of the manuscript with the
Rocq code in the right pane, and a proof view: a click on a proof in the article shows the Rocq proofs of
the declarations of its item (`proofs.js`).

State on 15 December 2026: the atlas covers the declarations formalising the numbered items of the
manuscript and every declaration to which their statements refer, as for Kolasinski2026hor. The map of
items to declarations, `item_map.json`, was first derived automatically and was then reviewed for the
notes: supporting or later-assembly lemmas were replaced by full statement predicates and top-level
theorems where the automatic choice was inappropriate. Items 1.2 and 2.6 have no declaration. The
explanations of the declarations (`expl/*.txt`) are by lines. `reuse.py` copied those of the accounts of
Kolasinski2026hor, DPGPR2026 and Kolasinski2026hsys for the same declarations (680 entries; 16 context
boxes whose lines differ here were dropped); `tool.py items convert` gave the other 397 declarations one
item per unit, and their texts were written on 15 December 2026. The completed check has 1035
explanations by lines, no errors and no `TODO` items. The generated atlas explains all 914 of its
declarations; its 5222 mathematical snippets and the 3052 inline and 400 display snippets of the
article pass the KaTeX checks. The 32 notes have 3032 formulas and the 33 proof explanations 1181,
again with no problems. The context boxes of OpenAI2026aer are
not explained. For each of the other 32 manuscript items, `notes/N.M.tex` has three
miniremarks: the statement in the notation of the manuscript, a comparison with the manuscript
item, and the features of the encoding. They state explicitly when an item is distributed across
several declarations or its root theorem does not assert the whole manuscript item; notes are not
attached to the unencoded items 1.2 and 2.6. `check_notes.py` validates their headers, three-block
form, declarations, references, citations and formulas. The kernel probe has not
been run (`probe.out` is empty). Files absent from `origin/claude` get no source link until they are
pushed and the atlas is regenerated.

The article view numbers every row of a display by section, as the PDF does; `article.py` compares the
numbers of the labelled rows with `aer.aux` and prints the differences (none on 15 December 2026).
`figures.py` renders the two TikZ figures to `../../atlas/figures/*.png`, which the article shows with
the numbered captions of the manuscript. `proofs/<id>.tex` names, for each proof of the manuscript, the
declarations whose proofs the proof view shows, followed by a connected explanation of their actual
scripts rather than a tactic-by-tactic transcription (`proofs.js`). All 33 proofs are covered.
`proofs/1.2.tex` has an empty declaration list and explains that Corollary 1.2 is not formalised;
its proof view displays this qualification with the manuscript argument and no invented Rocq step.
`check_proofs.py` validates headers, declarations, references, citations and formulas. A proof whose
title refers to a numbered item belongs to that item: the completions of the proofs of Theorems 3.1
and 1.1, which follow items 6.4 and 8.4. The proof of Corollary 1.2 also follows item 8.4.

The manuscript is read from a flattened copy, `aer.tex`, compiled with its auxiliary files in the
folder named by the environment variable `AER_PAPER` (default `paper` in this folder);
`preambule.tex` and `macros.tex` there are taken from its preamble. The `.glob` files are read
from the build trees of the libraries under `_build` at the root of the repository; set
`BUILD_ROOT` to use another location.

Regenerate:

```sh
python3 aer_items.py && python3 aer_proofs.py   # after a change of aer.tex
python3 item_map.py                            # after a change of item_map.json
python3 tool.py closure                        # writes closure.pkl
python3 tool.py items skeleton                 # placeholders for new declarations
python3 secs.py                                # sec_index.tex, section miniremarks, regions.tex
python3 check_notes.py && python3 check_proofs.py   # the item notes and proof explanations
python3 tool.py atlas && python3 katex_macros.py
python3 figures.py                             # the figures, ../../atlas/figures/*.png
python3 article.py                             # after the atlas; "markers left 0", no differing numbers
node ../../../DPGPR2026/tools/atlas/check_tex.js article-inline.json ../../atlas/macros-aer.js && \
  DISPLAY=1 node ../../../DPGPR2026/tools/atlas/check_tex.js article-display.json ../../atlas/macros-aer.js
```
