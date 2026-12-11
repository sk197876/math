# The atlas of declarations

These scripts generate `../../atlas/data.js`, the data of the interactive map
`../../atlas/index.html`. Open that file in a browser; it needs no server and
no network (KaTeX is in `atlas/vendor/`).

The same scripts generate the atlas of every statement account: the account
of the folder `STATEMENT_DIR` (default `../statement`), configured by the
dictionary `ATLAS` of its `project.py` (the libraries mapped, the bands and
regions of the map, the labels of the page; see the comment there). The
atlas of `hsys_theorem_4_7` is `Kolasinski2026hsys/atlas/`: its page is
hand-written and loads `app.js`, `atlas.css`, `macros.js` and KaTeX from
`DPGPR2026/atlas/`; `python3 tool.py atlas` in
`Kolasinski2026hsys/tools/statement` writes its `data.js`. An account with a
`BOUNDARY` (see `../statement/README.md`) maps its own tree only; the
declarations of the other account are printed in red and link to the atlas
of that account (`linked` in `ATLAS`), which must be generated first.

The DGPR atlas shows every declaration of DPGPR2026 and DPDRG2018, of the
modules of Allard1972 that they require (directly or through other Allard
modules), the declarations of the Federer library to which these refer
directly, and the statement tree of `dgpr_theorem_1_6`. The map distinguishes references in statements from references in proofs.

```sh
python3 build.py          # writes ../../atlas/data.js and tex-snippets.json
node check_tex.js         # every formula of the explanations must render: "0 failures"
# the hsys atlas, after the DGPR atlas
cd ../../../Kolasinski2026hsys/tools/statement && python3 tool.py atlas && \
  node ../../../DPGPR2026/tools/atlas/check_tex.js tex-snippets.json
```

It reads the titles and the tables of
`docs/*.md`, the `\file{...}` mentions of a blueprint or the pages cited in
the sources (as `ATLAS` says) for the regions of the map and the descriptions,
and links declarations to their source lines.

Files: `extract.py` finds declarations, statement references and proof
references; `build.py` lays out the map and converts code and explanations
to HTML.

Code and explanations follow the LaTeX account `gen.py` of `../statement/`,
which `build.py` imports: the code has its layout (`layout_edits`), and
`build.py` asserts that every declaration of the statement tree shows exactly
the lines of the LaTeX file. An explanation by lines becomes a list of items
(`parse_items` and `match_items`), each with the lines it quotes. A
declaration of at most `SHORT_DECLARATION` lines gets no separate code
block. A context sentence lying in a context box of the LaTeX file gets the
items of that box which explain its lines, numbered as in the box, with
the item of the line opening the enclosing section (`CTX_SENT` of `gen.py`). The page itself is hand-written: `atlas/index.html`, `atlas.css`,
`app.js`, and `macros.js` (the KaTeX macros of the notation).
