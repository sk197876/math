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

An account with several roots (`ROOTS`, as `Kolasinski2026hor`) names in `ATLAS` the declaration
`root` from which paths are shown. With `roots` and `required` empty, the atlas maps the
declarations of the account only; `item_proofs` (a list of libraries) then adds a proof link from
a root of those libraries to every root which its proof reaches through declarations of those
libraries that are not roots. `cite` adds labels of citations. The atlas of `Kolasinski2026hor` is
`Kolasinski2026hor/atlas/`, written by `python3 tool.py atlas` in its `tools/statement`.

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

The notes on the items (`notes/*.tex` of the account, see `../statement/README.md`) are shown with
their declarations under the titles of `item_notes` in `ATLAS`, where `{item}` stands for the item;
the three notes on the theorem of the hsys account come from its `sec_theorem_after.tex` (titles
`notes`).

An atlas whose page loads, before `app.js`, a file `article.js` setting `window.ATLAS_ARTICLE`
(`{html, items, nodeItems, leqno}`: the manuscript as HTML, the declarations of each numbered item
and the reverse map) gets a button *Article*, which replaces the map by the manuscript. A click on
a numbered item of the manuscript lists its declarations at the top of the inspector and shows the
first; a declaration of an item, selected anywhere, shows the item with a link into the article.
`?item=N.M` in the address opens the article at the item N.M, `?article` the article. The atlas of
`Kolasinski2026hor` has one (`article.py` in its `tools/statement`). `article.js` may also give
`covers` and `missing` (what each declaration of an item formalises, and the parts of the item without
a declaration), shown in the box of the item, and `proofs` ({id: {item, label, parts}}) for the proofs
of the manuscript, marked `<div class="proof" data-proof="id">`. With `proof_view = dict(libs, dir, out)`
in `ATLAS`, `build.py` writes `out` (`proofs.js`, `window.ATLAS_PROOFS = {e, x}`) beside `data.js`: the
proof scripts of the declarations of the atlas in the libraries `libs`, and the statements and proofs
of the declarations of these libraries outside the atlas which those proofs reach (the steps), with
links; and the explanations `dir/<id>.tex` (lines `%% proof: <id>` and `%% decls: Module :: name, ...`,
then LaTeX). The page loads it on the first click on a proof and shows, in the inspector, the
explanation and the proof scripts of the declarations of `%% decls:` (without a file, of the item); a
name of a step opens its statement and proof, with a way back. `?proof=<id>` opens the article at the
proof. A page may also load further
macro files after `macros.js`; give them to `check_tex.js` after the snippets:
`node check_tex.js SNIPPETS.json MACROS.js ...` (with `DISPLAY=1` the snippets are rendered as
displays).
