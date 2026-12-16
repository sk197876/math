# The statement of `dgpr_theorem_1_6` and its tree of declarations

These scripts generate `../../blueprint/dgpr_theorem_1_6_statement.tex`: the
Rocq statement of Theorem 1.6, every declaration it refers to (down to Rocq
and MathComp), and an explanation of each. No proof is reproduced.

After building the libraries, run the following in this folder to trace the theorem and regenerate its statement account.

```sh
python3 closure.py
python3 compare.py
python3 items.py check
python3 gen.py ../../blueprint/dgpr_theorem_1_6_statement.tex
```

## Projects

The scripts serve more than one account. The folder of an account holds `project.py`,
`sections.py`, `expl/`, `head.tex`, `tail.tex`, `external.py`, the `sec_*.tex` files and
`Probe.v`; the scripts read them from the folder named by the environment variable
`STATEMENT_DIR`, by default this folder. `project.py` defines

- `ROOT`: the module and the name of the theorem at the root of the tree;
- `ROOTS` (optional, instead of `ROOT`): a list of pairs (module, name). The tree then has several
  roots, listed in the order of their labels; `closure.py` joins them under a virtual node
  (`closure_lib.VROOT`), which is not printed. The account of `Kolasinski2026hor` uses this;
  its roots are the declarations of the items of the manuscript and of the cited results;
- `BOUNDARY`: `None`, or `dict(tex=..., prefix=...)`, the `.tex` file of another account
  (relative to the folder of the account) and a label prefix. The tree then stops at every
  declaration listed in that account; a reference to one shows its number there (`\RLO` in the
  code, `\rocqbref` in the lists of references, `\rocqbtree` in the tree), linked into the other
  PDF with `xr-hyper` (`\externaldocument[prefix]` in `head.tex`). The prefix must not contain
  `-`, which is active in the verbatim code.
- `PROOF_CONTEXT` (optional, default `False`; also the environment variable of that name): a
  lemma then also refers to the section variables and hypotheses of its file which its proof uses,
  directly or through the lemmas, definitions and `Let`s of the same section that it names. When
  the section closes these become hypotheses of the lemma, so they belong to its statement. The
  account of `Kolasinski2026hor` sets it; the DGPR and hsys accounts do not.

The account of `hsys_theorem_4_7` (`Kolasinski2026hsys/tools/statement`) uses this account as
its boundary and runs the scripts through its `tool.py`. `python3 items.py skeleton` appends an
entry `TODO` to `expl/*.txt` for every listed declaration without an explanation, in the file of
its section.

## Layout and explanations by lines

A declaration is shown with a layout that differs from the source only in whitespace
(`layout_edits` in `gen.py`, which asserts this): each bracketed binder of a header stands on
a line of its own, and in a lemma or a theorem a line ends after each `->` outside brackets of
the statement. A declaration of at most `SHORT_DECLARATION` (3) lines whose explanation is by
lines is shown only in its explanation, without a code box.

An explanation in `expl/*.txt` is written by lines: a line `> text` quotes the next line of the
displayed declaration, up to whitespace; consecutive quoted lines form one item, and the text up
to the next quoted line explains them. The items must quote every line of the declaration, in
order, and each needs a text; otherwise `gen.py` stops. After a change of the sources, quoted
lines that no longer match are reported by

```sh
python3 items.py check [expl/FILE.txt ...]
```

`python3 items.py convert` turns an explanation without quoted lines into one by lines, with one
item for each unit of the declaration (`code_units` in `gen.py`: the header line, each binder,
the statement, each hypothesis, each record field, each signature entry, each constructor, a
proof script); the old text goes to the first item, and the other items receive `TODO`, which
`gen.py` refuses.

Context boxes are explained in the same way, under the keys `ctx Module :: N` (the `N`-th context
box of the file). `python3 items.py convert-ctx` gives each line of a context box an item; standard
lines (section variables of MathComp structures, hypotheses such as `is_inner_product B`, the
Euclidean abbreviations, `Section` and `End`) receive a fixed text (`ctx_text` in `items.py`), the
others `TODO`.
An account may hold notes on the items of its manuscript in `notes/*.tex`: a file starts with the
lines `%% key: Module :: name` (the declaration after whose explanation and lists of references it is
printed) and `%% item: Lemma 3.2` (the item, for the titles in the atlas), followed by three
miniremarks. `gen.py` refuses a note whose declaration is not in the account. The account of
`Kolasinski2026hor` has them.

`python3 items.py realign-ctx` rebuilds the explanations of the context boxes after the boxes have
changed (for instance after setting `PROOF_CONTEXT`): an old item is kept wherever the lines it
quotes recur in the new box; a new line gets `TODO`.
