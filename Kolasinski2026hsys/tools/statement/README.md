# The statement of `hsys_theorem_4_7` and its tree of declarations

The files of this folder generate `../../blueprint/hsys_theorem_4_7_statement.tex`: the Rocq
statement of Theorem 4.7 of the manuscript, every declaration it refers to, and an explanation
of each. No proof is reproduced. The scripts are those of `../../../DPGPR2026/tools/statement`
(see its README); `tool.py` runs them on this folder.

The tree stops at the declarations of Rocq and MathComp and at the declarations of the account of
`dgpr_theorem_1_6` (`DPGPR2026/blueprint/dgpr_theorem_1_6_statement.tex`, `BOUNDARY` in
`project.py`).

After building the libraries, run the following in this folder to trace the theorem and regenerate its statement account.

```sh
python3 tool.py closure
python3 tool.py compare
python3 tool.py items check
python3 tool.py gen ../../blueprint/hsys_theorem_4_7_statement.tex
python3 tool.py atlas
```

Compile the DGPR statement account first to resolve the cross-references between PDFs.
