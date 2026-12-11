"""The account generated from this folder: the root of its tree, the libraries of the tree and the
account whose declarations it does not repeat. The tools of this folder (closure.py, compare.py,
gen.py, items.py, dump.py) read the project.py of the folder STATEMENT_DIR, by default this one."""

# The declaration at the root of the tree: (module, name).
ROOT = ('DPGPR.DgprTheorem16', 'dgpr_theorem_1_6')

# The libraries of the tree: logical name -> (folder of the repository, directory of the .glob
# files). ATLAS_GLOB_<LIB> overrides the directory, for instance ATLAS_GLOB_ALLARD.
LIBS = {
    'Federer': ('Federer1969', 'Federer1969/theories'),
    'Allard': ('Allard1972', 'Allard1972/theories'),
    'DPDRG': ('DPDRG2018', 'DPDRG2018/theories'),
    'DPGPR': ('DPGPR2026', 'DPGPR2026/theories'),
}

# Another account whose declarations are not repeated, or None (see the project.py of
# Kolasinski2026hsys/tools/statement).
BOUNDARY = None

# The atlas (../atlas/build.py). Paths are relative to this folder. 'roots': libraries mapped
# completely, with proof references; 'required': libraries of which only the modules required by
# the mapped modules are mapped; 'libs': the order of all libraries of the map. 'rows': the bands
# of the map from top to bottom; a band is a library with its regions ('docs': the order of its
# docs/*.md pages; 'blueprint': regions by the sections of a blueprint naming the files;
# 'pages': regions by the pages of a book cited in the source comments), a 'group' of
# libraries with one region each, or 'Federer', the chapters of Federer's book. 'width': the
# outer width of a band in a row (the rest is shared in proportion to the declarations);
# 'aspect': the aspect ratio of its regions.
ATLAS = dict(
    out='../../atlas',
    snippets='../atlas/tex-snippets.json',
    root_label='Theorem 1.6',
    roots=['DPGPR', 'DPDRG'],
    required=['Allard'],
    libs=['DPGPR', 'DPDRG', 'Allard', 'Federer'],
    rows=[
        [dict(lib='DPGPR', title='DPGPR2026 — De Philippis, Gennaioli, Pigati, Rindler: Theorems 1.1 and 1.6',
              docs=['varifolds', 'main-theorem', 'entropy', 'heat-objects', 'geometry', 'heat-kernel',
                    'classes-ibp', 'linear-algebra'])],
        [dict(lib='Allard', title='Allard1972 — Allard: On the first variation of a varifold',
              docs=['section3', 'section2'], width=136.0, aspect=4.5),
         dict(lib='DPDRG', title='DPDRG2018 — De Philippis, De Rosa, Ghiraldin: Appendix A',
              docs=['appendixA'], aspect=4.0)],
        'Federer'],
    principal=r'^(dgpr_(lemma|theorem)_\d|ddg_lemma_A_\d$|allard_\d)',
    notes=['The statement in the notation of Federer and Allard', 'Comparison with Theorem 1.6 of the paper',
           'Features of the encoding'],
    quick=[['dgpr_theorem_1_6', 'Theorem 1.6'], ['dgpr_theorem_1_1_rectifiable', 'Theorem 1.1'],
           ['dgpr_lemma_3_1', 'Lemma 3.1'], ['dgpr_lemma_3_2', 'Lemma 3.2'], ['dgpr_upper_entropy', '(4.1)'],
           ['dgpr_lower_entropy', '(4.2)'], ['dgpr_compact_case_general', 'compact case'],
           ['ddg_lemma_A_2', 'DDG Lemma A.2'], ['allard_3_5_1_b', 'Allard 3.5(1)(b)'],
           ['allard_2_4_1', 'Allard 2.4(1)']],
    regions='Regions are the files of the three subprojects, grouped by documentation page, and the '
            'sections of Federer’s book.',
    linked=None,
)
