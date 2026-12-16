#!/usr/bin/env python3
"""Write ../../blueprint/blueprint.bib: the entries cited in ../../blueprint/hor_statements.tex, taken from
all-refs.bib of the manuscript and the bibliographies of the DGPR and hsys accounts, and the entry for hor.tex
(kept from the current blueprint.bib). Reports cited keys without an entry."""
import os, re
HERE = os.path.dirname(os.path.abspath(__file__))
BP = os.path.join(HERE, '..', '..', 'blueprint')
REPO = os.path.join(HERE, '..', '..', '..')
def entries(fn):
    t = open(fn, encoding='utf-8', errors='replace').read(); out = {}
    for m in re.finditer(r'@(\w+)\s*\{\s*([^,\s]+)\s*,', t):
        depth = 0; i = t.index('{', m.start())
        for j in range(i, len(t)):
            if t[j] == '{': depth += 1
            elif t[j] == '}':
                depth -= 1
                if depth == 0: break
        out.setdefault(m.group(2), t[m.start():j + 1])
    return out
E = {}
for fn in (os.path.join(BP, 'blueprint.bib'), os.path.join(os.environ.get('HOR_SRC', os.path.join(HERE, 'manuscript')), 'all-refs.bib'),
           os.path.join(REPO, 'Kolasinski2026hsys', 'blueprint', 'blueprint.bib'),
           os.path.join(REPO, 'DPGPR2026', 'blueprint', 'blueprint.bib')):
    if os.path.exists(fn):
        for k, v in entries(fn).items(): E.setdefault(k, v)
tex = open(os.path.join(BP, 'hor_statements.tex'), encoding='utf-8').read()
keys = sorted(set(k.strip() for m in re.finditer(r'\\cite[pt]?\*?(?:\[[^\]]*\])?\{([^}]*)\}', tex) for k in m.group(1).split(',')))
open(os.path.join(BP, 'blueprint.bib'), 'w', encoding='utf-8').write('\n\n'.join(E[k] for k in keys if k in E) + '\n')
print(len(keys), 'cited keys; without an entry:', [k for k in keys if k not in E])
