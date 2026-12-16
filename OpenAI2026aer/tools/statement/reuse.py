#!/usr/bin/env python3
"""Copy into expl/ the explanations of the accounts of Kolasinski2026hor, dgpr_theorem_1_6 and hsys_theorem_4_7 for the
declarations, files and context boxes of this account which they already explain (same key). Entries
already present in expl/ are kept. Run after tool.py closure; then tool.py items check."""
import os, re, glob, pickle, collections
HERE = os.path.dirname(os.path.abspath(__file__))
os.environ['STATEMENT_DIR'] = HERE
exec(open(os.path.join(HERE, 'sections.py')).read())
SRC = [os.path.join(HERE, '..', '..', '..', p, 'tools', 'statement', 'expl') for p in ('Kolasinski2026hor', 'DPGPR2026', 'Kolasinski2026hsys')]
def read(files):
    out = collections.OrderedDict()
    for fn in files:
        key = None; buf = []
        for line in open(fn, encoding='utf-8'):
            if line.startswith('@@'):
                if key: out.setdefault(key, ''.join(buf).rstrip() + '\n')
                key = ' '.join(line[2:].split()); buf = []
            else: buf.append(line)
        if key: out.setdefault(key, ''.join(buf).rstrip() + '\n')
    return out
old = read(sorted(f for d in SRC for f in glob.glob(os.path.join(d, '*.txt'))))
have = read(sorted(glob.glob(os.path.join(HERE, 'expl', '*.txt'))))
d = pickle.load(open(os.path.join(HERE, 'closure.pkl'), 'rb'))
CTX = ('Variable', 'Variables', 'Hypothesis', 'Hypotheses', 'Notation', 'Context', 'Let')
mods = set(); keys = set()
for n, v in d['nodes'].items():
    if n[0] == '@ROOTS': continue
    mods.add(n[0])
    if v['kind'] in CTX: continue
    nm = n[2] if n[1] == 'SIG' else (v['names'][0] if v['names'] else '?')
    keys.add('%s :: %s' % (n[0], nm))
order = [s for s, _ in SECTIONS]
new = collections.defaultdict(list)
for k, txt in old.items():
    if k in have: continue
    if k.startswith('ctx '): mod = k[4:].split(' :: ')[0]; ok = mod in mods
    elif k.startswith('file '): mod = k[5:]; ok = mod in mods
    else: mod = k.split(' :: ')[0]; ok = k in keys
    if ok: new[section_of(mod)].append((k, txt))
for sec, lst in new.items():
    fn = os.path.join(HERE, 'expl', '%02d_%s.txt' % (10 * (order.index(sec) + 1), sec))   # as items.py skeleton
    with open(fn, 'a', encoding='utf-8') as f:
        for k, txt in lst: f.write('@@ %s\n%s\n' % (k, txt))
print({s: len(l) for s, l in new.items()}, 'total', sum(map(len, new.values())))
