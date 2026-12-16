#!/usr/bin/env python3
"""Fill the TODO items of the context boxes in expl/*.txt whose quoted lines (up to whitespace) have an
explanation elsewhere: in ctx_table.txt (written by hand: blocks of quoted lines `> ...` followed by their
text, separated by blank lines), in another context box of this account, or, for lines `Local Notation`,
in a context box of the accounts of dgpr_theorem_1_6 and hsys_theorem_4_7. A text with a reference
\\ref{@name@} is copied only if `name` is a declaration of this account.

python3 fill_ctx.py [FILE...]  fill (only in the given expl files, by default in all), and report the
                              number of items filled and of TODO items left
python3 fill_ctx.py --top N  print the N most frequent quoted line groups still TODO, with their counts
"""
import os, sys, re, glob, pickle, collections
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
norm = lambda s: ' '.join(s.split())

def items(fn):
    """[(key, [quoted lines], [text lines])] of an expl file; key None for the head of the file"""
    out = []; key = None; quotes = []; text = []
    def flush():
        if key is not None and quotes: out.append((key, quotes, text))
    for line in open(fn, encoding='utf-8').read().split('\n'):
        if line.startswith('@@'):
            flush(); key = ' '.join(line[2:].split()); quotes = []; text = []
        elif line.startswith('> '):
            if text and any(t.strip() for t in text): flush(); quotes = []; text = []
            quotes.append(norm(line[2:])); text = []
        else:
            text.append(line)
    flush()
    return out

def text_of(t):
    return '\n'.join(t).strip()

names = set()
pkl = os.path.join(HERE, 'closure.pkl')
if os.path.exists(pkl):
    for n, v in pickle.load(open(pkl, 'rb'))['nodes'].items():
        names.update(x.split('.')[-1] for x in v.get('names', []))
def refs_ok(t):
    return all(r in names for r in re.findall(r'\\ref\{@([^@]*)@\}', t))

table = {}
tf = os.path.join(HERE, 'ctx_table.txt')
if os.path.exists(tf):
    for block in re.split(r'\n\s*\n', open(tf, encoding='utf-8').read()):
        ls = [l for l in block.split('\n') if l.strip() and not l.startswith('#')]
        q = [norm(l[2:]) for l in ls if l.startswith('> ')]
        t = '\n'.join(l for l in ls if not l.startswith('> ')).strip()
        if q and t: table[' / '.join(q)] = t
own = {}
for fn in sorted(glob.glob(os.path.join(HERE, 'expl', '*.txt'))):
    for key, q, t in items(fn):
        tx = text_of(t)
        if key.startswith('ctx ') and tx and tx != 'TODO': own.setdefault(' / '.join(q), tx)
other = {}
for d in ('DPGPR2026', 'Kolasinski2026hsys'):
    for fn in sorted(glob.glob(os.path.join(REPO, d, 'tools', 'statement', 'expl', '*.txt'))):
        for key, q, t in items(fn):
            tx = text_of(t)
            if key.startswith('ctx ') and tx and tx != 'TODO' and q[0].startswith('Local Notation'):
                other.setdefault(' / '.join(q), tx)

def dims_ok(qs, t):
    """a text naming a space R^x copies only if every letter of x occurs in the line: the same line can
    denote spaces of different dimensions in different files"""
    ids = set(re.findall(r"[A-Za-z_][\w']*", qs))
    return all(set(re.findall(r'[A-Za-z]', d)) <= ids for d in re.findall(r'\\R\^(\{[^}]*\}|\w)', t))

def lookup(qs):
    for src in (table, own, other):
        t = src.get(qs)
        if t and refs_ok(t) and (src is table or dims_ok(qs, t)): return t
    return None

if '--top' in sys.argv:
    N = int(sys.argv[sys.argv.index('--top') + 1]); c = collections.Counter()
    for fn in glob.glob(os.path.join(HERE, 'expl', '*.txt')):
        for key, q, t in items(fn):
            if key.startswith('ctx ') and text_of(t) == 'TODO' and not lookup(' / '.join(q)): c[' / '.join(q)] += 1
    for q, k in c.most_common(N): print('%4d  %s' % (k, q))
    sys.exit()

filled = left = 0
targets = [os.path.abspath(a) for a in sys.argv[1:]] or sorted(glob.glob(os.path.join(HERE, 'expl', '*.txt')))
for fn in targets:
    lines = open(fn, encoding='utf-8').read().split('\n')
    key = None; quotes = []; changed = False
    for i, line in enumerate(lines):
        if line.startswith('@@'): key = ' '.join(line[2:].split()); quotes = []; continue
        if line.startswith('> '):
            if i > 0 and not lines[i - 1].startswith('> '): quotes = []
            quotes.append(norm(line[2:])); continue
        if line.strip() == 'TODO' and key and key.startswith('ctx '):
            t = lookup(' / '.join(quotes))
            if t: lines[i] = t; filled += 1; changed = True
            else: left += 1
    if changed: open(fn, 'w', encoding='utf-8').write('\n'.join(lines))
print('filled', filled, '; context TODO items left', left)
