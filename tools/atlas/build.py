#!/usr/bin/env python3
"""Build ../../atlas/data/: core.js (declarations, references, map layout) and the detail
shards s/NNN.js (statements, source comments, context, explanations), loaded on demand."""
import os, sys, re, json, math, html, hashlib, collections, subprocess, glob as globmod, shutil
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import extract as X
from extract import REPO, LIBS, LIBDIR
STMT = os.path.join(REPO, 'DPGPR2026', 'tools', 'statement')
OUT = os.path.join(REPO, 'atlas', 'data')

nodes, ES, EP, R, skipped = X.run()
ids = sorted(nodes, key=lambda n: (LIBS.index(n[0].split('.')[0]), n[0], nodes[n]['s']))
num = {nid: i for i, nid in enumerate(ids)}
files = []; fidx = {}
for nid in ids:
    if nid[0] not in fidx: fidx[nid[0]] = len(files); files.append(nid[0])

def git(*a):
    return subprocess.run(['git', '-C', REPO] + list(a), capture_output=True, text=True).stdout
COMMIT = git('rev-parse', 'HEAD').strip()
blobs = {}
for line in git('ls-tree', '-r', COMMIT).splitlines():
    meta, path = line.split('\t', 1); blobs[path] = meta.split()[2]
def src_path(mp):
    lib, name = mp.split('.', 1); return '%s/theories/%s.v' % (LIBDIR[lib], name)
def pinned(mp):
    b = open(os.path.join(REPO, src_path(mp)), 'rb').read()
    return blobs.get(src_path(mp)) == hashlib.sha1(b'blob %d\0' % len(b) + b).hexdigest()

# ------------------------------------------------------------------ explanations (LaTeX subset -> HTML)
expl = {}
for fn in sorted(globmod.glob(os.path.join(STMT, 'expl', '*.txt'))):
    key = None; buf = []
    for line in open(fn, encoding='utf-8'):
        if line.startswith('@@'):
            if key: expl[key] = ''.join(buf).strip()
            key = ' '.join(line[2:].split()); buf = []
        else: buf.append(line)
    if key: expl[key] = ''.join(buf).strip()
GEN = re.compile(r'HB_unnamed|__canonical__|__to__|_rect$|^Build_')
def aliases(n):
    return sorted(set(a.split('.')[-1] for a in n['names'] if not GEN.search(a)) - {n['name']})
byname = collections.defaultdict(list)
for nid in ids:
    n = nodes[nid]
    for nm in [n['name']] + aliases(n): byname[nm].append(nid)
CITE = {'Federer1969': 'Fed69', 'Allard1972': 'All72', 'DePhilippis2018': 'DPDRG18',
        'DePhilippisGennaioliPigatiRindler2026': 'DPGPR26'}
texlist = []
def untex(s):
    for a, b in (('\\textbackslash{}', '\\'), ('\\_', '_'), ('\\^{}', '^'), ('\\~{}', '~'), ('\\`{}', '`'),
                 ('\\%', '%'), ('\\{', '{'), ('\\}', '}'), ('\\&amp;', '&amp;'), ('\\#', '#'), ('\\$', '$'),
                 ('\\textquotesingle{}', "'"), ('-{}', '-'), ('<{}', '<'), ('>{}', '>')):
        s = s.replace(a, b)
    return s
treeset = set()
def pick(code, here):
    cands = byname.get(code, [])
    for f in (lambda c: c[0] == here and c in treeset, lambda c: c in treeset, lambda c: c[0] == here, lambda c: True):
        c = list(dict.fromkeys(x for x in cands if f(x)))
        if len(c) == 1: return c[0]
        if c: return None
    return None
def code_link(code, here):
    c = pick(code, here)
    return '<a class="c" data-n="%d">%s</a>' % (num[c], code) if c else '<code>%s</code>' % code
def text_html(t, here):
    t = html.escape(t, quote=False)
    out = []; i = 0
    while True:
        j = t.find('\\rc{', i)
        if j < 0: out.append(t[i:]); break
        out.append(t[i:j]); k = j + 4; dp = 1
        while k < len(t) and dp:
            if t[k] == '\\' and k + 1 < len(t): k += 2; continue
            if t[k] == '{': dp += 1
            elif t[k] == '}': dp -= 1
            k += 1
        out.append('\x03' + untex(t[j+4:k-1]) + '\x04'); i = k
    t = ''.join(out)
    t = t.replace('``', '\u201c').replace("''", '\u201d')
    t = re.sub(r'`([^`]+)`', lambda m: code_link(' '.join(m.group(1).split()), here), t)
    t = t.replace('\x03', '<code>').replace('\x04', '</code>')
    def cite(m):
        loc = (m.group(1) or '').replace('~', ' ').replace('--', '\u2013')
        return '[%s%s]' % (CITE.get(m.group(2).strip(), m.group(2)), ', ' + ' '.join(loc.split()) if loc else '')
    t = re.sub(r'\\cite(?:\[([^\]]*)\])?\s*\{([^}]*)\}', cite, t)
    def ref(m):
        c = pick(m.group(1), here)
        return '<a class="c" data-n="%d">%s</a>' % (num[c], m.group(1)) if c else m.group(1)
    t = re.sub(r'\\ref\{@([\w.]+)@\}', ref, t)
    t = re.sub(r'\\emph\{([^}]*)\}', r'<em>\1</em>', t)
    t = t.replace("\\'e", '\u00e9').replace('\\,', '\u2009').replace('---', '\u2014').replace('--', '\u2013')
    return t.replace('~', '\u00a0')
def latex_html(src, here):
    src = re.sub(r'\\label\{[^}]*\}', '', src)
    parts = re.split(r'(\\begin\{(?:displaymath|gather)\}.*?\\end\{(?:displaymath|gather)\}|\$[^$]*\$)', src, flags=re.S)
    out = []
    for p in parts:
        if p.startswith('$'):
            tex = ' '.join(p[1:-1].split()); texlist.append(tex)
            out.append('<span class="tex">%s</span>' % html.escape(tex, quote=False))
        elif p.startswith('\\begin{'):
            env = re.match(r'\\begin\{(\w+)\}', p).group(1)
            body = p[len('\\begin{%s}' % env):-len('\\end{%s}' % env)].strip()
            body = re.sub(r'\s*\\,\s*[.,;]\s*$', '', body)
            if env == 'gather': body = '\\begin{gathered}' + body + '\\end{gathered}'
            body = ' '.join(body.split()); texlist.append(body)
            out.append('<div class="tex">%s</div>' % html.escape(body, quote=False))
        else: out.append(text_html(p, here))
    paras = [x.strip() for x in re.split(r'\n\s*\n', ''.join(out)) if x.strip()]
    return ''.join('<p>%s</p>' % ' '.join(x.split('\n')) for x in paras)
def expl_key(nid):
    n = nodes[nid]
    return '%s :: %s' % (nid[0], n['name'] if n['kind'] != 'inst' else 'HB.instance@%d' % n['line'])
for nid in ids:
    if expl_key(nid) in expl: treeset.add(nid)
root = next(n for n in ids if expl_key(n) == 'DPGPR.DgprTheorem16 :: dgpr_theorem_1_6')

# ------------------------------------------------------------------ documentation pages of the subprojects
bp = {}; doc_files = collections.OrderedDict()
def md_plain(s):
    s = re.sub(r'\[([^\]]*)\]\([^)]*\)', r'\1', s)
    return ' '.join(s.replace('\\|', '|').replace('`', '').split())
for lib in ('DPGPR', 'DPDRG', 'Allard'):
    for p in sorted(globmod.glob(os.path.join(REPO, LIBDIR[lib], 'docs', '*.md'))):
        base = os.path.basename(p)[:-3]
        if base == 'divergences': continue
        txt = open(p, encoding='utf-8').read()
        title = next((l[2:].strip() for l in txt.splitlines() if l.startswith('# ')), base)
        cnt = collections.Counter()
        for line in txt.splitlines():
            w = 3 if line.startswith('|') else 1
            for f in re.findall(r'\b((?:Dgpr|Ddg|Allard)\w+)\.v\b', line): cnt[lib + '.' + f] += w
            if line.startswith('|') and not set(line) <= set('|- '):
                cells = [c.strip() for c in re.split(r'(?<!\\)\|', line.strip().strip('|'))]
                if len(cells) >= 2:
                    for nm in re.findall(r'`([A-Za-z_][\w.\']*)`', cells[1]): bp.setdefault((lib, nm), md_plain(cells[0]))
        doc_files[(lib, base)] = (title, cnt)

# ------------------------------------------------------------------ Federer: sections of the book
FSEC = {'1.1': 'Tensor products', '1.2': 'Graded algebras', '1.3': 'The exterior algebra of a vectorspace',
 '1.4': 'Alternating forms and duality', '1.5': 'Interior multiplications', '1.6': 'Simple m-vectors',
 '1.7': 'Inner products', '1.8': 'Mass and comass', '1.9': 'The symmetric algebra of a vectorspace',
 '1.10': 'Symmetric forms and polynomial functions', '2.1': 'Measures and measurable sets',
 '2.2': 'Borel and Suslin sets', '2.3': 'Measurable functions', '2.4': 'Lebesgue integration',
 '2.5': 'Linear functionals', '2.6': 'Product measures', '2.7': 'Invariant measures', '2.8': 'Covering theorems',
 '2.9': 'Derivates', '2.10': 'Carath\u00e9odory\u2019s construction', '3.1': 'Differentials and tangents',
 '3.2': 'Area and coarea of Lipschitzian maps', '3.3': 'Structure theory',
 '3.4': 'Some properties of highly differentiable functions', '4.1': 'Differential forms and currents',
 '4.2': 'Deformations and compactness', '4.3': 'Slicing', '4.4': 'Homology groups',
 '4.5': 'Normal currents of dimension n in R\u207f', '5.1': 'Integrands and minimizing currents',
 '5.2': 'Regularity of solutions of certain differential equations', '5.3': 'Excess and smoothness',
 '5.4': 'Further results on area minimizing currents'}
FCH = {'1': 'Grassmann algebra', '2': 'General measure theory', '3': 'Rectifiability',
       '4': 'Homological integration theory', '5': 'Applications to the calculus of variations'}
def fitem(nid):
    n = nodes[nid]; it = n['item']
    if it and '%d.%d' % it[:2] in FSEC: return it
    fi = R[nid[0]]['fileitem']
    if fi and '%d.%d' % fi in FSEC: return (fi[0], fi[1], 0)
    return None
FIT = {nid: fitem(nid) for nid in ids if nid[0].startswith('Federer')}

# ------------------------------------------------------------------ layout
class Box:
    def __init__(self, title, level, lib, children=None, leaves=None):
        self.title, self.level, self.lib = title, level, lib
        self.children = children or []; self.leaves = leaves or []
        self.x = self.y = self.w = self.h = 0.0
HEAD = {0: 0.0, 1: 4.6, 2: 2.8, 3: 1.7}
PAD = {0: 0.0, 1: 1.6, 2: 1.0, 3: 0.6}
def size(b):
    hd, pd = HEAD[b.level], PAD[b.level]
    if b.leaves:
        n = len(b.leaves)
        cols = max(5 if b.level == 3 else 4, math.ceil(math.sqrt(1.9 * n)))
        b.cols = cols
        b.w, b.h = cols + 2 * pd - 0.2, math.ceil(n / cols) + hd + 2 * pd - 0.2
        return
    for c in b.children:
        if hasattr(b, 'child_aspect') and not hasattr(c, 'aspect'): c.aspect = b.child_aspect
        size(c)
    gap = 1.4 if b.level <= 1 else 0.8
    area = sum((c.w + gap) * (c.h + gap) for c in b.children)
    target = max(max(c.w for c in b.children), getattr(b, 'target', None) or math.sqrt(area * getattr(b, 'aspect', 1.5)))
    x = y = rowh = 0.0; maxw = 0.0
    for c in b.children:
        if x > 0 and x + c.w > target + 1e-9: x = 0.0; y += rowh + gap; rowh = 0.0
        c.rx, c.ry = x, y; x += c.w + gap; rowh = max(rowh, c.h); maxw = max(maxw, x - gap)
    b.w = maxw + 2 * pd; b.h = y + rowh + hd + 2 * pd
    b.area = b.w * b.h
def place(b, x, y, pos, rects):
    b.x, b.y = x, y; hd, pd = HEAD[b.level], PAD[b.level]
    if b.level > 0:
        rects.append([round(x, 1), round(y, 1), round(b.w, 1), round(b.h, 1), b.level, LIBS.index(b.lib), b.title])
    if b.leaves:
        for i, nid in enumerate(b.leaves): pos[nid] = (x + pd + 0.4 + i % b.cols, y + hd + pd + 0.4 + i // b.cols)
        return
    for c in b.children: place(c, x + pd + c.rx, y + hd + pd + c.ry, pos, rects)

fdeps = collections.defaultdict(set)
for nid in ids:
    if nid[0].startswith('Federer'): continue
    for x in ES[nid] + EP[nid]:
        if x[0] != nid[0] and not x[0].startswith('Federer'): fdeps[nid[0]].add(x[0])
_fd = {}
def fdepth(f):
    if f not in _fd:
        _fd[f] = 0; _fd[f] = 1 + max([fdepth(x) for x in fdeps[f]] or [0])
    return _fd[f]
sys.setrecursionlimit(100000)
byfile = collections.defaultdict(list)
for nid in ids: byfile[nid[0]].append(nid)
def file_box(mp, lib): return Box(mp.split('.', 1)[1] + '.v', 3, lib, leaves=byfile[mp])
def sub_band(lib, title, order):
    keys = sorted([k for k in doc_files if k[0] == lib], key=lambda k: order.index(k[1]) if k[1] in order else 99)
    assigned = {}
    mine_all = [f for f in byfile if f.split('.')[0] == lib]
    for f in mine_all:
        best = max(keys, key=lambda k: (doc_files[k][1].get(f, 0), -keys.index(k)), default=None)
        if best is not None and doc_files[best][1].get(f, 0) > 0: assigned[f] = best
    districts = []
    for k in keys:
        mine = sorted([f for f in assigned if assigned[f] == k], key=lambda f: (-fdepth(f), f))
        if mine: districts.append(Box(re.sub(r'\s*\((blueprint|printed)[^)]*\)', '', doc_files[k][0]), 2, lib,
                                      children=[file_box(f, lib) for f in mine]))
    rest = sorted([f for f in mine_all if f not in assigned], key=lambda f: (-fdepth(f), f))
    if rest: districts.append(Box('Other files', 2, lib, children=[file_box(f, lib) for f in rest]))
    return Box(title, 1, lib, children=districts)
dpgpr = sub_band('DPGPR', 'DPGPR2026 \u2014 De Philippis, Gennaioli, Pigati, Rindler: Theorems 1.1 and 1.6',
                 ['varifolds', 'main-theorem', 'entropy', 'heat-objects', 'geometry', 'heat-kernel', 'classes-ibp', 'linear-algebra'])
dpdrg = sub_band('DPDRG', 'DPDRG2018 \u2014 De Philippis, De Rosa, Ghiraldin: Appendix A', ['appendixA'])
allard = sub_band('Allard', 'Allard1972 \u2014 Allard: On the first variation of a varifold',
                  ['section4', 'section3', 'section2', 'section1'])
chapters = []
for ch in '12345':
    secs = []
    for key, title in FSEC.items():
        if not key.startswith(ch + '.'): continue
        a, b_ = map(int, key.split('.'))
        ns = [nid for nid, it in FIT.items() if it and it[0] == a and it[1] == b_]
        if not ns: continue
        by = collections.defaultdict(list)
        for nid in ns: by[FIT[nid][2]].append(nid)
        blocks = [Box(('%s.%d' % (key, it)) if it else key + ' \u00b7 general', 3, 'Federer',
                      leaves=sorted(by[it], key=lambda n: (n[0], nodes[n]['s']))) for it in sorted(by, key=lambda i: (i == 0, i))]
        secs.append(Box('%s %s' % (key, title), 2, 'Federer', children=blocks))
    if secs: chapters.append(Box('Federer, chapter %s \u2014 %s' % (ch, FCH[ch]), 1, 'Federer', children=secs))
other = [nid for nid, it in FIT.items() if it is None]
if other:
    by = collections.defaultdict(list)
    for nid in other: by[re.match(r'[A-Z][a-z0-9]*', nid[0].split('.', 1)[1]).group()].append(nid)
    chapters.append(Box('Federer library \u2014 not attributed to a section of the book', 1, 'Federer',
        children=[Box('Supporting declarations', 2, 'Federer', children=[Box(k + '\u2026', 3, 'Federer', leaves=by[k]) for k in sorted(by)])]))
# widths: one row for the three papers, then the chapters of the book in rows of equal width
for c in chapters + [dpgpr, dpdrg, allard]: size(c)
total = sum(c.area for c in chapters + [dpgpr, dpdrg, allard])
WIDTH = math.sqrt(1.75 * total); G1 = 1.8
def fit_row(boxes, width):
    """give each box a target width proportional to its area, so that the heights agree"""
    tot = sum(b.area for b in boxes)
    for b in boxes:
        b.target = max(30.0, (width - G1 * (len(boxes) - 1)) * b.area / tot) - 2 * PAD[1]
        if hasattr(b, 'aspect'): del b.aspect
        size(b)
    x = 0.0
    for b in boxes: b.rx = x; x += b.w + G1
    return x - G1, max(b.h for b in boxes)
rows = [[dpgpr, allard, dpdrg]]
row = []; acc = 0.0
for c in chapters:                       # chapters: fill rows up to about a third of the total area each
    row.append(c); acc += c.area
    if acc > 0.36 * sum(x.area for x in chapters): rows.append(row); row = []; acc = 0.0
if row:                                  # a small remainder joins the last row
    if len(rows) > 1 and acc < 0.12 * sum(x.area for x in chapters): rows[-1].extend(row)
    else: rows.append(row)
pos, rects = {}, []; y = 0.0; maxw = 0.0
for boxes in rows:
    w, h = fit_row(boxes, WIDTH)
    for b in boxes: place(b, b.rx, y, pos, rects)
    y += h + 2.4; maxw = max(maxw, w)
MAPW, MAPH = maxw, y - 2.4
assert len(pos) == len(ids)

# ------------------------------------------------------------------ core and shards
PRINC = re.compile(r'^(dgpr_(lemma|theorem)_\d|ddg_lemma_A_\d$|allard_\d)')
KCH = {'thm': 't', 'def': 'd', 'sig': 's', 'inst': 'i'}
core = dict(n=[], k='', f=[], ln=[], x=[], y=[], pl={}, fg={}, a={}, b={}, it={}, s=[], p=[])
itemtab = {}; kch = []
for i, nid in enumerate(ids):
    n = nodes[nid]; lib = nid[0].split('.')[0]
    core['n'].append(n['name']); kch.append(KCH[n['kind']]); core['f'].append(fidx[nid[0]]); core['ln'].append(n['line'])
    core['x'].append(round(pos[nid][0], 1)); core['y'].append(round(pos[nid][1], 1))
    if n['pl']: core['pl'][i] = n['pl']
    fg = (1 if nid in treeset else 0) | (2 if PRINC.match(n['name']) else 0)
    if fg: core['fg'][i] = fg
    al = aliases(n)
    if al: core['a'][i] = al[:24]
    d = bp.get((lib, n['name']))
    if d: core['b'][i] = d
    if lib == 'Federer' and n['item'] and '%d.%d' % n['item'][:2] in FSEC:
        it = '%d.%d' % n['item'][:2] + ('.%d' % n['item'][2] if n['item'][2] else '')
        core['it'][i] = itemtab.setdefault(it, len(itemtab))
    core['s'].append([num[t] for t in ES[nid]]); core['p'].append([num[t] for t in EP[nid]])
core['k'] = ''.join(kch)
core['items'] = [k for k, _ in sorted(itemtab.items(), key=lambda kv: kv[1])]
core['files'] = [f.split('.', 1)[1] for f in files]
core['fl'] = [LIBS.index(f.split('.')[0]) for f in files]
core['fp'] = [1 if pinned(f) else 0 for f in files]
core['rects'] = rects

notes = open(os.path.join(STMT, 'sec_theorem_after.tex'), encoding='utf-8').read()
note_html = []
for t, b in zip(['The statement in the notation of Federer and Allard', 'Comparison with Theorem 1.6 of the paper',
                 'Features of the encoding'], re.findall(r'\\begin\{miniremark\}(.*?)\\end\{miniremark\}', notes, flags=re.S)):
    b = b.replace('~\\ref{mr:transcription}', ' the transcription above')
    note_html.append(dict(t=t, h=latex_html('\n'.join(l.strip() for l in b.strip().split('\n')), root[0])))

if os.path.isdir(os.path.join(OUT, 's')): shutil.rmtree(os.path.join(OUT, 's'))
os.makedirs(os.path.join(OUT, 's'))
shard_starts = []; cur = {}; cur_ctx = []; cur_ctx_idx = {}; cur_size = 0; nexpl = 0; total_bytes = 0
def flush():
    global cur, cur_ctx, cur_ctx_idx, cur_size, total_bytes
    if not cur: return
    js = 'ATLAS_SHARD(%d,%s);\n' % (len(shard_starts) - 1, json.dumps(dict(c=cur_ctx, n=cur), ensure_ascii=False, separators=(',', ':')))
    open(os.path.join(OUT, 's', '%04d.js' % (len(shard_starts) - 1)), 'w', encoding='utf-8').write(js)
    total_bytes += len(js.encode()); cur = {}; cur_ctx = []; cur_ctx_idx = {}; cur_size = 0
prev_file = None
for i, nid in enumerate(ids):
    n = nodes[nid]
    if not shard_starts or (cur_size > 220000 and nid[0] != prev_file) or cur_size > 600000:
        flush(); shard_starts.append(i)
    prev_file = nid[0]
    o = dict(c=n['code'])
    if n['doc']: o['d'] = n['doc']
    cx = []
    for k in n['ctx']:
        key = (nid[0], k)
        if key not in cur_ctx_idx: cur_ctx_idx[key] = len(cur_ctx); cur_ctx.append(R[nid[0]]['ctx'][k][2])
        cx.append(cur_ctx_idx[key])
    if cx: o['x'] = cx
    k = expl_key(nid)
    if k in expl: o['e'] = latex_html(expl[k], nid[0]); nexpl += 1
    if nid == root: o['notes'] = note_html
    cur[i] = o; cur_size += len(n['code']) + len(n['doc']) + (len(o.get('e', '')))
flush()
core['meta'] = dict(root=num[root], libs=LIBS, dirs=[LIBDIR[l] for l in LIBS],
    repo='https://github.com/sk197876/math/blob/main/', w=round(MAPW, 1), h=round(MAPH, 1),
    shards=shard_starts, counts=dict(nodes=len(ids), files=len(files), stmt=sum(len(ES[n]) for n in ids),
    proof=sum(len(EP[n]) for n in ids), tree=len(treeset), expl=nexpl))
js = 'window.ATLAS = ' + json.dumps(core, ensure_ascii=False, separators=(',', ':')) + ';\n'
open(os.path.join(OUT, 'core.js'), 'w', encoding='utf-8').write(js)
json.dump(sorted(set(texlist)), open(os.path.join(HERE, 'tex-snippets.json'), 'w'), ensure_ascii=False)
print('declarations', len(ids), 'files', len(files), 'skipped', dict(skipped))
print('explanations matched', nexpl, 'of', len([k for k in expl if not k.startswith('ctx ')]), '; root', nodes[root]['name'])
print('core.js %.1f MB; %d shards, %.1f MB; map %.0f x %.0f' % (len(js.encode()) / 1e6, len(shard_starts), total_bytes / 1e6, MAPW, MAPH))
print('unpinned files', sum(1 for x in core['fp'] if not x), '; Federer unattributed', len(other), '; items', len(itemtab))
print('bands', [(r[6][:26], r[2], r[3]) for r in rects if r[4] == 1])
