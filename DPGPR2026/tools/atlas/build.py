#!/usr/bin/env python3
"""Build the data.js of an atlas: nodes, references, code, explanations and the layout of the map.
The account and the atlas are those of the folder STATEMENT_DIR (its project.py: ATLAS), by default
../statement, whose atlas is ../../atlas."""
import os, sys, re, json, math, html, hashlib, collections, subprocess, glob as globmod, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import extract as X
from extract import g, cl, REPO, LIBDIR, SUB, ATLAS
STMT = g.PROJ
OUT = os.path.normpath(os.path.join(STMT, ATLAS['out']))
sys.path.insert(0, g.TOOLS)
import gen as T          # the LaTeX account: its layout, its explanations by lines, its context boxes
for _f in T.files: T.emit_file(_f, [])     # fills T.CTX_BOXES and T.CTX_SENT

# with a boundary, the statement tree of the atlas is that of the account: the declarations it
# explains (T.items); those of the other account which they reach (T.bitems) are explained there
BND = set(T.bitems) if T.BOUNDARY else set()
nodes, ES, EP, treeset, root, mods = X.build(set(T.items) if T.BOUNDARY else None)
if root == cl.VROOT:
    # several roots (ROOTS in project.py): the atlas is rooted at ATLAS['root'] = (module, name)
    rootset = list(T.nodes[cl.VROOT]['deps'])
    _m = g.mod(ATLAS['root'][0])
    root = next((ATLAS['root'][0], _m.sentence_at(d[1])) for d in _m.defs
                if d[4] == ATLAS['root'][1] and d[0] not in ('var', 'sec', 'binder'))
    if ATLAS.get('item_proofs'):
        # proof links between roots: from a root of a library of ATLAS['item_proofs'] to every root which its
        # proof reaches through declarations of those libraries that are not roots (statements and proofs)
        _libs = tuple(l + '.' for l in ATLAS['item_proofs']); _stop = set(rootset); _cache = {}
        def _refs(x):
            if x not in _cache:
                try:
                    nx = X.make_node(x, True)
                    _cache[x] = [y for y in X.expand(nx.stmt_refs + nx.proof_refs, x[0], follow_vars=False) if y != x]
                except Exception:
                    _cache[x] = []
            return _cache[x]
        for r in rootset:
            if not r[0].startswith(_libs): continue
            seen, hits, todo = {r}, [], list(_refs(r))
            while todo:
                x = todo.pop()
                if x in seen: continue
                seen.add(x)
                if x in _stop: hits.append(x); continue
                if x[0].startswith(_libs) and x[1] != 'SIG': todo.extend(_refs(x))
            EP[r] = [h for h in hits if h in nodes and h not in ES[r]]
ids = sorted(nodes, key=lambda n: (n[0], nodes[n].s))
num = {nid: i for i, nid in enumerate(ids)}
BNUM = set(num[n] for n in BND if n in num)
LIBS = ATLAS['libs']
assert set(LIBS) >= set(n[0].split('.')[0] for n in ids), set(n[0].split('.')[0] for n in ids) - set(LIBS)

# ------------------------------------------------------------------ git: pinned commit and blobs
def git(*a):
    return subprocess.run(['git', '-C', REPO] + list(a), capture_output=True, text=True).stdout
COMMIT = git('rev-parse', 'HEAD').strip()
blobs = {}
for line in git('ls-tree', '-r', COMMIT).splitlines():
    meta, path = line.split('\t', 1)
    blobs[path] = meta.split()[2]
def blob_hash(b):
    return hashlib.sha1(b'blob %d\0' % len(b) + b).hexdigest()
def src_path(mp):
    lib, name = mp.split('.', 1)
    return '%s/theories/%s.v' % (LIBDIR[lib], name)
pinned = {}
def is_pinned(mp):
    if mp not in pinned:
        pinned[mp] = blobs.get(src_path(mp)) == blob_hash(g.mod(mp).src)
    return pinned[mp]

# ------------------------------------------------------------------ code -> HTML
VERN = (r'(?:Local\s+|Global\s+|#\[[a-z]+\]\s+)?(?:HB\.instance\s+Definition|Definition|Lemma|Theorem|Corollary|Record|'
        r'Structure|Inductive|Fixpoint|Variables?|Hypothes[ie]s|Notation|Section|End|Module\s+Type|Module|'
        r'Parameter|Axiom|Proof|Defined|Coercion|Canonical|Context)\b')
GALL = r'\b(?:forall|exists2|exists|fun|match|with|end|let|in|if|then|else|fix|return|as|is|of|Type|Prop|Set)\b'

def comment_spans(b):
    out = []; i = 0; n = len(b); dp = 0; st = None
    while i < n:
        if dp == 0 and b[i:i+1] == b'"':
            j = b.find(b'"', i + 1); i = n if j < 0 else j + 1; continue
        if b[i:i+2] == b'(*':
            if dp == 0: st = i
            dp += 1; i += 2; continue
        if b[i:i+2] == b'*)' and dp > 0:
            dp -= 1; i += 2
            if dp == 0: out.append((st, i))
            continue
        i += 1
    return out

def layout_kind(nid, text):
    """the kind of a declaration for the layout of gen.py: its vernacular keyword, or 'sig'"""
    if nid in T.nodes: return T.nodes[nid]['kind']
    if nid[1] == 'SIG': return 'sig'
    w = text.split()
    return w[1] if w[0] in ('Local', 'Global', '#[local]', '#[global]', '#[export]') and len(w) > 1 else w[0]

def render(mp, s, e, selfid=None, kind=None, extra=None):
    """HTML of the bytes [s,e) of module mp, one line of the display for each line; the layout
    of a declaration of the given kind is that of the LaTeX account (layout_edits of gen.py),
    which differs from the source only in whitespace"""
    m = g.mod(mp)
    b = bytearray(m.src[s:e])
    for cs, ce in comment_spans(bytes(b)):
        for i in range(cs, ce):
            if b[i] != 10: b[i] = 32
    b = bytes(b)
    spans = []; used = []
    def free(a, z): return all(z <= x or a >= y for x, y in used)
    for dd in m.defs:
        if s <= dd[1] < e and dd[0] not in ('sec', 'mod', 'modtype', 'binder'):
            a, z = dd[1] - s, dd[2] + 1 - s
            if free(a, z) and re.fullmatch(rb"[\w.']+", b[a:z]):
                spans.append((a, z, 'd', None)); used.append((a, z))
    for ref in m.refs_in(s, e):
        a, z = ref[0] - s, ref[1] + 1 - s
        if not free(a, z) or not re.fullmatch(rb"@?[\w.']+", b[a:z]): continue
        kd = ref[5]
        if kd in ('lib', 'sec', 'mod', 'modtype', 'not'): continue
        if kd == 'var':
            continue
        if not g.internal(ref[2]):
            spans.append((a, z, 'x', None)); used.append((a, z)); continue
        t = X.lookup(ref, mp)
        if t is None: continue
        if t[0] == 'ctx':
            spans.append((a, z, 'a', None))
        elif t[1] == selfid:
            spans.append((a, z, 'd', None))
        elif t[1] in num:
            spans.append((a, z, 'n', num[t[1]]))
        elif extra is not None and t[1] in extra:
            spans.append((a, z, 'p', extra[t[1]]))
        else:
            continue
        used.append((a, z))
    txt = b.decode('utf-8')
    for mm in re.finditer(VERN, txt, flags=re.M):
        a, z = mm.span()
        ls = txt.rfind('\n', 0, a) + 1
        if txt[ls:a].strip() == '' and free(a, z):
            spans.append((a, z, 'k', None)); used.append((a, z))
    for mm in re.finditer(GALL, txt):
        a, z = mm.span()
        if free(a, z) and (a == 0 or txt[a-1] not in "._'"):
            spans.append((a, z, 'g', None)); used.append((a, z))
    spans.sort()
    edits = T.layout_edits(txt, kind) if kind else []
    for a, z, new in edits:
        assert (txt[a:z] == '' or txt[a:z].isspace()) and new.isspace() and free(a, z)
    def plain(i, j):
        r = []; p = i
        for a, z, new in edits:
            if i <= a and z <= j:
                r.append(html.escape(txt[p:a], quote=False)); r.append(new); p = z
        r.append(html.escape(txt[p:j], quote=False))
        return ''.join(r)
    out = []; pos = 0
    for a, z, c, tgt in spans:
        out.append(plain(pos, a))
        tok = html.escape(txt[a:z], quote=False)
        if c == 'n': out.append('<a data-n="%d"%s>%s</a>' % (tgt, ' class="o"' if tgt in BNUM else '', tok))
        elif c == 'p': out.append('<a data-p="%s">%s</a>' % (tgt, tok))
        else: out.append('<span class="%s">%s</span>' % (c, tok))
        pos = z
    out.append(plain(pos, len(txt)))
    # the lines of the display, as in render_code of gen.py: runs of blank lines left by comments
    # become one blank line, and none at the end
    lines = [l.rstrip() for l in ''.join(out).split('\n')]
    lines = [l for i, l in enumerate(lines) if l.strip() or (i > 0 and lines[i-1].strip() and i + 1 < len(lines))]
    return '\n'.join(lines)

def html_plain(code):
    """the source text of the lines of rendered code"""
    return [html.unescape(re.sub(r'<[^>]*>', '', l)) for l in code.split('\n')]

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

byname = collections.defaultdict(list)
for nid in ids:
    n = nodes[nid]
    for nm in set([n.name] + [x.split('.')[-1] for x in n.names]):
        byname[nm].append(nid)
CITE = {'Federer1969': 'Fed69', 'Allard1972': 'All72', 'DePhilippis2018': 'DPDRG18',
        'DePhilippisGennaioliPigatiRindler2026': 'DPGPR26', 'Kolasinski2026': 'Kol26', 'Gilbarg2001': 'GT01'}
CITE.update(ATLAS.get('cite', {}))   # further citation labels of an account
texlist = []      # every math snippet, for the KaTeX check

def untex(s):
    for a, b in (('\\textbackslash{}', '\\'), ('\\_', '_'), ('\\^{}', '^'), ('\\~{}', '~'), ('\\`{}', '`'),
                 ('\\%', '%'), ('\\{', '{'), ('\\}', '}'), ('\\&amp;', '&amp;'), ('\\#', '#'), ('\\$', '$'),
                 ('\\textquotesingle{}', "'"), ('-{}', '-'), ('<{}', '<'), ('>{}', '>'), ('\\char64', '@')):
        s = s.replace(a, b)
    return s

def code_link(code, here):
    cands = byname.get(code, [])
    same = [c for c in cands if c[0] == here]
    cands = list(dict.fromkeys(same or cands))
    if len(cands) == 1:
        return '<a class="%s" data-n="%d">%s</a>' % ('c o' if cands[0] in BND else 'c', num[cands[0]], code)
    return '<code>%s</code>' % code

def text_html(t, here):
    t = html.escape(t, quote=False)
    # \rc{...} with balanced braces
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
        key = CITE.get(m.group(2).strip(), m.group(2))
        return '[%s%s]' % (key, ', ' + ' '.join(loc.split()) if loc else '')
    t = re.sub(r'\\cite(?:\[([^\]]*)\])?\s*\{([^}]*)\}', cite, t)
    def ref(m):
        c = list(dict.fromkeys(byname.get(m.group(1), [])))
        return ('<a class="%s" data-n="%d">%s</a>' % ('c o' if c[0] in BND else 'c', num[c[0]], m.group(1))
                if len(c) == 1 else m.group(1))
    t = re.sub(r'\\ref\{@([\w.]+)@\}', ref, t)
    t = re.sub(r'\\emph\{([^}]*)\}', r'<em>\1</em>', t)
    t = t.replace("\\'e", '\u00e9').replace('\\,', '\u2009').replace('---', '\u2014').replace('--', '\u2013')
    t = t.replace('~', '\u00a0')
    # inline code without spaces, such as '->', is not broken across lines
    t = re.sub(r'<code>([^<\s]*)</code>', r'<code class="nw">\1</code>', t)
    return t

def latex_html(src, here):
    src = re.sub(r'\\label\{[^}]*\}', '', src)
    # inline math may contain \text{...} with inline math in it
    parts = re.split(r'(\\begin\{(?:displaymath|gather|equation)\}.*?\\end\{(?:displaymath|gather|equation)\}'
                     r'|\$(?:[^$\\]|\\text\{(?:[^{}$]|\$[^$]*\$|\{[^{}]*\})*\}|\\.)*\$)', src, flags=re.S)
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
        else:
            out.append(text_html(p, here))
    h = ''.join(out)
    paras = [x.strip() for x in re.split(r'\n\s*\n', h) if x.strip()]
    return ''.join('<p>%s</p>' % ' '.join(x.split('\n')) for x in paras)

def by_lines(raw):
    return re.search(r'^> ', raw, flags=re.M) is not None

def line_items(key, raw, code, here, a=0, z=None):
    """(preamble, items) of an explanation by lines of the displayed code: each item is
    [first line, end line, HTML of its text], with the lines of the code quoted by the item, as in
    the LaTeX account (parse_items and match_items of gen.py); only the items meeting the lines
    [a, z) of the code, clipped to them and counted from a"""
    pre, its = T.parse_items(raw)
    rng = T.match_items(key, its, '\n'.join(code.split('\n')))
    z = len(code.split('\n')) if z is None else z
    out = []
    for (src, txt), (x, y) in zip(its, rng):
        if y <= a or x >= z: continue
        out.append([max(x, a) - a, min(y, z) - a, latex_html(txt, here)])
    return (latex_html(pre, here) if pre else ''), out

def expl_key(nid):
    n = nodes[nid]
    nm = n.name if n.kind != 'inst' else 'HB.instance@%d' % n.line
    return '%s :: %s' % (nid[0], nm)

# ------------------------------------------------------------------ documentation tables
bp = {}
def md_plain(s):
    s = re.sub(r'\[([^\]]*)\]\([^)]*\)', r'\1', s)
    return ' '.join(s.replace('\\|', '|').replace('`', '').split())
doc_files = collections.OrderedDict()   # doc key -> (title, [module names])
def read_docs(lib, order=None):
    d = LIBDIR[lib]
    paths = [p for p in git('ls-tree', '-r', '--name-only', COMMIT, d + '/docs').split() if p.endswith('.md')]
    for p in paths:
        base = os.path.basename(p)[:-3]
        if base == 'divergences': continue
        txt = git('show', '%s:%s' % (COMMIT, p))
        title = next((l[2:].strip() for l in txt.splitlines() if l.startswith('# ')), base)
        cnt = collections.Counter()
        for line in txt.splitlines():
            w = 3 if line.startswith('|') else 1          # a file named in a table row weighs more
            for f in re.findall(r'\b([A-Z]\w*)\.v\b', line): cnt[lib + '.' + f] += w
        doc_files[(lib, base)] = (title, cnt)
        for line in txt.splitlines():
            if not line.startswith('|') or set(line) <= set('|- '): continue
            cells = [c.strip() for c in re.split(r'(?<!\\)\|', line.strip().strip('|'))]
            if len(cells) < 2: continue
            for nm in re.findall(r'`([A-Za-z_][\w.\']*)`', cells[1]):
                bp.setdefault((lib, nm), md_plain(cells[0]))
for lib in SUB: read_docs(lib)

# ------------------------------------------------------------------ Federer: book sections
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
FCH = {'1': 'Grassmann algebra', '2': 'General measure theory', '3': 'Rectifiability', '4': 'Homological integration theory',
       '5': 'Applications to the calculus of variations'}
P1 = re.compile(r'Federer(?: \(1969\))?,? (\d)\.(\d+)(?:\.(\d+))?')
P2 = re.compile(r'\b([1-5])\.(\d{1,2})\.(\d{1,2})\b')
def fed_item(nid):
    n = nodes[nid]; m = g.mod(nid[0])
    texts = [n.doc or '', m.src[n.s:n.e].decode('utf-8', 'replace')]
    for t in texts:
        for P in (P1, P2):
            mm = P.search(t)
            if mm and (mm.group(1) + '.' + mm.group(2)) in FSEC:
                return (int(mm.group(1)), int(mm.group(2)), int(mm.group(3) or 0))
    c = collections.Counter()
    for mm in P1.finditer(m.src.decode('utf-8', 'replace')):
        if (mm.group(1) + '.' + mm.group(2)) in FSEC:
            c[(int(mm.group(1)), int(mm.group(2)))] += 1
    if c:
        a = c.most_common(1)[0][0]; return (a[0], a[1], 0)
    return None

# ------------------------------------------------------------------ layout
class Box:
    def __init__(self, title, level, lib, children=None, leaves=None, sub=''):
        self.title, self.level, self.lib, self.sub = title, level, lib, sub
        self.children = children or []; self.leaves = leaves or []
        self.x = self.y = self.w = self.h = 0.0
HEAD = {0: 0.0, 1: 4.2, 2: 2.6, 3: 1.7}
PAD = {0: 0.0, 1: 1.6, 2: 1.0, 3: 0.7}
def size(b):
    hd, pd = HEAD[b.level], PAD[b.level]
    if b.leaves:
        n = len(b.leaves)
        cols = max(6 if b.level == 3 else 4, math.ceil(math.sqrt(1.9 * n)))
        rows = math.ceil(n / cols)
        b.cols = cols
        b.w, b.h = cols + 2 * pd - 0.2, rows + hd + 2 * pd - 0.2
        return
    for c in b.children:
        if hasattr(b, 'child_aspect') and not hasattr(c, 'aspect'): c.aspect = b.child_aspect
        size(c)
    gap = 1.4 if b.level <= 1 else 0.9
    area = sum((c.w + gap) * (c.h + gap) for c in b.children)
    aspect = getattr(b, 'aspect', 1.5)
    target = max(max(c.w for c in b.children), getattr(b, 'target', None) or math.sqrt(area * aspect))
    x = y = rowh = 0.0; maxw = 0.0
    for c in b.children:
        if x > 0 and x + c.w > target + 1e-9:
            x = 0.0; y += rowh + gap; rowh = 0.0
        c.rx, c.ry = x, y
        x += c.w + gap; rowh = max(rowh, c.h); maxw = max(maxw, x - gap)
    b.w = maxw + 2 * pd; b.h = y + rowh + hd + 2 * pd
def place(b, x, y, pos, rects):
    b.x, b.y = x, y
    hd, pd = HEAD[b.level], PAD[b.level]
    if b.level > 0:
        rects.append(dict(x=round(x, 2), y=round(y, 2), w=round(b.w, 2), h=round(b.h, 2), t=b.title, s=b.sub,
                          v=b.level, l=LIBS.index(b.lib)))
    if b.leaves:
        for i, nid in enumerate(b.leaves):
            pos[nid] = (x + pd + 0.4 + i % b.cols, y + hd + pd + 0.4 + i // b.cols)
        return
    for c in b.children:
        place(c, x + pd + c.rx, y + hd + pd + c.ry, pos, rects)

# file depth: longest path in the graph of files
fdeps = collections.defaultdict(set)
for nid in ids:
    for x in ES[nid] + EP[nid]:
        if x[0] != nid[0]: fdeps[nid[0]].add(x[0])
_fd = {}
def fdepth(f):
    if f not in _fd:
        _fd[f] = 0
        _fd[f] = 1 + max([fdepth(x) for x in fdeps[f]] or [0])
    return _fd[f]
sys.setrecursionlimit(100000)

byfile = collections.defaultdict(list)
for nid in ids: byfile[nid[0]].append(nid)
def file_box(mp, lib):
    return Box(mp.split('.', 1)[1] + '.v', 3, lib, leaves=sorted(byfile[mp], key=lambda n: nodes[n].s))

def docs_regions(lib, order):
    """the docs/*.md pages of the library, in the given order, with the weight of each file"""
    keys = [k for k in doc_files if k[0] == lib]
    keys.sort(key=lambda k: order.index(k[1]) if k[1] in order else 99)
    return [(k, doc_files[k][0], doc_files[k][1]) for k in keys]
def blueprint_regions(lib, spec):
    """the sections of a blueprint, in the given order, weighted by the files named in each by
    \file{...}, where * matches any part of a name; a file not named counts as the named file
    whose name is the longest prefix of its own (HsysOdeTools as HsysOde)"""
    import fnmatch
    tex = open(os.path.join(REPO, LIBDIR[lib], spec['tex']), encoding='utf-8').read()
    parts = re.split(r'^\\section\{((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}', tex, flags=re.M)
    names = [mp.split('.', 1)[1] for mp in byfile if mp.split('.')[0] == lib]
    regs = []
    for i in range(1, len(parts), 2):
        title = re.sub(r'\\texorpdfstring\{[^{}]*\}\{([^{}]*)\}', r'\1', parts[i]).replace('$', '')
        cnt = collections.Counter()
        for pat in re.findall(r'\\file\{([^}]*)\}', parts[i + 1]):
            for nm in names:
                if fnmatch.fnmatchcase(nm + '.v', pat): cnt[lib + '.' + nm] += 1
        regs.append((i // 2, title, cnt))
    named = set(k for _i, _t, c in regs for k in c)
    for nm in names:
        if lib + '.' + nm in named: continue
        pre = max((k for k in named if nm.startswith(k.split('.', 1)[1])), key=len, default=None)
        if pre:
            for _i, _t, c in regs:
                if pre in c: c[lib + '.' + nm] = c[pre]
    order = spec.get('order', list(range(len(regs))))
    return [regs[j] for j in order]
def pages_regions(lib, starts):
    """the sections of a book given by their first pages (a title None marks the end), weighted
    by the pages 'p. N' and the sections '\u00a7N.M' (the number beginning a title) cited in the
    source of each file"""
    import bisect
    firsts = [p for p, _t in starts]
    regs = [(j, t, collections.Counter()) for j, (_p, t) in enumerate(starts)]
    for mp in byfile:
        if mp.split('.')[0] != lib: continue
        for mm in re.finditer(rb'\bpp?\. (\d+)', g.mod(mp).src):
            j = bisect.bisect_right(firsts, int(mm.group(1))) - 1
            if j >= 0: regs[j][2][mp] += 1
        for mm in re.finditer(r'\u00a7 ?(\d+\.\d+)\b', g.mod(mp).src.decode('utf-8', 'replace')):
            for r in regs:
                if r[1] and r[1].split(' ')[0] == mm.group(1): r[2][mp] += 1
    return [r for r in regs if r[1] is not None]      # a title None ends the last section
def sub_band(spec):
    """a band of the library spec['lib']: its files in regions"""
    lib, title = spec['lib'], spec['title']
    if 'docs' in spec: regs = docs_regions(lib, spec['docs'])
    elif 'blueprint' in spec: regs = blueprint_regions(lib, spec['blueprint'])
    elif 'pages' in spec: regs = pages_regions(lib, spec['pages'])
    else: regs = []
    keys = [k for k, _t, _c in regs]; cnt = {k: c for k, _t, c in regs}
    assigned = {}; districts = []
    for f in byfile:
        if f.split('.')[0] != lib: continue
        best = max(keys, key=lambda k: (cnt[k].get(f, 0), -keys.index(k)), default=None)
        if best is not None and cnt[best].get(f, 0) > 0: assigned[f] = best
    for k, title_k, _c in regs:
        mine = [f for f in assigned if assigned[f] == k]
        if mine:
            mine.sort(key=lambda f: (-fdepth(f), f))
            districts.append(Box(re.sub(r'\s*\((blueprint|printed)[^)]*\)', '', title_k), 2, lib,
                                 children=[file_box(f, lib) for f in mine]))
    rest = sorted([f for f in mods.get(lib, sorted(x for x in byfile if x.split('.')[0] == lib))
                   if f in byfile and f not in assigned], key=lambda f: (-fdepth(f), f))
    if rest:
        districts.append(Box(spec.get('other', 'Other files'), 2, lib, children=[file_box(f, lib) for f in rest]))
    return Box(title, 1, lib, children=districts)
def group_band(spec):
    """a band of several libraries, one region each"""
    districts = []
    for lib in spec['group']:
        fs = sorted([f for f in byfile if f.split('.')[0] == lib], key=lambda f: (-fdepth(f), f))
        if fs: districts.append(Box(spec['names'][lib], 2, lib, children=[file_box(f, lib) for f in fs]))
    return Box(spec['title'], 1, spec['group'][0], children=districts)

fitem = {nid: fed_item(nid) for nid in ids if nid[0].startswith('Federer')}
chapters = []
for ch in '12345':
    secs = []
    for key, title in FSEC.items():
        if not key.startswith(ch + '.'): continue
        a, b_ = map(int, key.split('.'))
        ns = [nid for nid, it in fitem.items() if it and it[0] == a and it[1] == b_]
        if not ns: continue
        ns.sort(key=lambda n: (fitem[n][2], n[0], nodes[n].s))
        secs.append(Box('%s %s' % (key, title), 2, 'Federer', leaves=ns))
    if secs:
        chapters.append(Box('Federer, chapter %s \u2014 %s' % (ch, FCH[ch]), 1, 'Federer', children=secs))
other = [nid for nid, it in fitem.items() if it is None]
if other:
    other.sort(key=lambda n: (n[0], nodes[n].s))
    chapters.append(Box('Federer library \u2014 supporting declarations', 1, 'Federer',
                        children=[Box('Not attributed to a section of the book', 2, 'Federer', leaves=other)]))
WIDTH = 232.0
G1 = 1.6
def fit_row(box):
    for c in box.children: size(c)
    x = 0.0
    for c in box.children:
        c.rx, c.ry = x, 0.0; x += c.w + G1
    box.w, box.h = x - G1, max(c.h for c in box.children)
def nleaves(b): return len(b.leaves) + sum(nleaves(c) for c in b.children)
# the rows of the map: a band of given width keeps it; the others share the rest of the row in
# proportion to their declarations, with a floor
rows = []
for row in ATLAS['rows']:
    if row == 'Federer': bands, specs = chapters, [{} for _c in chapters]
    else: bands, specs = [group_band(sp) if 'group' in sp else sub_band(sp) for sp in row], row
    keep = [i for i, b in enumerate(bands) if b.children]
    bands, specs = [bands[i] for i in keep], [specs[i] for i in keep]
    if not bands: continue
    free = [i for i, sp in enumerate(specs) if not sp.get('width')]
    rem = WIDTH
    for sp in specs:
        if sp.get('width'): rem -= sp['width']
    rem -= G1 * (len(bands) - 1)
    tot = sum(nleaves(bands[i]) for i in free)
    for i, (b, sp) in enumerate(zip(bands, specs)):
        if sp.get('width'): b.target = sp['width'] - 2 * PAD[1]
        else: b.target = max(26.0, rem * (0.12 + 0.88 * (nleaves(b) / tot)) / (0.12 * len(free) + 0.88)) - 2 * PAD[1]
        if sp.get('aspect'): b.child_aspect = sp['aspect']
    rb = Box('', 0, bands[0].lib, children=bands); fit_row(rb); rows.append(rb)
pos, rects = {}, []
y = 0.0
for i, rb in enumerate(rows):
    place(rb, 0.0, y, pos, rects); y += rb.h + (2.2 if i + 1 < len(rows) else 0.0)
assert len(pos) == len(ids), (len(pos), len(ids))

# ------------------------------------------------------------------ nodes
PRINC = re.compile(ATLAS['principal'])
ctx_table = {}; ctx_html = []; nctxi = [0]
box_table = {}; box_html = []
def box_entry(key):
    """a context box of the LaTeX account: the items of its lines 'Section X.', as
    [first line, end line, HTML of the code, HTML of the text], numbered as in the box"""
    if key not in box_table:
        lines = [T.vb_plain(l) for l in T.CTX_BOXES[key].split('\n')]
        _pre, its = line_items(key, expl[key], '\n'.join(lines), key.split()[1])
        secs = []
        for x, y, h in its:
            if lines[x].startswith('Section '):
                code = '\n'.join(re.sub(r'^(\s*)(Section|End)\b', r'\1<span class="k">\2</span>', html.escape(l, quote=False))
                                 for l in lines[x:y])
                secs.append([x, y, code, h])
        box_table[key] = len(box_html); box_html.append(dict(s=secs, lines=lines))
    return box_table[key]
def ctx_entry(c):
    """a context sentence: its code and, if it lies in a context box of the LaTeX account, the
    items of the explanation of that box which explain its lines (numbered as in the box), and
    the items of the lines 'Section X.' of the box that open a section enclosing it"""
    mm = g.mod(c[0]); s, e = mm.sents[c[1]]
    code = render(c[0], s, e)
    ent = dict(c=code)
    if c in T.CTX_SENT:
        key, a, z = T.CTX_SENT[c]
        box = T.CTX_BOXES[key]
        assert html_plain(code) == [T.vb_plain(l) for l in box.split('\n')[a:z]], c
        if key in expl and by_lines(expl[key]):
            _pre, its = line_items(key, expl[key], '\n'.join(T.vb_plain(l) for l in box.split('\n')), c[0], a, z)
            ent['i'] = [[x + a, y + a, h] for x, y, h in its]; ent['a'] = a
            b = box_entry(key); lines = box_html[b]['lines']
            sx = []
            for j, (x, y, _c, _h) in enumerate(box_html[b]['s']):
                name = lines[x].split()[1]
                if x < a and not any(l.split()[:2] == ['End', name] for l in lines[y:a]):
                    sx.append(j)
            ent['b'] = b
            if sx: ent['sx'] = sx
            nctxi[0] += 1
    return ent
def ctx_ids(nid):
    n = nodes[nid]; out = []
    for c in X.ctx_of(n.stmt_refs, n.mp):
        if c not in ctx_table:
            ctx_table[c] = len(ctx_html); ctx_html.append(ctx_entry(c))
        out.append(ctx_table[c])
    return out
def doc_text(nid):
    n = nodes[nid]
    d = n.doc or ''
    if n.kind == 'sig':
        m = g.mod(nid[0]); d = '\n'.join(m.src[a + n.s:b + n.s].decode('utf-8') for a, b in comment_spans(m.src[n.s:n.e]))
    d = re.sub(r'\(\*+|\*+\)', ' ', d)
    d = ' '.join(d.split())
    d = re.sub(r'^Source for \[[^\]]*\]:\s*', '', d)
    d = re.sub(r'\s+Source for \[', ' \u2022 [', d)
    return d
# the atlas of the other account: its keys, for links to the declarations it explains or maps
# with their references
linked = {}
if ATLAS.get('linked'):
    _js = open(os.path.normpath(os.path.join(STMT, ATLAS['linked']['data'])), encoding='utf-8').read()
    for _n in json.loads(_js[_js.index('{'):_js.rindex('}') + 1])['nodes']:
        linked[_n['f'] + '/' + _n['n'] + ('@%d' % _n['ln'] if _n['k'] == 'inst' else '')] = _n
def node_key(nid):
    n = nodes[nid]
    return nid[0].split('.', 1)[1] + '/' + n.name + ('@%d' % n.line if n.kind == 'inst' else '')
out_nodes = []
nexpl = nsame = nlink = 0
def html_plain_text(code): return '\n'.join(html_plain(code))
for nid in ids:
    n = nodes[nid]; lib = nid[0].split('.')[0]
    x, y_ = pos[nid]
    code = render(nid[0], n.s, n.e, nid, layout_kind(nid, g.mod(nid[0]).src[n.s:n.e].decode('utf-8')))
    if nid in T.nodes:      # the same lines as in the LaTeX account
        tex = T.render_code(nid[0], n.s, n.e, nid)
        assert html_plain(code) == [T.vb_plain(l) for l in tex.split('\n')], nid
        nsame += 1
    o = dict(n=n.name, k=n.kind, l=LIBS.index(lib), f=nid[0].split('.', 1)[1], ln=n.line,
             x=round(x, 2), y=round(y_, 2), c=code,
             s=[num[t] for t in ES[nid]], p=[num[t] for t in EP[nid]])
    al = sorted(set(a.split('.')[-1] for a in n.names if not re.search(r'HB_unnamed|__canonical__|__to__|_rect$', a)) - {n.name})
    if al: o['a'] = al[:12]
    cx = ctx_ids(nid)
    if cx: o['cx'] = cx
    if n.proof_lines: o['pl'] = n.proof_lines
    if nid in treeset: o['t'] = 1
    if nid in BND: o['tb'] = 1
    if not n.full and nid not in treeset and node_key(nid) in linked:
        ln = linked[node_key(nid)]
        if ln.get('t') or not ln.get('bd'):
            o['lk'] = node_key(nid); nlink += 1
            if ln.get('t'): o['lt'] = 1
    if PRINC.match(n.name): o['pr'] = 1
    if not n.full and nid not in treeset: o['bd'] = 1
    if is_pinned(nid[0]): o['pin'] = 1
    k = expl_key(nid)
    if k in expl and by_lines(expl[k]):
        pre, its = line_items(k, expl[k], html_plain_text(code), nid[0])
        if pre: o['ep'] = pre
        o['ei'] = its; nexpl += 1
        if sum(1 for l in code.split('\n') if l.strip()) <= T.SHORT_DECLARATION: o['sh'] = 1
    elif k in expl:
        o['e'] = latex_html(expl[k], nid[0]); nexpl += 1
    d = doc_text(nid)
    if d: o['d'] = d
    b = bp.get((lib, n.name))
    if b: o['b'] = b
    if lib == 'Federer' and fitem.get(nid):
        it = fitem[nid]; o['it'] = '%d.%d' % it[:2] + ('.%d' % it[2] if it[2] else '')
    out_nodes.append(o)

# notes on the theorem
_nf = os.path.join(STMT, 'sec_theorem_after.tex')
notes = open(_nf, encoding='utf-8').read() if os.path.exists(_nf) else ''
blocks_ = re.findall(r'\\begin\{miniremark\}(.*?)\\end\{miniremark\}', notes, flags=re.S)
titles = ATLAS['notes']
note_html = []
for t, b in zip(titles, blocks_):
    b = b.replace('~\\ref{mr:transcription}', ' the transcription above')
    b = '\n'.join(l.strip() for l in b.strip().split('\n'))
    note_html.append(dict(t=t, h=latex_html(b, root[0])))
out_nodes[num[root]]['notes'] = note_html
# notes on the items of the manuscript (T.NOTES): their three miniremarks under the titles of
# ATLAS['item_notes'], in which '{item}' stands for the item named by the note
if T.NOTES and ATLAS.get('item_notes'):
    bykey = {expl_key(nid): nid for nid in ids}
    for _k, (_fn, _it, _t) in T.NOTES.items():
        assert _k in bykey, ('note for a declaration not in the atlas', _fn)
        _b = T.read_note(os.path.join(T.NOTES_DIR, _fn))[3]
        out_nodes[num[bykey[_k]]]['notes'] = [
            dict(t=t.replace('{item}', _it), h=latex_html('\n'.join(l.strip() for l in b.strip().split('\n')), bykey[_k][0]))
            for t, b in zip(ATLAS['item_notes'], _b)]

# the proofs (ATLAS['proof_view'] = dict(libs, dir, out)): the proof scripts of the declarations of the atlas
# in these libraries, and the statements and proofs of the declarations of these libraries outside the
# atlas which those proofs reach (the steps), with links; and the explanations of the proofs of the
# manuscript, PV['dir']/<proof>.tex, whose line '%% decls:' names the declarations whose proofs they explain
# (keys as in the notes, 'Module :: name'). Written to PV['out'] beside data.js, loaded on demand.
PV = ATLAS.get('proof_view')
if PV:
    _libs = tuple(l + '.' for l in PV['libs'])
    _made = {}
    def _node(x):
        if x not in _made:
            try: _made[x] = X.make_node(x, True)
            except Exception: _made[x] = None
        return _made[x]
    def _reach(x):
        nx = _node(x)
        if nx is None: return []
        return [y for y in X.expand(nx.stmt_refs + nx.proof_refs, x[0], follow_vars=False)
                if y != x and y[0].startswith(_libs) and y[1] != 'SIG']
    starts = [nid for nid in ids if nid[0].startswith(_libs) and nid[1] != 'SIG']
    steps, todo = set(), [y for x in starts for y in _reach(x) if y not in num]
    while todo:
        x = todo.pop()
        if x in steps or x in num: continue
        steps.add(x); todo.extend(y for y in _reach(x) if y not in num and y not in steps)
    steps = sorted(steps, key=lambda x: (x[0], x[1]))
    skey = {x: 's%d' % i for i, x in enumerate(steps)}
    P_ent = {}
    for nid in starts:
        nx = _node(nid)
        if nx is None or nx.ps is None: continue
        P_ent['n%d' % num[nid]] = dict(p=render(nid[0], nx.ps, nx.pe, selfid=nid, extra=skey),
                                       ln=g.mod(nid[0]).src[:nx.ps].count(b'\n') + 1)
    for x in steps:
        nx = _node(x)
        if nx is None: continue
        m = g.mod(x[0])
        P_ent[skey[x]] = dict(n=nx.name, f=x[0].split('.', 1)[1], l=LIBS.index(x[0].split('.')[0]) if x[0].split('.')[0] in LIBS else -1,
                              ln=m.src[:nx.s].count(b'\n') + 1, k=nx.kind,
                              c=render(x[0], nx.s, nx.e, selfid=x, extra=skey),
                              p=render(x[0], nx.ps, nx.pe, selfid=x, extra=skey) if nx.ps is not None else '')
    bykey = {expl_key(nid): nid for nid in ids}
    _cnt = collections.Counter(_node(x).name for x in steps if _node(x) is not None)
    _sname = {_node(x).name: skey[x] for x in steps if _node(x) is not None and _cnt[_node(x).name] == 1}
    P_expl = {}
    _dir = os.path.join(STMT, PV.get('dir', 'proofs'))
    for _fn in sorted(globmod.glob(os.path.join(_dir, '*.tex'))):
        _t = open(_fn, encoding='utf-8').read()
        _id = re.search(r'^%% proof: *(\S+)', _t, re.M).group(1)
        assert os.path.basename(_fn) == _id + '.tex', _fn
        _ds = re.search(r'^%% decls: *(.*)$', _t, re.M).group(1)
        _keys = [k.strip() for k in _ds.split(',') if k.strip()]
        for k in _keys: assert k in bykey, ('proof explanation: declaration not in the atlas', _fn, k)
        _body = re.sub(r'^%%.*\n', '', _t, flags=re.M)
        _h = latex_html('\n'.join(l.strip() for l in _body.strip().split('\n')), bykey[_keys[0]][0] if _keys else '')
        # the names of steps written as code link to their entries
        _h = re.sub(r'<code( class="nw")?>([\w\']+)</code>',
                    lambda m: '<a data-p="%s">%s</a>' % (_sname[m.group(2)], m.group(0)) if m.group(2) in _sname else m.group(0), _h)
        P_expl[_id] = dict(nodes=[num[bykey[k]] for k in _keys], h=_h)
    _pj = 'window.ATLAS_PROOFS = ' + json.dumps(dict(e=P_ent, x=P_expl), ensure_ascii=False, separators=(',', ':')) + ';\n'
    open(os.path.join(OUT, PV.get('out', 'proofs.js')), 'w', encoding='utf-8').write(_pj)
    print('proofs: declarations of the atlas with a proof', sum(1 for k in P_ent if k[0] == 'n'), '; steps', len(steps),
          '; explanations', len(P_expl), '; %s %.1f MB' % (PV.get('out', 'proofs.js'), len(_pj.encode()) / 1e6))

meta = dict(root=num[root], libs=LIBS, nsub=len(SUB), rootLabel=ATLAS['root_label'],
            quick=[q for q in ATLAS['quick'] if q[0] in byname], regions=ATLAS['regions'],
            linked=dict(url=ATLAS['linked']['url'], name=ATLAS['linked']['name']) if ATLAS.get('linked') else None,
            repo='https://github.com/sk197876/math/blob/main/',
            dirs=[LIBDIR[l] for l in LIBS], w=round(max(rb.w for rb in rows), 2), h=round(y, 2),
            counts=dict(nodes=len(ids), stmt=sum(len(ES[n]) for n in ids), proof=sum(len(EP[n]) for n in ids),
                        tree=len(treeset), expl=nexpl))
data = dict(meta=meta, nodes=out_nodes, ctx=ctx_html, boxes=[b['s'] for b in box_html], rects=rects)
os.makedirs(OUT, exist_ok=True)
js = 'window.ATLAS = ' + json.dumps(data, ensure_ascii=False, separators=(',', ':')) + ';\n'
open(os.path.join(OUT, 'data.js'), 'w', encoding='utf-8').write(js)
SNIP = os.path.normpath(os.path.join(STMT, ATLAS.get('snippets', 'tex-snippets.json')))
json.dump(sorted(set(texlist)), open(SNIP, 'w'), ensure_ascii=False)
print('nodes', len(ids), 'explanations', nexpl, 'of', len(expl), '; code as in the LaTeX account', nsame,
      '; context sentences', len(ctx_html), 'with explanations', nctxi[0], '; data.js %.1f MB' % (len(js.encode()) / 1e6),
      '; map %.0f x %.0f' % (meta['w'], meta['h']), '; unpinned files', sorted(m for m, v in pinned.items() if not v)[:8],
      '; math snippets', len(set(texlist)))
print('districts', [(r['t'][:28], r['w'], r['h']) for r in rects if r['v'] == 1])
print('federer unattributed', len(other), '; links into the other atlas', nlink, '; boundary declarations', len(BNUM))
print('wrote', os.path.join(OUT, 'data.js'), 'and', SNIP)
