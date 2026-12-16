#!/usr/bin/env python3
"""Generate the LaTeX account of the statement of dgpr_theorem_1_6 and of its dependency tree."""
import sys, os, re, pickle, collections, bisect, glob as globmod
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import globdeps as g
import closure_lib as cl

HERE = os.path.dirname(os.path.abspath(__file__))
PROJ = g.PROJ           # the folder of the account: project.py, closure.pkl, texts and explanations
d = pickle.load(open(os.path.join(PROJ, 'closure.pkl'), 'rb'))
nodes, root = d['nodes'], d['root']
CTX = ('Variable', 'Variables', 'Hypothesis', 'Hypotheses', 'Notation', 'Context', 'Let')
def is_ctx(v): return v['kind'] in CTX

# ---------------------------------------------------------------- structure
def ctx_closure(nid):
    """context nodes used by nid, transitively through context nodes"""
    out, st = [], list(nodes[nid]['deps'])
    seen = set()
    while st:
        x = st.pop()
        if x in seen or not is_ctx(nodes[x]): continue
        seen.add(x); out.append(x); st.extend(nodes[x]['deps'])
    return out

def item_deps(nid):
    """item (non-context) nodes referred to by nid, directly or through its context"""
    out = []
    for x in nodes[nid]['deps']:
        if not is_ctx(nodes[x]) and x not in out and x != nid: out.append(x)
    for c in ctx_closure(nid):
        for x in nodes[c]['deps']:
            if not is_ctx(nodes[x]) and x not in out and x != nid: out.append(x)
    return out

def node_start(nid):
    return nodes[nid]['start']
def primary_name(nid):
    v = nodes[nid]
    if nid[1] == 'SIG': return nid[2]
    if v['kind'] == 'HB.instance':
        return 'HB.instance'
    return v['names'][0] if v['names'] else '?'
def line_of(nid):
    m = g.mod(nid[0])
    return m.src[:node_start(nid)].count(b'\n') + 1

def untt(s):
    """the text of which tt_escape(text) is s"""
    for a, b in ((r'\textbackslash{}', '\\'), (r'\textquotesingle{}', "'"), (r'\`{}', '`'), (r'\^{}', '^'),
                 (r'\~{}', '~'), ('-{}', '-'), ('<{}', '<'), ('>{}', '>'), (r'\_', '_'), (r'\{', '{'),
                 (r'\}', '}'), (r'\#', '#'), (r'\%', '%'), (r'\&', '&'), (r'\$', '$')):
        s = s.replace(a, b)
    return s

# ---------------------------------------------------------------- boundary
# BOUNDARY of project.py names another account (its LaTeX file 'tex', relative to the folder of
# the account, and the prefix 'prefix' of its labels here). A declaration of that account is not
# repeated: a reference to it shows its number there, linked to it, and the declarations which
# the tree reaches only through such declarations are left out.
BOUNDARY = g.PROJECT.get('BOUNDARY')
blabel = {}         # declaration of the other account -> its label there, with the prefix
if BOUNDARY:
    _other = {}; _path = None
    _arg = r'\{((?:[^{}]|\{\})*)\}'
    for _l in open(os.path.join(PROJ, BOUNDARY['tex']), encoding='utf-8'):
        _m = re.match(r'\\rocqfile' + _arg + _arg + r'\s*$', _l)
        if _m: _path = untt(_m.group(2)); continue
        _m = re.match(r'\\rocqitem\{(d\d+)\}' + _arg + _arg + _arg + r'\{(\d+)\}\s*$', _l)
        if _m: _other[(_path, int(_m.group(5)))] = (_m.group(1), untt(_m.group(2)))
    for _n, _v in nodes.items():
        if is_ctx(_v): continue
        _lib, _name = _n[0].split('.', 1)
        _k = ('%s/theories/%s.v' % (g.LIBDIR[_lib], _name.replace('.', '/')), line_of(_n))
        if _k in _other:
            assert _other[_k][1] == primary_name(_n), (_n, _other[_k])
            blabel[_n] = BOUNDARY['prefix'] + _other[_k][0]

# the declarations of this account: those the root reaches without passing through the boundary
allitems = [n for n, v in nodes.items() if not is_ctx(v)]
alldeps = {n: item_deps(n) for n in allitems}
depth = {root: 0}; parent = {}
q = collections.deque([root])
while q:
    x = q.popleft()
    for y in alldeps[x]:
        if y not in depth and y not in blabel:
            depth[y] = depth[x] + 1; parent[y] = x; q.append(y)
items = [n for n in allitems if n in depth and n != cl.VROOT]
bitems = sorted(set(y for n in items for y in alldeps[n] if y in blabel), key=lambda n: blabel[n])
ideps = {n: alldeps[n] for n in items}
rdeps = collections.defaultdict(list)
for n in items:
    for x in ideps[n]: rdeps[x].append(n)

files = collections.defaultdict(list)
for n in items: files[n[0]].append(n)

LIBDIR = g.LIBDIR
exec(open(os.path.join(PROJ, 'sections.py')).read())   # SECTIONS, section_of

# order of files inside a section, and global numbering
sec_files = collections.defaultdict(list)
for f in files:
    sec_files[section_of(f)].append(f)
for s in sec_files:
    sec_files[s].sort(key=lambda f: (min(depth[n] for n in files[f]), f))
label = {}
cnt = 0
for sid, _title in SECTIONS:
    for f in sec_files.get(sid, []):
        for n in sorted(files[f], key=node_start):
            cnt += 1; label[n] = 'd%d' % cnt
unassigned = [f for f in files if section_of(f) not in dict(SECTIONS)]
assert not unassigned, unassigned

# names -> item, for links in explanations
byname = collections.defaultdict(list)
for n in items:
    for nm in nodes[n]['names']:
        byname[nm.split('.')[-1]].append(n)
    if n[1] == 'SIG': byname[n[2]].append(n)
bbyname = collections.defaultdict(list)     # the same for the declarations of the other account
for n in bitems:
    for nm in nodes[n]['names']:
        bbyname[nm.split('.')[-1]].append(n)
    if n[1] == 'SIG': bbyname[n[2]].append(n)

# ---------------------------------------------------------------- escaping
def tt_escape(s):
    rep = {'\\': r'\textbackslash{}', '{': r'\{', '}': r'\}', '_': r'\_', '^': r'\^{}', '~': r'\~{}',
           '#': r'\#', '%': r'\%', '&': r'\&', '$': r'\$', '`': r'\`{}', "'": r"\textquotesingle{}",
           '-': r'-{}', '<': r'<{}', '>': r'>{}', '|': r'|'}
    return ''.join(rep.get(c, c) for c in s)
def vb_escape(s):
    rep = {'\\': r'\RBS{}', '{': r'\RLB{}', '}': r'\RRB{}'}
    return ''.join(rep.get(c, c) for c in s)

VERN = (r'(?:Local\s+|Global\s+|#\[[a-z]+\]\s+)?(?:HB\.instance\s+Definition|Definition|Lemma|Theorem|Record|'
        r'Structure|Inductive|Fixpoint|Variables?|Hypothes[ie]s|Notation|Section|End|Module\s+Type|Module|'
        r'Parameter|Axiom|Proof|Defined|Coercion|Canonical|Context)\b')
GALL = r'\b(?:forall|exists2|exists|fun|match|with|end|let|in|if|then|else|fix|return|as|is|of|Type|Prop|Set)\b'

def comment_spans(b):
    out = []; i = 0; n = len(b); depth_ = 0; st = None; instr = False
    while i < n:
        if depth_ == 0 and b[i:i+1] == b'"':
            j = b.find(b'"', i + 1); i = n if j < 0 else j + 1; continue
        if b[i:i+2] == b'(*':
            if depth_ == 0: st = i
            depth_ += 1; i += 2; continue
        if b[i:i+2] == b'*)' and depth_ > 0:
            depth_ -= 1; i += 2
            if depth_ == 0: out.append((st, i))
            continue
        i += 1
    return out

def resolve_ref(m, ref):
    """-> ('item', nid) | ('abbrev', None) | ('var', None) | ('ext', None) | None"""
    s, e, mp, sp, nm, kd = ref
    if kd in ('lib', 'sec', 'mod', 'modtype', 'not'): return None
    if kd == 'var':
        return None if ':' in nm else ('var', None)
    if not g.internal(mp): return ('ext', None)
    if kd in ('defax', 'prfax') or sp != '<>':
        red = cl.sealed_redirect(mp, sp.split('.')[0])
        if red and red in blabel: return ('bnd', red)
        if red and red in nodes: return ('item', red)
    try:
        t = cl.resolve(m, ref, s)
    except Exception:
        t = []
    for x in t:
        if x in blabel: return ('bnd', x)
        if x in nodes:
            return ('abbrev', None) if is_ctx(nodes[x]) else ('item', x)
    return ('abbrev', None) if kd == 'abbrev' else None

# ---------------------------------------------------------------- layout
# A declaration is shown with a layout that differs from the source only in whitespace: each
# bracketed binder of its header stands on a line of its own, and in a lemma or theorem a line
# ends after each hypothesis, that is, after each '->' outside brackets in the statement.
DECL_HEAD = re.compile(r"\s*(?:#\[[^\]]*\]\s*)*(?:(?:Local|Global|Program)\s+)*(?:HB\.instance\s+)?"
                       r"(?:Definition|Lemma|Theorem|Record|Structure|Inductive|Fixpoint|Corollary|Fact|"
                       r"Remark|Example|Variant)\s+[\w.']+")

def header_span(txt):
    """(a, h): the header of the declaration txt runs from the end a of its keyword and name to the
    position h of the ':' or ':=' ending it, the first outside brackets; None for other text"""
    m = DECL_HEAD.match(txt)
    if not m: return None
    dp = 0
    for i in range(m.end(), len(txt)):
        c = txt[i]
        if dp == 0 and c == ':' and txt[i+1:i+2] != ':' and txt[i-1] != ':': return m.end(), i
        if c in '({[': dp += 1
        elif c in ')}]': dp -= 1
    return None

def binder_per_line(txt, hs, indent='    '):
    """whitespace edits (a, z, new) of txt putting each bracketed binder of the header on a line"""
    edits = []; dp = 0
    for i in range(hs[0], hs[1]):
        c = txt[i]
        if c in '({[':
            if dp == 0:
                a = i
                while txt[a-1].isspace(): a -= 1
                edits.append((a, i, '\n' + indent))
            dp += 1
        elif c in ')}]':
            dp -= 1
    return edits

def hypothesis_per_line(txt, hs, split_header):
    """whitespace edits of txt ending a line after each '->' outside brackets in the statement; if
    there is such an arrow or split_header holds, the statement starts on a line of its own"""
    h = hs[1] + 1
    z = h
    while z < len(txt) and txt[z].isspace(): z += 1
    indent = txt[h:z].rsplit('\n', 1)[1] if '\n' in txt[h:z] else '  '
    edits = []; dp = 0
    for i in range(h, len(txt) - 2):
        c = txt[i]
        if c in '({[': dp += 1
        elif c in ')}]': dp -= 1
        elif (dp == 0 and txt.startswith('->', i) and (txt[i-1].isspace() or txt[i-1] in ')]}')
              and txt[i+2].isspace()):
            y = i + 2
            while y < len(txt) and txt[y].isspace(): y += 1
            edits.append((i + 2, y, '\n' + indent))
    if edits or split_header:
        edits.insert(0, (h, z, '\n' + indent))
    return edits

def layout_edits(txt, kind):
    if kind == 'sig': return []
    hs = header_span(txt)
    if hs is None: return []
    edits = binder_per_line(txt, hs)
    if kind in ('Lemma', 'Theorem') and txt[hs[1]+1:hs[1]+2] != '=':
        edits += hypothesis_per_line(txt, hs, bool(edits))
    return edits

def render_code(mp, s, e, selfid=None, starts=None):
    """LaTeX (for a Verbatim with commandchars) of the bytes [s,e) of module mp. If starts is
    a set, the numbers of the lines that the layout begins are added to it."""
    m = g.mod(mp)
    b = bytearray(m.src[s:e])
    spans = []   # (a, b, cls, target) relative to s
    for cs, ce in comment_spans(bytes(b)):
        for i in range(cs, ce):
            if b[i] != 10: b[i] = 32
    b = bytes(b)
    used = [(a, z) for a, z, _, _ in spans]
    def free(a, z):
        return all(z <= x or a >= y for x, y in used)
    for dd in m.defs:
        if s <= dd[1] < e and dd[0] not in ('sec', 'mod', 'modtype', 'binder'):
            a, z = dd[1] - s, dd[2] + 1 - s
            if free(a, z) and re.fullmatch(rb"[\w.']+", b[a:z]):
                spans.append((a, z, 'def', None)); used.append((a, z))
    for ref in m.refs_in(s, e):
        a, z = ref[0] - s, ref[1] + 1 - s
        if not free(a, z) or not re.fullmatch(rb"@?[\w.']+", b[a:z]): continue
        r = resolve_ref(m, ref)
        if r is None: continue
        if r[0] == 'item' and r[1] == selfid:
            r = ('def2', None)
        spans.append((a, z, r[0], r[1])); used.append((a, z))
    txt = b.decode('utf-8')
    assert len(txt) == len(b)
    for mm in re.finditer(VERN, txt, flags=re.M):
        a, z = mm.span()
        ls = txt.rfind('\n', 0, a) + 1
        if txt[ls:a].strip() == '' and free(a, z):
            spans.append((a, z, 'vern', None)); used.append((a, z))
    for mm in re.finditer(GALL, txt):
        a, z = mm.span()
        if free(a, z) and (a == 0 or txt[a-1] not in "._'"):
            spans.append((a, z, 'gall', None)); used.append((a, z))
    spans.sort()
    edits = layout_edits(txt, nodes[selfid]['kind']) if selfid in nodes else []
    for a, z, new in edits:
        assert (txt[a:z] == '' or txt[a:z].isspace()) and new.isspace() and free(a, z)
    done = []
    def plain(i, j):
        r = []; p = i
        for a, z, new in edits:
            if i <= a and z <= j:
                r.append(vb_escape(txt[p:a])); r.append(new.replace('\n', '\n\x03', 1)); p = z; done.append(a)
        r.append(vb_escape(txt[p:j]))
        return ''.join(r)
    out = []; pos = 0
    for a, z, cls, tgt in spans:
        out.append(plain(pos, a))
        tok = vb_escape(txt[a:z])
        if cls == 'comment': pass
        elif cls == 'item': out.append(r'\RL{%s}{%s}' % (label[tgt], tok))
        elif cls == 'bnd': out.append(r'\RLO{%s}{%s}' % (blabel[tgt], tok))
        elif cls == 'def': out.append(r'\RD{%s}' % tok)
        elif cls == 'def2': out.append(r'\RD{%s}' % tok)
        elif cls == 'vern': out.append(r'\RV{%s}' % tok)
        elif cls == 'gall': out.append(r'\RG{%s}' % tok)
        elif cls == 'ext': out.append(r'\RX{%s}' % tok)
        elif cls == 'abbrev': out.append(r'\RA{%s}' % tok)
        elif cls == 'var': out.append(r'\RS{%s}' % tok)
        pos = z
    out.append(plain(pos, len(txt)))
    assert len(done) == len(edits)
    res = ''.join(out)
    # drop lines that became empty after removing comments
    lines = [l.rstrip() for l in res.split('\n')]
    lines = [l for i, l in enumerate(lines) if l.strip() or (i > 0 and lines[i-1].strip() and i + 1 < len(lines))]
    if starts is not None:
        starts.update(i for i, l in enumerate(lines) if l.startswith('\x03'))
    return '\n'.join(lines).replace('\x03', '')

def codebox(body, style='code'):
    return ('\\begin{rocq%s}\n\\begin{Verbatim}[commandchars=\\\\\\{\\}]\n%s\n\\end{Verbatim}\n\\end{rocq%s}\n'
            % (style, body, style))

# ---------------------------------------------------------------- explanations
expl = {}
for fn in sorted(globmod.glob(os.path.join(PROJ, 'expl', '*.txt'))):
    key = None; buf = []
    for line in open(fn, encoding='utf-8'):
        if line.startswith('@@'):
            if key: expl[key] = ''.join(buf).strip()
            key = ' '.join(line[2:].split()); buf = []
        else:
            buf.append(line)
    if key: expl[key] = ''.join(buf).strip()
used_keys = set()

def link_target(name, here=None):
    """the label of the item a name in an explanation denotes, or None: the name must have at
    least two characters and denote a unique item other than a structure instance, items of
    the file `here` taking precedence"""
    if len(name) < 2: return None
    cands = [c for c in byname.get(name, []) if nodes[c]['kind'] != 'HB.instance']
    if here is not None:
        same = [c for c in cands if c[0] == here]
        if same: cands = same
    cands = list(dict.fromkeys(cands))
    if not cands:
        cands = list(dict.fromkeys(c for c in bbyname.get(name, []) if nodes[c]['kind'] != 'HB.instance'))
        return blabel[cands[0]] if len(cands) == 1 else None
    return label[cands[0]] if len(cands) == 1 and cands[0] in label else None

def inline(text, here=None):
    """`code` -> typewriter, in which every identifier naming a unique item is linked to it."""
    def rep(mm):
        code = ' '.join(mm.group(1).split())
        t = link_target(code, here)
        if t: return r'\hyperref[%s]{\rc{%s}}' % (t, tt_escape(code))
        out = []; pos = 0
        for tok in re.finditer(r"[A-Za-z_][\w']*", code):
            t = link_target(tok.group(), here)
            if t is None: continue
            out.append(tt_escape(code[pos:tok.start()]))
            out.append(r'\hyperref[%s]{%s}' % (t, tt_escape(tok.group())))
            pos = tok.end()
        out.append(tt_escape(code[pos:]))
        return r'\rc{%s}' % ''.join(out)
    def refrep(mm):
        code = mm.group(1)
        cands = list(dict.fromkeys(byname.get(code, []))) or list(dict.fromkeys(bbyname.get(code, [])))
        if len(cands) != 1: raise Exception('ambiguous or unknown reference @%s@' % code)
        return label[cands[0]] if cands[0] in label else blabel[cands[0]]
    text = text.replace('@NITEMS@', str(len(items))).replace('@NFILES@', str(len(files))).replace('@NBOUNDARY@', str(len(bitems)))
    text = re.sub(r'@([\w.]+)@', refrep, text)
    text = text.replace('\\`{}', '\x01').replace('``', '\x02')
    text = re.sub(r'`([^`]+)`', rep, text)
    assert '`' not in text, text[:200]
    return text.replace('\x01', '\\`{}').replace('\x02', '``')

def vb_plain(s):
    """the source text of a line rendered by render_code"""
    s = re.sub(r'\\RLO?\{[^{}]*\}\{([^{}]*)\}', r'\1', s)
    s = re.sub(r'\\R[VGXASD]\{([^{}]*)\}', r'\1', s)
    return s.replace(r'\RBS{}', '\\').replace(r'\RLB{}', '{').replace(r'\RRB{}', '}')

CLOSING = re.compile(r"(?:[)\]}|]+\.?|End\s+[\w']+\.|Defined\.|Qed\.|end[).]*)$")

def code_units(code, starts):
    """The units of a displayed declaration, as ranges (a, z) of line numbers: a unit begins at
    the first line, at a line that the layout begins (a binder, the statement, a hypothesis), and
    at a line indented no more than the first line of the current unit, unless it only closes
    (a bracket, 'End X.', 'Defined.', 'end'); blank lines belong to no unit."""
    lines = code.split('\n'); plain = [vb_plain(l) for l in lines]
    units = []
    for i, l in enumerate(plain):
        if not l.strip(): continue
        ind = len(l) - len(l.lstrip())
        if units:
            a = units[-1][0]; inda = len(plain[a]) - len(plain[a].lstrip())
            if CLOSING.match(l.strip()) or (i not in starts and ind > inda):
                units[-1][1] = i + 1; continue
        units.append([i, i + 1])
    return [tuple(u) for u in units]

def parse_items(raw):
    """(preamble, items) of an explanation by lines: a line '> text' quotes a line of the
    declaration; consecutive quoted lines form one item, and the text up to the next quoted line
    explains them. Each item is (quoted lines, text)."""
    pre, its = [], []
    for line in raw.split('\n'):
        mm = re.match(r'> (.*)$', line)
        if mm:
            if not its or any(t.strip() for t in its[-1][1]): its.append([[], []])
            its[-1][0].append(' '.join(mm.group(1).split()))
        elif its: its[-1][1].append(line)
        else: pre.append(line)
    return '\n'.join(pre).strip(), [(q, '\n'.join(t).strip()) for q, t in its]

def match_items(key, its, code):
    """the ranges of lines of code quoted by the items; the items must quote every line of the
    declaration, up to whitespace and blank lines, in order, and every item needs a text"""
    disp = code.split('\n')
    plain = [' '.join(vb_plain(l).split()) for l in disp]
    k = 0; out = []
    for src, txt in its:
        a = None
        for q in src:
            while k < len(disp) and not plain[k]: k += 1
            if a is None: a = k
            if k >= len(disp) or q != plain[k]:
                raise Exception('%s: quoted line %r is not line %d of the declaration, %r'
                                % (key, q, k + 1, plain[k] if k < len(disp) else None))
            k += 1
        if not txt or re.search(r'\bTODO\b', txt):
            raise Exception('%s: lines %d-%d have no explanation' % (key, a + 1, k))
        out.append((a, k))
    while k < len(disp) and not plain[k]: k += 1
    if k < len(disp):
        raise Exception('%s: lines %d-%d of the declaration are not quoted' % (key, k + 1, len(disp)))
    return out

def line_items(key, raw, code, here, style='line'):
    """the LaTeX of an explanation by lines (see parse_items) of the displayed declaration code;
    style 'ctxline' for a context box"""
    pre, its = parse_items(raw)
    disp = code.split('\n')
    out = []
    if pre: out.append(inline(pre, here))
    out.append('\\begin{rocqlines}')
    for (src, txt), (a, k) in zip(its, match_items(key, its, code)):
        lines = disp[a:k]
        ind = min(len(l) - len(l.lstrip()) for l in lines if l.strip())
        no = str(a + 1) if k == a + 1 else '%d--%d' % (a + 1, k)
        out.append('\\item[\\rocqlineno{%s}]\n\\begin{rocq%s}\n\\begin{Verbatim}[commandchars=\\\\\\{\\}]\n%s\n'
                   '\\end{Verbatim}\n\\end{rocq%s}\n\\noindent %s' % (no, style, '\n'.join(l[ind:] for l in lines),
                                                                 style, inline(txt, here)))
    out.append('\\end{rocqlines}')
    return '\n'.join(out)

missing = []
def get_expl(key, here=None, required=True, code=None):
    if key in expl:
        used_keys.add(key)
        if code is not None and re.search(r'^> ', expl[key], flags=re.M):
            return line_items(key, expl[key], code, here, 'ctxline' if key.startswith('ctx ') else 'line')
        return inline(expl[key], here)
    if required:
        missing.append(key)
        return r'\textcolor{red}{[explanation missing]}'
    return ''

CTX_BOXES = {}          # key of a context box -> its code, filled by emit_file
CTX_SENT = {}           # context node -> (key of its box, first line, end line), filled by emit_file
SHORT_DECLARATION = 3   # a declaration of at most so many lines, explained by lines, has no code box

KINDNAME = {'Definition': 'definition', 'Lemma': 'lemma', 'Theorem': 'theorem', 'Record': 'record',
            'Fixpoint': 'recursive definition', 'Inductive': 'inductive type', 'sig': 'signature of a sealed module',
            'HB.instance': 'structure instance'}

def reflist(lst, cap=None):
    own = sorted(set(n for n in lst if n in label), key=lambda n: int(label[n][1:]))
    other = sorted(set(n for n in lst if n in blabel), key=lambda n: int(re.sub(r'\D', '', blabel[n])))
    lst = own + other
    more = 0
    if cap and len(lst) > cap:
        more = len(lst) - cap; lst = lst[:cap]
    s = ', '.join((r'\ref{%s}~\rc{%s}' % (label[n], tt_escape(primary_name(n))) if n in label else
                   r'\rocqbref{%s}{%s}' % (blabel[n], tt_escape(primary_name(n)))) for n in lst)
    if more: s += r', and %d more' % more
    return s

# notes on the items of the manuscript: notes/*.tex of the account, each with the lines
# '%% key: Module :: name' (the declaration after whose explanation it is printed) and
# '%% item: Lemma 3.2' (the item, for the titles of the atlas), and three miniremarks
NOTES_DIR = os.path.join(PROJ, 'notes')
def read_note(path):
    """(key, item, the text of the file, the bodies of its miniremarks)"""
    t = open(path, encoding='utf-8').read()
    key = re.search(r'^%% key: (.*)$', t, flags=re.M).group(1).strip()
    item = re.search(r'^%% item: (.*)$', t, flags=re.M).group(1).strip()
    return key, item, t, re.findall(r'\\begin\{miniremark\}(.*?)\\end\{miniremark\}', t, flags=re.S)
NOTES = {}
if os.path.isdir(NOTES_DIR):
    for _fn in sorted(os.listdir(NOTES_DIR)):
        if _fn.endswith('.tex'):
            _k, _it, _t, _b = read_note(os.path.join(NOTES_DIR, _fn))
            assert _k not in NOTES, ('two notes for', _k)
            assert len(_b) == 3, (_fn, 'needs three miniremarks')
            NOTES[_k] = (_fn, _it, _t)
used_notes = set()

def emit_file(f, out, skip_items=()):
    m = g.mod(f)
    its = sorted(files[f], key=node_start)
    ctxs = set()
    for n in its:
        ctxs.update(ctx_closure(n))
    seq = sorted([(node_start(n), 'item', n) for n in its] + [(node_start(c), 'ctx', c) for c in ctxs])
    # section stack of every sentence
    stack = []; secat = {}
    for k in range(len(m.sents)):
        t = m.text(k); w = t.split()
        if w[0] == 'Section': stack = stack + [w[1].rstrip('.')]
        elif w[0] == 'End' and stack and stack[-1] == w[1].rstrip('.'): stack = stack[:-1]
        secat[m.sents[k][0]] = tuple(stack)
    def stack_at(off):
        ks = bisect.bisect_right(m.sentstarts, off) - 1
        return secat[m.sentstarts[ks]]
    lib, name = f.split('.', 1)
    path = '%s/theories/%s.v' % (LIBDIR[lib], name)
    out.append('\n\\rocqfile{%s}{%s}\n' % (tt_escape(name + '.v'), tt_escape(path)))
    fe = get_expl('file %s' % f, f, required=False)
    if fe: out.append(fe + '\n')
    cur = (); buf = []; nctx = 0; seen = False; pending = []
    def flush():
        nonlocal buf, nctx, pending
        if buf:
            nctx += 1
            if seen: out.append('\\rocqctxhead\n')   # a context box inside the file
            box = '\n'.join(buf); key = 'ctx %s :: %d' % (f, nctx)
            CTX_BOXES[key] = box
            for c, a, z in pending: CTX_SENT[c] = (key, a, z)
            pending = []
            by_lines = re.search(r'^> ', expl.get(key, ''), flags=re.M) is not None
            if not by_lines or sum(1 for l in box.split('\n') if l.strip()) > SHORT_DECLARATION:
                out.append(codebox(box, 'ctx'))
            ce = get_expl(key, f, required=False, code=box)
            if ce: out.append(ce + '\n')
            buf = []
    def sync(new):
        nonlocal cur
        i = 0
        while i < len(cur) and i < len(new) and cur[i] == new[i]: i += 1
        for x in reversed(cur[i:]): buf.append(r'\RV{End} %s.' % vb_escape(x))
        for x in new[i:]: buf.append(r'\RV{Section} %s.' % vb_escape(x))
        cur = new
    for off, kind, n in seq:
        sync(stack_at(off))
        v = nodes[n]
        if kind == 'ctx':
            s0, e0 = off, off + len(v['text'].encode())
            a = sum(x.count('\n') + 1 for x in buf)
            buf.append(render_code(f, s0, e0))
            pending.append((n, a, a + buf[-1].count('\n') + 1))
            continue
        flush()
        seen = True
        s0, e0 = off, off + len(v['text'].encode())
        nm = primary_name(n)
        out.append('\\rocqitem{%s}{%s}{%s}{%s}{%d}\n' % (label[n], tt_escape(nm), KINDNAME.get(v['kind'], v['kind']),
                                                    tt_escape(name + '.v'), line_of(n)))
        code = render_code(f, s0, e0, n)
        key = '%s :: %s' % (f, nm if nm != 'HB.instance' else 'HB.instance@%d' % line_of(n))
        by_lines = re.search(r'^> ', expl.get(key, ''), flags=re.M) is not None
        if not by_lines or sum(1 for l in code.split('\n') if l.strip()) > SHORT_DECLARATION:
            out.append(codebox(code, 'code'))
        out.append(get_expl(key, f, code=code) + '\n')
        dl = ideps[n]
        if dl: out.append('\\rocqrefs{Refers to}{%s}\n' % reflist(dl))
        rl = rdeps.get(n, [])
        if rl: out.append('\\rocqrefs{Referred to by}{%s}\n' % reflist(rl, cap=12))
        if key in NOTES:
            used_notes.add(key)
            out.append(inline(re.sub(r'^%%.*\n', '', NOTES[key][2], flags=re.M), f) + '\n')
    flush()

def tree(out):
    children = collections.defaultdict(list)
    for n, p in parent.items(): children[p].append(n)
    def rec(n, dp):
        out.append(r'\rocqtree{%d}{%s}{%s}' % (dp, label[n], tt_escape(primary_name(n))))
        for c in sorted(children[n], key=lambda x: int(label[x][1:])):
            rec(c, dp + 1)
        # declarations of the other account to which n refers and which no item above refers to
        for b in sorted(set(x for x in ideps[n] if x in blabel and bfirst[x] == n), key=lambda x: blabel[x]):
            out.append(r'\rocqbtree{%d}{%s}{%s}' % (dp + 1, blabel[b], tt_escape(primary_name(b))))
    bfirst = {}
    for n in sorted(items, key=lambda x: (depth[x], int(label[x][1:]))):
        for x in ideps[n]:
            if x in blabel: bfirst.setdefault(x, n)
    sys.setrecursionlimit(10000)
    if root == cl.VROOT:
        # several roots: each starts a tree of its own, in the order of the account
        for c in sorted(children[root], key=lambda x: int(label[x][1:])):
            rec(c, 0)
    else:
        rec(root, 0)

def main():
    out = [open(os.path.join(PROJ, 'head.tex'), encoding='utf-8').read()]
    for sid, title in SECTIONS:
        st = os.path.join(PROJ, 'sec_%s.tex' % sid)
        out.append('\n\\section{%s}\n\\label{sec:%s}\n' % (title, sid))
        if os.path.exists(st):
            out.append(inline(open(st, encoding='utf-8').read()))
        if sid == 'external':
            exec(open(os.path.join(PROJ, 'external.py')).read(), globals())
            out.append('{\\small\\begin{longtable}{@{}p{0.44\\textwidth}p{0.52\\textwidth}@{}}')
            for head_, rows in EXTERNAL:
                out.append('\\multicolumn{2}{@{}l}{\\textit{%s}} \\\\[2pt]' % head_)
                for code, meaning in rows:
                    out.append('\\raggedright\\rc{%s} & %s \\\\[1pt]' % (tt_escape(code).replace('\\_', '\\_\\allowbreak{}'), meaning))
                out.append('\\\\[-4pt]')
            out.append('\\end{longtable}}')
        if sid == 'tree':
            out.append('\\begin{multicols}{2}\\footnotesize\\raggedright\n'); tree(out); out.append('\\end{multicols}\n')
        for f in sec_files.get(sid, []):
            emit_file(f, out)
        st2 = os.path.join(PROJ, 'sec_%s_after.tex' % sid)
        if os.path.exists(st2):
            out.append(inline(open(st2, encoding='utf-8').read()))
    out.append(open(os.path.join(PROJ, 'tail.tex'), encoding='utf-8').read())
    tex = '\n'.join(out)
    tex = tex.replace('@NITEMS@', str(len(items))).replace('@NFILES@', str(len(files))).replace('@NBOUNDARY@', str(len(bitems)))
    open(sys.argv[1], 'w', encoding='utf-8').write(tex)
    print('items', len(items), 'files', len(files), 'missing explanations', len(missing))
    open(os.path.join(PROJ, 'missing.txt'), 'w').write('\n'.join(missing) + '\n')
    unused = set(expl) - used_keys
    if unused: print('UNUSED KEYS', sorted(unused)[:40])
    if set(NOTES) - used_notes:
        raise SystemExit('NOTES FOR DECLARATIONS NOT IN THE ACCOUNT: %s' % sorted(NOTES[k][0] for k in set(NOTES) - used_notes))

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] != '--lib':
    main()
