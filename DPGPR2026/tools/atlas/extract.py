#!/usr/bin/env python3
"""Extract the declarations of the mapped subprojects (ATLAS in the project.py of the account:
for DPGPR2026, the subprojects DPGPR2026 and DPDRG2018 and the modules of Allard1972 they
require), their references in statements and in proofs, and the declarations of other libraries
they refer to."""
import os, sys, re, bisect, collections, subprocess, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'statement'))
import globdeps as g
import closure_lib as cl

REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
LIBDIR = g.LIBDIR
ATLAS = g.PROJECT['ATLAS']
ROOTLIBS = tuple(ATLAS['roots'])          # every tracked module is mapped
REQUIRED = tuple(ATLAS.get('required', ()))   # only the modules the mapped modules require
SUB = ROOTLIBS + REQUIRED
CTXKW = ('Variable', 'Variables', 'Hypothesis', 'Hypotheses', 'Notation', 'Context', 'Let')
TERMINATORS = ('Qed.', 'Defined.', 'Admitted.', 'Abort.')

def tracked_unmodified(lib):
    """module names of the subproject whose source is tracked and equal to HEAD"""
    d = LIBDIR[lib]
    out = subprocess.run(['git', '-C', REPO, 'ls-files', d + '/theories'], capture_output=True, text=True).stdout.split()
    mod_ = subprocess.run(['git', '-C', REPO, 'status', '--porcelain', d + '/theories'], capture_output=True, text=True).stdout
    changed = set(l[3:] for l in mod_.splitlines())
    res = []
    for p in out:
        if p in changed or not p.endswith('.v'): continue
        name = os.path.basename(p)[:-2]
        if os.path.exists(os.path.join(g.ROOTS[lib], name + '.glob')):
            res.append(lib + '.' + name)
    return sorted(res)

def required_modules(mods):
    """modules of the libraries REQUIRED required, directly or through other such modules, by
    the modules mods (the `lib` references of their .glob files)"""
    seen, todo = set(), list(mods)
    while todo:
        mp = todo.pop()
        lib, name = mp.split('.', 1)
        for line in open(os.path.join(g.ROOTS[lib], name + '.glob'), encoding='utf-8', errors='replace'):
            m = re.match(r'R\d+:\d+ ((\w+)\.\S+) <> <> lib$', line.rstrip('\n'))
            if m and m.group(2) in REQUIRED and m.group(1) not in seen:
                seen.add(m.group(1)); todo.append(m.group(1))
    return seen

def first_kw(text):
    w = text.split()
    i = 0
    while i < len(w) and (w[i] in ('Local', 'Global', 'Program', 'Polymorphic') or w[i].startswith('#[')):
        i += 1
    return w[i] if i < len(w) else ''

_index = {}
def index(mp):
    if mp not in _index:
        m = g.mod(mp)
        by = collections.defaultdict(list)
        for d in m.defs:
            by[d[4]].append(d)
        _index[mp] = by
    return _index[mp]

def sentence_kind(m, k):
    t = m.text(k)
    kw = first_kw(t)
    if t.startswith('HB.instance'): return 'inst'
    if kw in CTXKW: return 'ctx'
    return kw

_decl = {}
def decl_sentences(mp):
    """sentence index -> True for sentences declaring constants (by the glob definitions)"""
    if mp in _decl: return _decl[mp]
    m = g.mod(mp)
    res = {}
    for d in m.defs:
        if d[0] in ('var', 'sec', 'mod', 'modtype', 'binder', 'abbrev', 'not', 'syndef', 'lib'): continue
        k = m.sentence_at(d[1])
        if k is None: continue
        res.setdefault(k, []).append(d)
    for k in range(len(m.sents)):
        if m.text(k).startswith('HB.instance'): res.setdefault(k, [])
    _decl[mp] = res
    return res

def lookup(ref, ctx_mp):
    """ref -> ('node', id) | ('ctx', (mp, k)) | None ; id = (mp, k) or (mp, 'SIG', name)"""
    s, e, mp, sp, nm, kd = ref
    if kd in ('lib', 'sec', 'mod', 'modtype', 'not') or not g.internal(mp): return None
    if kd == 'var':
        if ':' in nm: return None
        last = nm.split('.')[-1]
        c = [d for d in index(mp).get(last, []) if d[0] == 'var' and (d[3] + '.' + d[4]).endswith(nm)]
        if mp == ctx_mp:
            c2 = [d for d in c if d[1] <= s]
            c = c2 or c
        if not c: return None
        d = max(c, key=lambda d: d[1])
        return ('ctx', (mp, g.mod(mp).sentence_at(d[1])))
    if kd in ('defax', 'prfax') or sp != '<>':
        red = cl.sealed_redirect(mp, sp.split('.')[0])
        if red: return ('node', red)
    c = [d for d in index(mp).get(nm, []) if d[0] not in ('var', 'sec', 'binder')]
    if sp != '<>':
        c2 = [d for d in c if d[3] == sp or d[3].endswith('.' + sp)]
        c = c2 or c
    if not c: return None
    if len(c) > 1 and mp == ctx_mp:
        c2 = [d for d in c if d[1] <= s]
        if c2: c = [max(c2, key=lambda d: d[1])]
    d = c[0]
    m = g.mod(mp)
    k = m.sentence_at(d[1])
    if k is None: return None
    if d[0] == 'abbrev' or sentence_kind(m, k) == 'ctx':
        return ('ctx', (mp, k))
    b = cl.blocks(mp).get(k)
    if b: return ('node', b)
    return ('node', (mp, k))

def expand(refs, ctx_mp, follow_vars=True):
    """node ids referred to by the references, through context sentences"""
    out, seen = [], set()
    stack = [(r, ctx_mp) for r in refs]
    while stack:
        r, cm = stack.pop()
        t = lookup(r, cm)
        if t is None: continue
        if t[0] == 'node':
            if t[1] not in out: out.append(t[1])
        else:
            if t[1] in seen or t[1][1] is None: continue
            seen.add(t[1])
            mm = g.mod(t[1][0])
            if not follow_vars and sentence_kind(mm, t[1][1]) != 'Notation' and not mm.text(t[1][1]).startswith('Local Notation'):
                continue
            stack.extend((x, t[1][0]) for x in mm.refs_in(*mm.sents[t[1][1]]))
    return out

def ctx_of(refs, ctx_mp):
    """context sentences used (transitively)"""
    seen = []
    stack = [(r, ctx_mp) for r in refs]
    while stack:
        r, cm = stack.pop()
        t = lookup(r, cm)
        if t is None or t[0] != 'ctx' or t[1][1] is None or t[1] in seen: continue
        seen.append(t[1])
        mm = g.mod(t[1][0])
        stack.extend((x, t[1][0]) for x in mm.refs_in(*mm.sents[t[1][1]]))
    return sorted(seen)

class Node:
    pass

def make_node(nid, full):
    """full=True: a declaration of a subproject (with proof references)."""
    mp = nid[0]; m = g.mod(mp)
    n = Node(); n.id = nid; n.mp = mp; n.proof_refs = []; n.proof_lines = 0; n.ps = n.pe = None
    if nid[1] == 'SIG':
        a, b = cl.sig_block(m, nid[2])
        s, e = m.sents[a][0], m.sents[b][1]
        n.kind = 'sig'; n.name = nid[2]; n.k = a
        # sealed implementation modules in the same file: proof references
        for k in range(len(m.sents)):
            if cl.blocks(mp).get(k) == nid and not (a <= k <= b):
                n.proof_refs += list(m.refs_in(*m.sents[k]))
    else:
        k = nid[1]; n.k = k
        s, e = m.sents[k]
        t = m.text(k); kw = first_kw(t)
        decl = decl_sentences(mp)
        # proof or definitional script
        j = k + 1; term = None
        if not t.startswith('HB.instance'):
            while j < len(m.sents) and j not in decl and first_kw(m.text(j)) not in ('Section', 'End', 'Module') \
                  and sentence_kind(m, j) != 'ctx':
                tj = m.text(j).strip()
                if tj in TERMINATORS or tj.split()[-1] in TERMINATORS:
                    term = tj.split()[-1]; j += 1; break
                j += 1
        if term == 'Defined.':
            e = m.sents[j - 1][1]
        elif term is not None:
            ps, pe = m.sents[k][1], m.sents[j - 1][1]
            n.proof_refs = list(m.refs_in(ps, pe))
            n.proof_lines = m.src[ps:pe].count(b'\n')
            n.ps, n.pe = ps, pe
        names = [d[4] for d in m.defs if s <= d[1] < e and d[0] not in ('binder', 'var', 'sec')]
        if t.startswith('HB.instance'):
            n.kind = 'inst'; n.name = 'HB.instance'
        else:
            kinds = [d[0] for d in m.defs if m.sents[k][0] <= d[1] < m.sents[k][1]]
            n.kind = 'thm' if (kinds and kinds[0] in ('prf', 'thm') and term != 'Defined.') else 'def'
            n.name = names[0] if names else '?'
        n.names = names
    if nid[1] == 'SIG':
        n.names = [d[4] for d in m.defs if s <= d[1] < e and d[0] not in ('binder', 'var', 'sec', 'modtype')]
    n.s, n.e = s, e
    n.line = m.src[:s].count(b'\n') + 1
    n.doc = m.doc(n.k)
    n.stmt_refs = list(m.refs_in(s, e))
    n.full = full
    return n

def build(treeset=None):
    """treeset: the declarations of the statement tree which carry explanations; by default
    every declaration of closure.pkl"""
    mods = {lib: tracked_unmodified(lib) for lib in SUB}
    # the required libraries: only the modules behind the root libraries, not the whole folder
    need = required_modules([mp for lib in ROOTLIBS for mp in mods[lib]])
    for lib in REQUIRED:
        mods[lib] = [mp for mp in mods[lib] if mp in need]
    nodes = {}
    for lib in SUB:
        for mp in mods[lib]:
            m = g.mod(mp)
            bl = cl.blocks(mp)
            for k in sorted(decl_sentences(mp)):
                nid = bl.get(k) or (mp, k)
                if nid[0] != mp: continue
                if nid not in nodes:
                    nodes[nid] = make_node(nid, True)
    # statement tree of the theorem of the account
    pkl = os.path.join(g.PROJ, 'closure.pkl')
    if not os.path.exists(pkl):
        subprocess.run([sys.executable, os.path.join(g.TOOLS, 'closure.py')], check=True, stdout=subprocess.DEVNULL)
    tree = pickle.load(open(pkl, 'rb'))
    tnodes = tree['nodes']
    if treeset is None:
        treeset = set(n for n, v in tnodes.items() if v['kind'] not in CTXKW and n != cl.VROOT)
    for nid in treeset:
        if nid not in nodes:
            assert nid[0].split('.')[0] not in SUB, nid
            nodes[nid] = make_node(nid, False)
    # edges; boundary nodes of the Federer library
    edges_s, edges_p = {}, {}
    work = list(nodes)
    for nid in work:
        n = nodes[nid]
        if n.full or nid in treeset:
            es = [x for x in expand(n.stmt_refs, n.mp) if x != nid]
        else:
            es = []
        ep = [x for x in expand(n.proof_refs, n.mp, follow_vars=False) if x != nid and x not in es] if n.full else []
        for x in es + ep:
            if x not in nodes:
                if x[0].split('.')[0] in SUB:
                    continue          # untracked or modified file of a subproject
                try:
                    nodes[x] = make_node(x, False)
                except Exception as ex:
                    print('SKIP', x, ex); continue
        edges_s[nid] = [x for x in es if x in nodes]
        edges_p[nid] = [x for x in ep if x in nodes]
    for nid in nodes:
        edges_s.setdefault(nid, []); edges_p.setdefault(nid, [])
    return nodes, edges_s, edges_p, treeset, tree['root'], mods

if __name__ == '__main__':
    nodes, es, ep, treeset, root, mods = build()
    c = collections.Counter((n.mp.split('.')[0], n.kind) for n in nodes.values())
    print(sorted(c.items()))
    print('nodes', len(nodes), 'stmt edges', sum(map(len, es.values())), 'proof edges', sum(map(len, ep.values())))
    print('federer modules', len(set(n.mp for n in nodes.values() if n.mp.startswith('Federer'))))
    pickle.dump((nodes, es, ep, treeset, root, mods), open(os.path.join(HERE, 'extract.pkl'), 'wb'))
