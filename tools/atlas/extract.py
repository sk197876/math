#!/usr/bin/env python3
"""Declarations of the four libraries of this repository and their references.

For every tracked, unmodified source file whose compiled .glob file matches it (MD5 digest in
the first line of the .glob), find the declarations, the references in their statements and in
their proofs, and the context sentences (section variables, local notations) they use.
Phase 1 analyses each file in a worker process; phase 2 resolves references between files."""
import os, sys, re, bisect, hashlib, subprocess, collections, multiprocessing

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
LIBS = ['DPGPR', 'DPDRG', 'Allard', 'Federer']
LIBDIR = {'Federer': 'Federer1969', 'Allard': 'Allard1972', 'DPDRG': 'DPDRG2018', 'DPGPR': 'DPGPR2026'}
BUILD_ROOT = os.environ.get('BUILD_ROOT', os.path.join(REPO, '_build'))
BUILD = {lib: os.path.join(BUILD_ROOT, folder, 'theories') for lib, folder in LIBDIR.items()}

def glob_dir(lib):
    """Directory of the .glob files: ATLAS_GLOB_<LIB>, or the build tree."""
    return os.environ.get('ATLAS_GLOB_' + lib.upper(), BUILD[lib])

CTXKW = ('Variable', 'Variables', 'Hypothesis', 'Hypotheses', 'Notation', 'Context', 'Let')
TERMINATORS = ('Qed.', 'Defined.', 'Admitted.', 'Abort.')
NODEF = ('var', 'sec', 'mod', 'modtype', 'binder', 'abbrev', 'not', 'syndef', 'lib')
WS = re.compile(rb'\s*')
TOK = re.compile(rb'\(\*|"|\.(?=\s|\Z)')
TOKC = re.compile(rb'\(\*|\*\)|"')
P1 = re.compile(r'Federer(?: \(1969\))?,? (\d)\.(\d+)(?:\.(\d+))?')
P2 = re.compile(r'\b([1-5])\.(\d{1,2})\.(\d{1,2})\b')

def skip_comment(b, i):
    """i at '(*'; return the offset after the matching '*)'."""
    n = len(b); depth = 1; i += 2
    while depth:
        m = TOKC.search(b, i)
        if not m: return n
        t = m.group()
        if t == b'(*': depth += 1; i = m.end()
        elif t == b'*)': depth -= 1; i = m.end()
        else:
            j = b.find(b'"', m.end()); i = n if j < 0 else j + 1
    return i

def split(b):
    """Sentences (start, end) and the comments between sentences."""
    n = len(b); pos = 0; sents = []; comments = []
    while True:
        pos = WS.match(b, pos).end()
        if pos >= n: break
        if b.startswith(b'(*', pos):
            e = skip_comment(b, pos); comments.append((pos, e)); pos = e; continue
        start = pos; i = pos
        while True:
            m = TOK.search(b, i)
            if not m: end = n; break
            t = m.group()
            if t == b'(*': i = skip_comment(b, m.start())
            elif t == b'"':
                j = b.find(b'"', m.end()); i = n if j < 0 else j + 1
            else:
                if m.start() > start and b[m.start() - 1:m.start()] == b'.': i = m.end(); continue
                end = m.end(); break
        sents.append((start, end)); pos = end
    return sents, comments

def inner_comments(b):
    out = []; i = 0; n = len(b)
    while True:
        m = TOKC.search(b, i)
        if not m: break
        t = m.group()
        if t == b'(*':
            e = skip_comment(b, m.start()); out.append((m.start(), e)); i = e
        elif t == b'"':
            j = b.find(b'"', m.end()); i = n if j < 0 else j + 1
        else: i = m.end()
    return out

def strip_comments(b):
    """Text with comments blanked and empty lines removed."""
    cs = inner_comments(b)
    if cs:
        a = bytearray(b)
        for s, e in cs:
            for i in range(s, e):
                if a[i] != 10: a[i] = 32
        b = bytes(a)
    return '\n'.join(l.rstrip() for l in b.decode('utf-8', 'replace').split('\n') if l.strip())

def first_kw(t):
    w = t.split()
    i = 0
    while i < len(w) and (w[i] in ('Local', 'Global', 'Program', 'Polymorphic') or w[i].startswith('#[')): i += 1
    return w[i] if i < len(w) else ''

def fed_item(*texts):
    for t in texts:
        for P in (P1, P2):
            for mm in P.finditer(t):
                return (int(mm.group(1)), int(mm.group(2)), int(mm.group(3) or 0))
    return None

def analyse(arg):
    mp, vpath, gpath, internal = arg
    b = open(vpath, 'rb').read()
    defs = []; refs = []
    with open(gpath, encoding='utf-8', errors='replace') as fh:
        for line in fh:
            c = line[0]
            if c == 'R':
                p = line.rstrip('\n').split(' ')
                if len(p) < 5: continue
                kd = p[-1]
                if kd in ('lib', 'sec', 'not', 'mod'): continue
                rmp = p[1]
                if rmp.split('.', 1)[0] not in internal: continue
                se = p[0][1:].split(':')
                refs.append((int(se[0]), int(se[1]), rmp, p[2], ' '.join(p[3:-1]), kd))
            elif c in 'DF' or line.startswith('binder'):
                continue
            else:
                p = line.rstrip('\n').split(' ')
                if len(p) < 4 or ':' not in p[1]: continue
                se = p[1].split(':')
                try: defs.append((p[0], int(se[0]), int(se[1]), p[2], ' '.join(p[3:])))
                except ValueError: pass
    refs.sort(); rstarts = [r[0] for r in refs]
    def refs_in(s, e): return refs[bisect.bisect_left(rstarts, s):bisect.bisect_left(rstarts, e)]
    sents, comments = split(b)
    starts = [s for s, _ in sents]
    def sent_at(off):
        k = bisect.bisect_right(starts, off) - 1
        return k if k >= 0 and off < sents[k][1] else None
    nl = [i for i, ch in enumerate(b) if ch == 10] if len(b) < 4000000 else []
    def line_of(off): return bisect.bisect_left(nl, off) + 1
    heads = [b[s:min(e, s + 240)].decode('utf-8', 'replace') for s, e in sents]
    kws = [first_kw(h) for h in heads]
    def is_ctx(k): return kws[k] in CTXKW and not heads[k].startswith('HB.instance')
    # modules: signatures and sealed modules
    stack = []; block = {}; sealed = {}; sigrange = {}
    for k, h in enumerate(heads):
        w = h.replace(':', ' : ').split()
        if not w: continue
        if w[0] == 'Module' and len(w) >= 3 and w[1] == 'Type':
            nm = w[2].rstrip('.'); stack.append((nm, (mp, 'SIG', nm), k))
        elif w[0] == 'Module':
            full = b[sents[k][0]:sents[k][1]]
            sig = None
            if len(w) >= 4 and w[2] == ':':
                sig = (mp, 'SIG', w[3].rstrip('.'))
                for r in refs_in(*sents[k]):
                    if r[5] == 'modtype': sig = (r[2], 'SIG', r[3] if r[4] == '<>' else r[4]); break
                sealed[w[1]] = sig
            if b':=' in full: continue
            if len(w) >= 2 and w[1] not in ('Import', 'Export'): stack.append((w[1].rstrip('.'), sig, k))
            else: continue
        elif w[0] == 'End' and len(w) >= 2 and stack and stack[-1][0] == w[1].rstrip('.'):
            nm, sig, k0 = stack.pop()
            if sig is not None and heads[k0].split()[1] == 'Type': sigrange[nm] = (k0, k)
            if sig is not None: block[k] = sig
            continue
        if stack and stack[-1][1] is not None: block[k] = stack[-1][1]
    # declarations
    byname = collections.defaultdict(list)
    for d in defs: byname[d[4]].append(d)
    decl = {}
    for d in defs:
        if d[0] in NODEF: continue
        k = sent_at(d[1])
        if k is not None: decl.setdefault(k, []).append(d)
    for k, h in enumerate(heads):
        if h.startswith('HB.instance'): decl.setdefault(k, [])
    def resolve(r):
        """reference -> ('N', id) | ('C', k) | ('X', mp, sp, nm, kd) | None"""
        s, e, rmp, sp, nm, kd = r
        if kd == 'modtype': return None
        if rmp != mp:
            return None if kd == 'var' else ('X', rmp, sp, nm, kd)
        if kd == 'var':
            if ':' in nm: return None
            last = nm.split('.')[-1]
            c = [d for d in byname.get(last, ()) if d[0] == 'var' and (d[3] + '.' + d[4]).endswith(nm)]
            c2 = [d for d in c if d[1] <= s]; c = c2 or c
            if not c: return None
            k = sent_at(max(c, key=lambda d: d[1])[1])
            return ('C', k) if k is not None else None
        if kd in ('defax', 'prfax') or sp != '<>':
            sg = sealed.get(sp.split('.')[0])
            if sg: return ('N', sg)
        c = [d for d in byname.get(nm, ()) if d[0] not in ('var', 'sec', 'binder')]
        if sp != '<>':
            c2 = [d for d in c if d[3] == sp or d[3].endswith('.' + sp)]; c = c2 or c
        if not c: return None
        if len(c) > 1:
            c2 = [d for d in c if d[1] <= s]
            if c2: c = [max(c2, key=lambda d: d[1])]
        d = c[0]; k = sent_at(d[1])
        if k is None: return None
        if d[0] == 'abbrev' or is_ctx(k): return ('C', k)
        return ('N', block.get(k) or (mp, k))
    def rset(s, e):
        out = set()
        for r in refs_in(s, e):
            t = resolve(r)
            if t: out.add(t)
        return out
    def doc(k):
        s = sents[k][0]; pe = sents[k - 1][1] if k > 0 else 0
        return '\n'.join(b[a:z].decode('utf-8', 'replace') for a, z in comments if pe <= a and z <= s)
    def clean_doc(d):
        d = re.sub(r'\(\*+|\*+\)', ' ', d); d = ' '.join(d.split())
        d = re.sub(r'^Source for \[[^\]]*\]:\s*', '', d)
        return re.sub(r'\s+Source for \[', ' • [', d)
    ctx_refs = {}; ctx_used = set()
    def ctx_closure(rs):
        out = []; st = [t[1] for t in rs if t[0] == 'C']
        while st:
            k = st.pop()
            if k in out: continue
            out.append(k)
            if k not in ctx_refs: ctx_refs[k] = rset(*sents[k])
            st.extend(t[1] for t in ctx_refs[k] if t[0] == 'C')
        ctx_used.update(out)
        return sorted(out)
    nodes = []; items = collections.Counter(); impl = collections.defaultdict(set)
    done_sig = set()
    for k in sorted(decl):
        sg = block.get(k)
        if sg is not None:
            if sg[0] == mp and sg[2] in sigrange:
                a, z = sigrange[sg[2]]
                if a <= k <= z:
                    if sg in done_sig: continue
                    done_sig.add(sg)
                    s, e = sents[a][0], sents[z][1]
                    sr = rset(s, e)
                    dtx = '\n'.join(b[s + x:s + y].decode('utf-8', 'replace') for x, y in inner_comments(b[s:e]))
                    nodes.append(dict(id=sg, kind='sig', name=sg[2], line=line_of(s), s=s, pl=0,
                        names=[d[4] for d in defs if s <= d[1] < e and d[0] not in ('binder', 'var', 'sec', 'modtype')],
                        sref=sr, pref=set(), ctx=ctx_closure(sr), code=strip_comments(b[s:e]), doc=clean_doc(dtx),
                        item=fed_item(dtx)))
                    continue
            impl[sg] |= rset(*sents[k])      # a sentence of a sealed implementation
            j = k + 1
            while j < len(sents) and j not in decl and kws[j] not in ('Section', 'End', 'Module') and not is_ctx(j):
                impl[sg] |= rset(*sents[j]); j += 1
            continue
        s, e = sents[k]
        h = heads[k]; pref = set(); pl = 0; term = None
        if not h.startswith('HB.instance'):
            j = k + 1
            while j < len(sents) and j not in decl and kws[j] not in ('Section', 'End', 'Module') and not is_ctx(j):
                tj = b[sents[j][0]:sents[j][1]].split()
                if tj and tj[-1].decode('utf-8', 'replace') in TERMINATORS:
                    term = tj[-1].decode(); j += 1; break
                j += 1
            if term == 'Defined.': e = sents[j - 1][1]
            elif term is not None:
                ps, pe = sents[k][1], sents[j - 1][1]
                pref = rset(ps, pe); pl = b.count(b'\n', ps, pe)
        names = [d[4] for d in defs if s <= d[1] < e and d[0] not in ('binder', 'var', 'sec')]
        if h.startswith('HB.instance'): kind, name = 'inst', 'HB.instance'
        else:
            kinds = [d[0] for d in decl[k]]
            kind = 'thm' if (kinds and kinds[0] in ('prf', 'thm') and term != 'Defined.') else 'def'
            name = names[0] if names else '?'
        sr = rset(s, e); dtx = doc(k)
        it = fed_item(dtx)
        if it: items[it[:2]] += 1
        nodes.append(dict(id=(mp, k), kind=kind, name=name, line=line_of(s), s=s, pl=pl, names=names, sref=sr,
                          pref=pref - sr, ctx=ctx_closure(sr), code=strip_comments(b[s:e]), doc=clean_doc(dtx), item=it))
    # proof references through local notations (not through section variables)
    for n in nodes:
        for t in list(n['pref']):
            if t[0] == 'C': ctx_closure([t])
    for sg in impl:
        for t in list(impl[sg]):
            if t[0] == 'C': ctx_closure([t])
    export = {}
    for nm, ds in byname.items():
        out = []
        for d in ds:
            if d[0] in ('var', 'sec', 'binder'): continue
            k = sent_at(d[1])
            if k is None: continue
            tgt = ('C', k) if (d[0] == 'abbrev' or is_ctx(k)) else ('N', block.get(k) or (mp, k))
            out.append((d[3], tgt))
        if out: export[nm] = out
    fileitem = None
    if items: fileitem = items.most_common(1)[0][0]
    else:
        c = collections.Counter()
        for mm in P1.finditer(b.decode('utf-8', 'replace')): c[(int(mm.group(1)), int(mm.group(2)))] += 1
        if c: fileitem = c.most_common(1)[0][0]
    return dict(mp=mp, nodes=nodes, ctx={k: (ctx_refs[k], kws[k] == 'Notation', strip_comments(b[sents[k][0]:sents[k][1]])) for k in ctx_used},
                export=export, sealed=sealed, impl=dict(impl), fileitem=fileitem, md5=hashlib.md5(b).hexdigest())

def modules():
    """(mp, source, glob) of the usable files, and the reasons for the skipped ones."""
    out = []; skipped = collections.Counter()
    for lib in LIBS:
        d = LIBDIR[lib]; gd = glob_dir(lib)
        tracked = subprocess.run(['git', '-C', REPO, 'ls-files', d + '/theories'], capture_output=True, text=True).stdout.split()
        st = subprocess.run(['git', '-C', REPO, 'status', '--porcelain', d + '/theories'], capture_output=True, text=True).stdout
        changed = set(l[3:] for l in st.splitlines())
        for p in tracked:
            if not p.endswith('.v'): continue
            name = os.path.basename(p)[:-2]
            if p in changed: skipped[(lib, 'modified')] += 1; continue
            g = os.path.join(gd, name + '.glob')
            if not os.path.exists(g): skipped[(lib, 'not compiled')] += 1; continue
            with open(g, 'rb') as fh: dig = fh.readline().split()
            src = os.path.join(REPO, p)
            if len(dig) != 2 or dig[1].decode() != hashlib.md5(open(src, 'rb').read()).hexdigest():
                skipped[(lib, 'compiled from another version')] += 1; continue
            out.append((lib + '.' + name, src, g))
    return out, skipped

def run(procs=6):
    mods, skipped = modules()
    internal = frozenset(LIBS)
    with multiprocessing.Pool(procs) as pool:
        res = pool.map(analyse, [m + (internal,) for m in mods], chunksize=64)
    R = {r['mp']: r for r in res}
    nodes = {}
    for r in res:
        for n in r['nodes']: n['mp'] = r['mp']; nodes[n['id']] = n
    def cross(t):
        _, rmp, sp, nm, kd = t
        r = R.get(rmp)
        if r is None: return None
        if kd in ('defax', 'prfax') or sp != '<>':
            sg = r['sealed'].get(sp.split('.')[0])
            if sg: return ('N', sg), rmp
        c = r['export'].get(nm)
        if not c: return None
        if sp != '<>':
            c2 = [x for x in c if x[0] == sp or x[0].endswith('.' + sp)]; c = c2 or c
        return c[0][1], rmp
    memo = {}
    def targets(mp, rs, allctx):
        """node ids reached from resolved references, through context sentences"""
        out = set(); st = [(mp, t) for t in rs]; seen = set()
        while st:
            m, t = st.pop()
            if t[0] == 'X':
                c = cross(t)
                if c is None: continue
                t, m = c
            if t[0] == 'N':
                out.add(t[1]); continue
            key = (m, t[1])
            if key in seen: continue
            seen.add(key)
            c = R[m]['ctx'].get(t[1]) if m in R else None
            if c is None: continue
            if not allctx and not c[1]: continue
            st.extend((m, x) for x in c[0])
        return out
    ES, EP = {}, {}
    for nid, n in nodes.items():
        s = targets(n['mp'], n['sref'], True); s.discard(nid)
        ES[nid] = s
        EP[nid] = targets(n['mp'], n['pref'], False) - s - {nid}
    for r in res:
        for sg, rs in r['impl'].items():
            if sg in nodes:
                EP[sg] |= targets(r['mp'], rs, False) - ES[sg] - {sg}
    for nid in nodes:
        ES[nid] = sorted((x for x in ES[nid] if x in nodes), key=str); EP[nid] = sorted((x for x in EP[nid] if x in nodes), key=str)
    return nodes, ES, EP, R, skipped

if __name__ == '__main__':
    import time; t0 = time.time()
    nodes, ES, EP, R, skipped = run()
    c = collections.Counter((n['mp'].split('.')[0], n['kind']) for n in nodes.values())
    print(sorted(c.items()))
    print('files', len(R), 'nodes', len(nodes), 'stmt', sum(map(len, ES.values())), 'proof', sum(map(len, EP.values())),
          'skipped', dict(skipped), '%.0fs' % (time.time() - t0))
    print('code MB %.1f doc MB %.1f' % (sum(len(n['code']) for n in nodes.values()) / 1e6, sum(len(n['doc']) for n in nodes.values()) / 1e6))
