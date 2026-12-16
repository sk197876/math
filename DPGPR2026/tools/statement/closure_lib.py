#!/usr/bin/env python3
import os, sys, json, collections
sys.path.insert(0, '.')
import globdeps as g

# node id: (modpath, sentence index) ; for sealed signatures: (modpath, 'SIG', name)
nodes = {}      # id -> dict(names, text, doc, deps(list of ids), ext(set), kind)
VROOT = ('@ROOTS', 0)
# Follow, from a lemma, the context declarations its proof refers to (PROOF_CONTEXT in project.py).
PROOF_CONTEXT = bool(g.PROJECT.get('PROOF_CONTEXT', False) or os.environ.get('PROOF_CONTEXT'))
THMKINDS = ('Lemma', 'Theorem', 'Corollary', 'Proposition', 'Fact', 'Remark', 'Example')
CTXDECL = ('Variable', 'Variables', 'Hypothesis', 'Hypotheses', 'Context', 'Let')
_secspans, _pctx = {}, {}

def first_word(m, k):
    w = m.text(k).split()
    if w and w[0] in ('Local', 'Global', '#[local]', '#[global]', '#[export]', 'Program') and len(w) > 1:
        return w[1]
    return w[0] if w else ''

def section_spans(m):
    """the sentence index ranges (start, end) of the sections and modules of a file"""
    if m.modpath not in _secspans:
        spans, stack = [], []
        for k in range(len(m.sents)):
            w = m.text(k).split()
            if len(w) == 2 and w[0] in ('Section', 'Module') and w[1].endswith('.'):
                stack.append((w[1][:-1], k))
            elif len(w) == 2 and w[0] == 'End' and stack and stack[-1][0] == w[1][:-1]:
                spans.append((stack.pop()[1], k))
        _secspans[m.modpath] = spans
    return _secspans[m.modpath]

def in_scope(m, c, k):
    """the context declaration with sentence index c is in scope at the sentence k"""
    inner = [sp for sp in section_spans(m) if sp[0] < c < sp[1]]
    if not inner:
        return True
    sp = min(inner, key=lambda sp: sp[1] - sp[0])
    return sp[0] < k < sp[1]

def decl_end(m, k):
    """the last sentence index of the declaration beginning at k (its proof or Defined included)"""
    if first_word(m, k) in THMKINDS or m.text(k + 1 if k + 1 < len(m.sents) else k).strip().startswith('Proof'):
        j = k + 1
        while j < len(m.sents) and m.text(j).strip().split()[-1:] not in (['Qed.'], ['Defined.'], ['Admitted.'], ['Abort.']):
            j += 1
        return j if j < len(m.sents) else k
    return k

def proof_ctx(mp, k):
    """the context declarations (same file) on which the declaration at sentence k depends after its
    section closes: those its text or proof refers to, and those of the declarations of the file which
    its text or proof refers to, as far as they are in scope at k"""
    key = (mp, k)
    if key in _pctx:
        return _pctx[key] or []
    _pctx[key] = None                     # in progress
    m = g.mod(mp); out = []
    for ref in m.refs_in(m.sents[k][0], m.sents[decl_end(m, k)][1]):
        if ref[2] != mp or ref[5] in ('binder', 'lib', 'mod', 'modtype', 'sec'):
            continue
        for t in resolve(m, ref, ref[0]):
            if t == 'EXT' or t[0] != mp or t[1] == 'SIG' or t[1] == k:
                continue
            w = first_word(m, t[1])
            if w in CTXDECL:
                cand = [t]
            elif w in THMKINDS or w in ('Definition', 'Fixpoint', 'Let'):
                cand = proof_ctx(mp, t[1])
            else:
                cand = []
            for c in cand:
                if c not in out and in_scope(m, c[1], k):
                    out.append(c)
    _pctx[key] = out
    return out   # the virtual root of an account with several roots
external = collections.Counter()
unresolved = collections.Counter()

def strip_binders(t):
    return t

def sig_block(m, signame):
    """Sentence range of Module Type signame ... End signame."""
    a = b = None
    for k in range(len(m.sents)):
        t = m.text(k)
        if t.split() [:3] == ['Module', 'Type', signame + '.'] or t.startswith('Module Type ' + signame):
            a = k
        if a is not None and t.strip() == 'End ' + signame + '.':
            b = k
            break
    return a, b

_blocks = {}
def blocks(mp):
    """sentence index -> SIG node id, for sentences inside a Module Type or a sealed Module."""
    if mp in _blocks:
        return _blocks[mp]
    tm = g.mod(mp)
    res = {}
    stack = []
    for k in range(len(tm.sents)):
        t = tm.text(k)
        w = t.replace(':', ' : ').split()
        if w[0] == 'Module' and len(w) >= 3 and w[1] == 'Type':
            stack.append((w[2].rstrip('.'), (mp, 'SIG', w[2].rstrip('.'))))
        elif w[0] == 'Module' and ':=' in t:
            continue
        elif w[0] == 'Module' and len(w) >= 4 and w[2] == ':':
            stack.append((w[1], sealed_redirect(mp, w[1])))
        elif w[0] == 'Module' and len(w) >= 2 and w[1] not in ('Import', 'Export'):
            stack.append((w[1].rstrip('.'), None))
        elif w[0] == 'End' and stack and stack[-1][0] == w[1].rstrip('.'):
            stack.pop()
            continue
        if stack and stack[-1][1] is not None:
            res[k] = stack[-1][1]
    _blocks[mp] = res
    return res

def resolve(m, ref, ctx_off):
    out = resolve0(m, ref, ctx_off)
    res = []
    for t in out:
        if t != 'EXT' and t[1] != 'SIG':
            t = blocks(t[0]).get(t[1], t)
        if t not in res:
            res.append(t)
    return res

def resolve0(m, ref, ctx_off):
    """ref -> list of node ids"""
    s, e, mp, sp, nm, kd = ref
    if kd in ('lib', 'sec'):
        return []
    if kd == 'var' and ':' in nm:
        return []
    if not g.internal(mp):
        external[(mp, sp, nm, kd)] += 1
        return ['EXT']
    tm = g.mod(mp)
    if kd in ('mod', 'modtype'):
        return []
    cands = g.find_def(mp, sp, nm, kd)
    if not cands:
        unresolved[(mp, sp, nm, kd)] += 1
        return []
    if kd == 'var':
        # choose the declaration nearest before the use (same file)
        c = [d for d in cands if d[1] <= ctx_off] if mp == m.modpath else cands
        d = max(c, key=lambda d: d[1]) if c else cands[0]
        return [(mp, tm.sentence_at(d[1]))]
    if len(cands) > 1:
        if mp == m.modpath:
            c = [d for d in cands if d[1] <= ctx_off]
            if c:
                cands = [max(c, key=lambda d: d[1])]
        # prefer ax in module type over def in sealed module: handled below
    out = []
    for d in cands:
        kind, ds, de, dsp, dnm = d
        k = tm.sentence_at(ds)
        if k is None:
            unresolved[(mp, sp, nm, kd, 'nosent')] += 1
            continue
        out.append((mp, k))
    return out[:1] if kd not in ('defax', 'prfax') else out

def sealed_redirect(mp, sp):
    """For a reference to a member of module sp in mp: if the module is sealed by a signature,
    return node id of the signature block."""
    tm = g.mod(mp)
    for k in range(len(tm.sents)):
        t = tm.text(k)
        w = t.replace(':', ' : ').split()
        if len(w) >= 4 and w[0] == 'Module' and w[1] == sp and w[2] == ':':
            signame = w[3].rstrip('.')
            # signature may be in another file
            for r in tm.refs_in(*tm.sents[k]):
                if r[5] == 'modtype':
                    return (r[2], 'SIG', r[3] if r[4] == '<>' else r[4])
            return (mp, 'SIG', signame)
    return None

def build(nid):
    if nid in nodes:
        return
    mp = nid[0]
    m = g.mod(mp)
    if nid[1] == 'SIG':
        a, b = sig_block(m, nid[2])
        if a is None or b is None:
            print('SIGFAIL', nid); nodes[nid] = dict(id=nid, names=[], text='', doc='', kind='sigfail', deps=[], ext=[], start=0); return
        s, e = m.sents[a][0], m.sents[b][1]
        text = m.src[s:e].decode()
        doc = m.doc(a)
        kind = 'sig'
    else:
        k = nid[1]
        s, e = m.sents[k]
        text = m.text(k)
        w0 = text.split()[0]
        if w0 in ('Definition', 'Lemma', 'Theorem', 'Fixpoint', 'Local', 'Program', 'Instance', 'Canonical', 'Let') \
           and ':=' not in strip_binders(text) and k + 1 < len(m.sents) and m.text(k + 1).split()[0] == 'Proof.':
            j = k + 1
            while j < len(m.sents) and m.text(j).strip() not in ('Qed.', 'Defined.', 'Admitted.', 'Abort.') \
                  and not m.text(j).strip().startswith('Proof. ') :
                j += 1
            if j < len(m.sents) and m.text(j).strip() == 'Defined.':
                e = m.sents[j][1]
                text = m.src[s:e].decode()
            elif j < len(m.sents) and m.text(j).strip().startswith('Proof. ') and m.text(j).strip().endswith('Defined.'):
                e = m.sents[j][1]
                text = m.src[s:e].decode()
        doc = m.doc(k)
        kind = text.split()[0]
        if kind in ('Local', 'Global', '#[local]', '#[global]', '#[export]'):
            kind = text.split()[1]
    names = [d[4] for d in m.defs if s <= d[1] < e and d[0] not in ('binder',)]
    node = dict(id=nid, names=names, text=text, doc=doc, kind=kind, deps=[], ext=[], start=s)
    nodes[nid] = node
    for ref in m.refs_in(s, e):
        rs, re_, rmp, rsp, rnm, rkd = ref
        if rkd in ('defax', 'prfax') or (rsp != '<>' and g.internal(rmp) and rkd not in ('var',)):
            red = sealed_redirect(rmp, rsp.split('.')[0]) if g.internal(rmp) else None
            if red:
                if red != nid and red not in node['deps']:
                    node['deps'].append(red)
                continue
        for t in resolve(m, ref, rs):
            if t == 'EXT':
                x = (rmp, rnm, rkd)
                if x not in node['ext']:
                    node['ext'].append(x)
            elif t != nid and t not in node['deps']:
                node['deps'].append(t)
    if PROOF_CONTEXT and nid[1] != 'SIG' and kind in THMKINDS:
        # a section variable, hypothesis or local definition used in the proof, directly or through another
        # declaration of the same section, is a parameter of the declaration when the section closes
        for t in proof_ctx(mp, nid[1]):
            if t not in node['deps'] and t != nid:
                node['deps'].append(t)
    for d in node['deps']:
        build(d)

