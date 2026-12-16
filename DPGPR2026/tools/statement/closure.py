import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from closure_lib import *
import closure_lib
sys.setrecursionlimit(100000)
def find_root(mp_, nm_):
    m_ = g.mod(mp_)
    for d in m_.defs:
        if d[4] == nm_ and d[0] not in ('var', 'sec', 'binder'):
            return (mp_, m_.sentence_at(d[1]))
    raise SystemExit('root not found: %s %s' % (mp_, nm_))
if g.PROJECT.get('ROOTS'):
    # several roots (project.py: ROOTS, a list of (module, name)): a virtual root refers to them
    roots_ = []
    for mp_, nm_ in g.PROJECT['ROOTS']:
        r_ = find_root(mp_, nm_)
        build(r_)
        if r_ not in roots_: roots_.append(r_)
    root = VROOT
    nodes[root] = dict(id=root, names=[], text='', doc='', kind='Roots', deps=roots_, ext=[], start=0)
else:
    ROOT_MOD, ROOT_NAME = g.PROJECT['ROOT']
    root = find_root(ROOT_MOD, ROOT_NAME)
    build(root)

# ---- implicit structure instances (HB.instance), from the kernel-level probe
import re
def name_node(mp, nm):
    tm = g.mod(mp)
    for d in tm.defs:
        if d[4] == nm and d[0] not in ('var', 'sec'):
            return (mp, tm.sentence_at(d[1]))
    return None

inst_of = collections.defaultdict(list)   # type node -> [instance node]
for line in open(os.path.join(g.PROJ, 'probe.out')):
    p = line.split()
    if len(p) != 2 or '__canonical__' not in p[1] or p[1].split('.')[0] not in g.ROOTS:
        continue
    parts = p[1].split('.')
    mp = parts[0] + '.' + parts[1]
    X = parts[-1].split('__canonical__')[0]
    m = g.mod(mp)
    for k, (s0, e0) in enumerate(m.sents):
        t = m.text(k)
        if not t.startswith('HB.instance'):
            continue
        refs = list(m.refs_in(s0, e0))
        # expand local abbreviations one level
        ext = []
        for r in refs:
            if r[5] == 'abbrev' and g.internal(r[2]):
                for dd in g.mod(r[2]).defs:
                    if dd[0] == 'abbrev' and dd[4] == r[4] and (r[2] != mp or dd[1] <= s0):
                        kk = g.mod(r[2]).sentence_at(dd[1])
                        ext += list(g.mod(r[2]).refs_in(*g.mod(r[2]).sents[kk]))
        hit = None
        for r in refs + ext:
            if not (g.internal(r[2]) and r[5] in ('def', 'rec', 'ind', 'proj', 'defax', 'constr')):
                continue
            names_ = [r[4]]
            nn = name_node(r[2], r[4])
            if nn is not None and nn[1] is not None:
                tm_ = g.mod(nn[0]); s1, e1 = tm_.sents[nn[1]]
                names_ += [d_[4] for d_ in tm_.defs if s1 <= d_[1] < e1 and d_[0] in ('rec', 'ind', 'def')]
            for nm_ in names_:
                if X == nm_ or X.endswith('_' + nm_):
                    hit = (r[0], r[1], r[2], r[3], nm_, r[5])
                    break
            if hit: break
        if hit is None:
            continue
        tn = name_node(hit[2], hit[4])
        nid = (mp, k)
        if tn is None:
            tn = root
        if nid not in inst_of[tn]:
            inst_of[tn].append(nid)
for tn, lst in inst_of.items():
    if tn not in nodes:
        print('INSTANCE TYPE NOT IN CLOSURE', tn, lst)
        build(tn)
    for nid in lst:
        build(nid)
        nodes[nid]['kind'] = 'HB.instance'
        if nid not in nodes[tn]['deps'] and nid != tn:
            nodes[tn].setdefault('insts', []).append(nid)
            nodes[tn]['deps'].append(nid)
print('nodes', len(nodes))
bylib = collections.Counter(n[0].split('.')[0] for n in nodes)
print(bylib)
bykind = collections.Counter(v['kind'] for v in nodes.values())
print(bykind)
print('unresolved', len(unresolved))
for u, c in unresolved.most_common(40): print('  ', u, c)
import pickle
pickle.dump(dict(nodes=nodes, root=root, external=external), open(os.path.join(g.PROJ, 'closure.pkl'), 'wb'))
