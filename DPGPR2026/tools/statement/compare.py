import os
import sys, pickle, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import globdeps as g
d = pickle.load(open(os.path.join(g.PROJ, 'closure.pkl'),'rb')); nodes = d['nodes']
named = collections.defaultdict(set)
for nid, v in nodes.items():
    for nm in v['names']:
        named[nid[0]].add(nm.split('.')[-1])
missing = []
K = []
for line in open(os.path.join(g.PROJ, 'probe.out')):
    p = line.split()
    if len(p) != 2 or p[0] not in 'TOI': continue
    tag, path = p
    parts = path.split('.')
    mp = parts[0] + '.' + parts[1]
    rest = parts[2:]
    K.append((tag, mp, rest))
    if rest[-1] not in named[mp]:
        missing.append((tag, mp, '.'.join(rest)))
print(len(K), 'kernel refs;', len(missing), 'not in source closure')
for m in missing: print(m)
