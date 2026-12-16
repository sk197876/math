"""The citations of hor.tex (line, key, locator, enclosing item): writes hor_cites.json."""
import os
HERE = os.path.dirname(os.path.abspath(__file__))
import re, json
_SRC = os.environ.get('HOR_SRC', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'manuscript'))
T = open(os.path.join(_SRC, 'hor.tex')).read().split('\n')
items = json.load(open(os.path.join(HERE, 'hor_items.json')))
starts = [(x['start'], x) for x in items]
def owner(i):
    o = None
    for s, x in starts:
        if s <= i: o = x
    return o
rows = []
for i, l in enumerate(T, 1):
    if l.lstrip().startswith('%'): continue
    for m in re.finditer(r'\\cite(?:\[([^\]]*)\])?\{([^}]*)\}', l):
        loc, keys = m.group(1) or '', m.group(2)
        o = owner(i)
        for k in keys.split(','):
            rows.append(dict(line=i, key=k.strip(), loc=loc, item=(o['num'] + ' ' + o['env']) if o else 'intro'))
json.dump(rows, open(os.path.join(HERE, 'hor_cites.json'), 'w'), indent=0)
import collections
c = collections.Counter(r['item'] for r in rows)
print(len(rows), 'citations;', sum(1 for r in rows if r['item'] == 'intro'), 'before 3.1')
