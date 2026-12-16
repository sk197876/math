"""The numbered items of hor.tex (number from hor.aux, kind, label, lines): writes hor_items.json."""
import os
HERE = os.path.dirname(os.path.abspath(__file__))
import re, json, sys
_SRC = os.environ.get('HOR_SRC', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'manuscript'))
T = open(os.path.join(_SRC, 'hor.tex')).read().split('\n')
aux = open(os.path.join(_SRC, 'hor.aux')).read()
lab = dict(re.findall(r'\\newlabel\{([^}]*)\}\{\{([^}]*)\}', aux))
envs = 'theorem|lemma|definition|proposition|corollary|remark|example|miniremark'
items = []; sec = 0; cnt = 0; cur = None
for i, l in enumerate(T, 1):
    if re.match(r'\s*\\section\*?\{', l) and not l.lstrip().startswith('%'):
        if '\\section*' not in l: sec += 1; cnt = 0
    m = re.match(r'\s*\\begin\{(%s)\}(\[[^]]*\])?' % envs, l)
    if m and not l.lstrip().startswith('%'):
        cnt += 1
        cur = dict(env=m.group(1), num='%d.%d' % (sec, cnt), start=i, title=(m.group(2) or ''))
    if cur:
        lm = re.search(r'\\label\{([^}]*)\}', l)
        if lm and 'label' not in cur: cur['label'] = lm.group(1)
        if re.match(r'\s*\\end\{%s\}' % cur['env'], l):
            cur['end'] = i
            if 'label' in cur and lab.get(cur['label']) not in (None, cur['num']):
                cur['auxnum'] = lab[cur['label']]
            items.append(cur); cur = None
json.dump(items, open(os.path.join(HERE, 'hor_items.json'), 'w'), indent=0)
bad = [x for x in items if 'auxnum' in x]
print(len(items), 'items;', len(bad), 'number mismatches', bad[:3])
