#!/usr/bin/env python3
"""Write aer_proofs.json: the proofs of aer.tex, in order. Each proof belongs to the last numbered item
beginning before it (aer_items.json); its id is the number of the item, followed by '-k' for the k-th
proof of the item when the item has several. 'title' is the optional argument of the proof environment,
'parts' the labels of the parts it names, as aer.aux prints them; 'start' and 'end' are the lines of
\\begin{proof} and \\end{proof}."""
import os, re, json
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.abspath(os.environ.get('AER_PAPER', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'paper')))
lines = open(os.path.join(SRC, 'aer.tex'), encoding='utf-8').read().split('\n')
aux = open(os.path.join(SRC, 'aer.aux'), encoding='utf-8').read()
items = sorted(json.load(open(os.path.join(HERE, 'aer_items.json'))), key=lambda x: x['start'])
LAB = {}
for m in re.finditer(r'\\newlabel\{([^}]*)\}\{\{+([^{}]*)\}', aux): LAB.setdefault(m.group(1), m.group(2))
out = []; open_ = None
for i, l in enumerate(lines, 1):
    if l.lstrip().startswith('%'): continue
    m = re.search(r'\\begin\{proof\}', l)
    if m:
        assert open_ is None, i
        it = [x for x in items if x['start'] <= i]
        assert it, ('proof before every item', i)
        rest = l[m.end():].lstrip(); title = ''
        if rest.startswith('['):
            d = 0
            for j, ch in enumerate(rest):
                d += ch == '['; d -= ch == ']'
                if d == 0: break
            title = rest[1:j]
        # a proof whose title refers to a numbered item (as 'Completion of the proof of \\Cref{thm:main}') belongs
        # to that item; the reference becomes the name and number of the item
        ilab = {x['label']: x for x in items if x.get('label')}
        refs = re.findall(r'\\(?:[cC]|auto|name)?ref\*?\{([^}]*)\}', title)
        target = [ilab[r] for r in refs if r in ilab]
        KIND = dict(theorem='Theorem', lemma='Lemma', proposition='Proposition', corollary='Corollary', remark='Remark')
        if target:
            title = re.sub(r'\\(?:[cC]|auto|name)?ref\*?\{([^}]*)\}', lambda m: KIND.get(ilab[m.group(1)]['env'], '') + ' ' + ilab[m.group(1)]['num'] if m.group(1) in ilab else m.group(0), title)
            parts = []
        else:
            parts = [LAB.get(r, '??') for r in refs]
        open_ = dict(item=target[0]['num'] if target else it[-1]['num'], title=title, parts=parts, start=i)
    if re.search(r'\\end\{proof\}', l) and open_ is not None:
        open_['end'] = i; out.append(open_); open_ = None
cnt = {}
for p in out: cnt[p['item']] = cnt.get(p['item'], 0) + 1
seen = {}
for p in out:
    seen[p['item']] = seen.get(p['item'], 0) + 1
    p['k'] = seen[p['item']]; p['n'] = cnt[p['item']]
    p['id'] = p['item'] if p['n'] == 1 else '%s-%d' % (p['item'], p['k'])
out = [dict(id=p['id'], item=p['item'], k=p['k'], n=p['n'], title=p['title'], parts=p['parts'], start=p['start'], end=p['end']) for p in out]
json.dump(out, open(os.path.join(HERE, 'aer_proofs.json'), 'w', encoding='utf-8'), ensure_ascii=False, indent=0)
print(len(out), 'proofs of', len(cnt), 'items; with titles', sum(1 for p in out if p['title']), '; unresolved parts', [p['id'] for p in out if '??' in p['parts']])
