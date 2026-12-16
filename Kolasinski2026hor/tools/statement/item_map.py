#!/usr/bin/env python3
"""Write ITEMS of roots.py from item_map.json, the reviewed map of the items of hor.tex to declarations
(14 December 2026). For each item N.M of hor.tex: 'roots', the declarations formalising its assertions,
as [module, name, what it formalises]; 'principal', the declaration carrying the notes on the item
(notes/N.M.tex); 'missing', the assertions without a declaration, as [part, what, where it was
searched]; 'remarks'. Proof steps are not roots, even when named after the item."""
import os, json, re
HERE = os.path.dirname(os.path.abspath(__file__))
M = json.load(open(os.path.join(HERE, 'item_map.json'), encoding='utf-8'))
items = [x['num'] for x in json.load(open(os.path.join(HERE, 'hor_items.json'))) if x['env'] != 'miniremark' or x['num'] in M]
src = open(os.path.join(HERE, 'roots.py'), encoding='utf-8').read()
a = src.index('ITEMS = {'); b = src.index('\n}\n', a) + 3
body = 'ITEMS = {\n' + ''.join('    %r: %r,\n' % (it, [(r[0], r[1]) for r in M.get(it, {}).get('roots', [])]) for it in items) + '}\n'
head = src[:src.index('ITEMS = {')]
head = head[:head.index('# The roots of the account')] if '# The roots of the account' in head else head
new_head = ('# The roots of the account. ITEMS: for each numbered item of hor.tex, the declarations formalising its\n'
            '# assertions, written by item_map.py from item_map.json (the reviewed map, 14 December 2026). CITED: for a\n'
            '# result cited in hor.tex (key and locator of the citation), the declarations of the cited work whose name\n'
            '# carries the locator and to which the code of MK2 refers.\n')
open(os.path.join(HERE, 'roots.py'), 'w', encoding='utf-8').write(head + new_head + body + src[b:])
print(len(items), 'items;', sum(len(M.get(it, {}).get('roots', [])) for it in items), 'roots; empty:', [it for it in items if not M.get(it, {}).get('roots')])
