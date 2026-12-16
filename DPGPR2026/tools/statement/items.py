#!/usr/bin/env python3
"""Explanations by lines (see parse_items in gen.py).

python3 items.py skeleton          give every numbered declaration without an explanation an entry
                                   'TODO', in the file expl/NN_SECTION.txt of its section (NN is
                                   10, 20, ... in the order of the sections), in the order of the
                                   account; run convert next
python3 items.py convert           rewrite every explanation of a numbered declaration that quotes
                                   no line: one item per unit of the declaration (code_units); the
                                   old text goes to the first item, the others get TODO
python3 items.py convert-ctx       give every context box an explanation by lines, one item for
                                   each line (with its indented continuation); standard lines get
                                   a fixed text (ctx_text), the others TODO
python3 items.py realign-ctx      rebuild the explanations of the context boxes of every file whose boxes
                                   changed (lines added or removed, boxes renumbered), keeping each old
                                   item where its quoted lines occur again; new lines get TODO
python3 items.py check [FILE...]   check the explanations by lines of the given expl files (all by
                                   default), of declarations and of context boxes: quotes, texts,
                                   references; report the TODO items
"""
import sys, os, re
HERE_ = os.path.dirname(os.path.abspath(__file__))
args = sys.argv[1:]
sys.argv = ['gen', '--lib']
__file__ = os.path.join(HERE_, 'gen.py')
exec(open(__file__).read())

def decls():
    """key -> (file, node, code, starts)"""
    out = {}
    for f in files:
        for n in files[f]:
            v = nodes[n]; s0 = node_start(n); e0 = s0 + len(v['text'].encode())
            nm = primary_name(n)
            key = '%s :: %s' % (f, nm if nm != 'HB.instance' else 'HB.instance@%d' % line_of(n))
            st = set()
            code = render_code(f, s0, e0, n, st)
            out[key] = (f, n, code, st)
    saved = dict(expl); expl.clear()
    for f in files: emit_file(f, [])     # fills CTX_BOXES
    expl.update(saved)
    for key, box in CTX_BOXES.items():
        out[key] = (key.split()[1], None, box, set())
    return out

def blocks(fn):
    """[(key or None, header line, body lines)] of an expl file"""
    out = [[None, None, []]]
    for line in open(fn, encoding='utf-8').read().split('\n'):
        if line.startswith('@@'): out.append([' '.join(line[2:].split()), line, []])
        else: out[-1][2].append(line)
    return out

def quoted(raw):
    return re.search(r'^> ', raw, flags=re.M) is not None

def skeleton():
    D = decls(); new = collections.defaultdict(list)
    for key, (f, n, code, st) in D.items():
        if n is None or key in expl: continue
        new[section_of(f)].append((int(label[n][1:]), key))
    sids = [sid for sid, _t in SECTIONS]
    for sid, lst in new.items():
        fn = os.path.join(PROJ, 'expl', '%02d_%s.txt' % (10 * (sids.index(sid) + 1), sid))
        old = open(fn, encoding='utf-8').read() if os.path.exists(fn) else ''
        add = ''.join('@@ %s\nTODO\n\n' % key for _l, key in sorted(lst))
        open(fn, 'w', encoding='utf-8').write(old + ('\n' if old and not old.endswith('\n') else '') + add)
        print('%-28s new entries %4d' % (os.path.basename(fn), len(lst)))

def convert():
    D = decls(); tot = {}
    for fn in sorted(globmod.glob(os.path.join(PROJ, 'expl', '*.txt'))):
        bl = blocks(fn); changed = False; cnt = [0, 0]
        for b in bl:
            key = b[0]
            if key not in D: continue
            body = '\n'.join(b[2]); text = body.strip()
            if quoted(text): continue
            f, n, code, st = D[key]
            plain = [vb_plain(l) for l in code.split('\n')]
            units = code_units(code, st)
            out = []
            for j, (a, z) in enumerate(units):
                out += ['> ' + plain[i].strip() for i in range(a, z) if plain[i].strip()]
                out += [text if j == 0 else 'TODO', '']
            trail = len(body) - len(body.rstrip('\n'))
            b[2] = '\n'.join(out).rstrip('\n').split('\n') + [''] * max(trail, 1)
            changed = True; cnt[0 if len(units) == 1 else 1] += 1
        if changed:
            txt = '\n'.join((b[1] + '\n' if b[1] is not None else '') + '\n'.join(b[2]) for b in bl)
            open(fn, 'w', encoding='utf-8').write(txt)
        tot[os.path.basename(fn)] = cnt
    for k, (one, many) in tot.items():
        print('%-28s one unit %4d   several units %4d' % (k, one, many))

# ---------------------------------------------------------------- context boxes
STRUCT = {
    'fieldType': ('a~field, a~structure `fieldType` of MathComp',
                  'fields, structures `fieldType` of MathComp'),
    'realType': ('a~field of real numbers, a~structure `realType` of MathComp',
                 'fields of real numbers, structures `realType` of MathComp'),
    'rcfType': ('a~real closed field, a~structure `rcfType` of MathComp',
                'real closed fields, structures `rcfType` of MathComp'),
    'realFieldType': ('an~ordered field, a~structure `realFieldType` of MathComp',
                      'ordered fields, structures `realFieldType` of MathComp'),
    'finType': ('a~finite type, a~structure `finType` of MathComp',
                'finite types, structures `finType` of MathComp'),
    'choiceType': ('a~type with a~choice function, given by the structure `choiceType` of MathComp',
                   'types with choice functions, given by the structure `choiceType` of MathComp'),
}
PSTRUCT = {
    'lmodType': ('a~vector space over~`{0}`, a~structure `lmodType` of MathComp',
                 'vector spaces over~`{0}`, structures `lmodType` of MathComp'),
    'algebra': ('an~algebra over~`{0}` in the sense of `algebra`',
                'algebras over~`{0}` in the sense of `algebra`'),
    'graded_algebra': ('a~graded algebra over~`{0}` in the sense of `graded_algebra`',
                       'graded algebras over~`{0}` in the sense of `graded_algebra`'),
    'grading': ('a~grading of~`{0}` in the sense of `grading`',
                'gradings of~`{0}` in the sense of `grading`'),
}
NOTATION = {
    'Rn := (R_n R n)': r'The abbreviation `Rn` stands for the vector space~$\R^{\adim}$.',
    'hBn := (@euclidean_inner_productP R n)':
        r'The abbreviation `hBn` stands for the proof that the Euclidean inner product of~$\R^{\adim}$'
        r' is an~inner product.',
    'hbn := (@coordinate_basisP R n)':
        r'The abbreviation `hbn` stands for the proof that the standard basis of~$\R^{\adim}$ is'
        r' a~basis.',
    'Nn := (inner_norm hBn)': r'The abbreviation `Nn` stands for the Euclidean norm of~$\R^{\adim}$.',
    'hNn := (inner_norm_real_norm hBn)':
        r'The abbreviation `hNn` stands for the proof that the Euclidean norm of~$\R^{\adim}$ is'
        r' a~norm.',
    'RnM := (inner_metric_space hBn)':
        r'The abbreviation `RnM` stands for~$\R^{\adim}$ as a~metric space, with the Euclidean'
        r' distance.',
    'HK := (@hausdorff_measure R RnM k)':
        r'The abbreviation `HK` stands for the Hausdorff measure~$\HM^{\vdim}$ over the metric space'
        r' `RnM`.',
    'GB := (grassmann_bundle R n k)':
        r'The abbreviation `GB` stands for $\R^{\adim} \times \pgrass{\adim}{\vdim}$.',
    'NH := (hom_norm hBn hBn hbn)':
        r'The abbreviation `NH` stands for the norm $|A| = (A \bullet A)^{1/2}$ of'
        r' $\Hom(\R^{\adim},\R^{\adim})$.',
    'hH := (hom_inner_productP hBn hBn hbn)':
        r'The abbreviation `hH` stands for the proof that the inner product $A \bullet B$ of'
        r' $\Hom(\R^{\adim},\R^{\adim})$ is an~inner product.',
    'N1 := (fun t : R^o => `|t|)':
        r'The abbreviation `N1` stands for the absolute value $[ t \mapsto |t| ]$ on~$\R$.',
    'G := (orthogonal_projectors R n k)':
        r'The abbreviation `G` stands for the set $\pgrass{\adim}{\vdim}$ of `orthogonal_projectors`.',
}
HYP = [
    (r'is_inner_product (\w+)', 'that~`{1}` is an~inner product, in the sense of `is_inner_product`'),
    (r'is_basis (\w+)', 'that the family~`{1}` is a~basis, in the sense of `is_basis`'),
    (r'is_real_norm (\w+)', 'that~`{1}` is a~norm, in the sense of `is_real_norm`'),
    (r'bilinear (\w+)', 'that~`{1}` is bilinear, in the sense of `bilinear`'),
]

def names_subject(names, kind):
    ns = ['$%s$' % x if kind == 'num' and re.fullmatch(r'[a-z]', x) else '`%s`' % x for x in names]
    return ns[0] if len(ns) == 1 else ', '.join(ns[:-1]) + ' and~' + ns[-1]

def ctx_text(line):
    """the fixed explanation of a standard line of a context box, or None"""
    l = ' '.join(line.split())
    m = re.fullmatch(r'Section ([\w\']+)\.', l)
    if m:
        return (r'The section~\rc{%s} begins. When it ends, its variables and hypotheses become'
                r' parameters of the declarations that use them.' % tt_escape(m.group(1)))
    m = re.fullmatch(r'End ([\w\']+)\.', l)
    if m:
        return (r'The section~\rc{%s} ends; its variables, hypotheses and abbreviations are no longer'
                r' in scope.' % tt_escape(m.group(1)))
    m = re.fullmatch(r'Local Notation (.+)\.', l)
    if m:
        return NOTATION.get(m.group(1))
    m = re.fullmatch(r'Variables? ([\w\' ]+?) ?: ?(.+)\.', l)
    if m:
        names = m.group(1).split(); t = m.group(2).split(); pl = len(names) > 1
        subj = lambda w, kind: (w + 's ' if pl else w + '~') + names_subject(names, kind)
        if t == ['nat']:
            return '%s %s.' % (subj('The number', 'num'), 'are natural numbers' if pl else 'is a~natural number')
        if len(t) == 1 and t[0] in STRUCT:
            return '%s %s %s.' % (subj('The type', 'type'), 'are' if pl else 'is', STRUCT[t[0]][pl])
        if len(t) == 2 and t[0] in PSTRUCT and re.fullmatch(r'\w+', t[1]):
            w = 'The type' if t[0] == 'lmodType' else 'The variable'   # a record value is no type
            return '%s %s %s.' % (subj(w, 'type'), 'are' if pl else 'is', PSTRUCT[t[0]][pl].format(t[1]))
        if len(t) == 2 and t[0] == 'set' and not pl:
            return 'The set~`%s` is a~subset of~`%s`.' % (names[0], t[1])
        mm = re.fullmatch(r'(\w+) -> \1 -> (\w+)', m.group(2))
        if mm and not pl:
            return ('The function~`%s` assigns a~member of~`%s` to every pair of members of~`%s`.'
                    % (names[0], mm.group(2), mm.group(1)))
        return None
    m = re.fullmatch(r'Hypothesis (\w+) ?: ?(.+)\.', l)
    if m:
        h, st = m.groups()
        for pat, txt in HYP:
            mm = re.fullmatch(pat, st)
            if mm: return 'The proof~`%s` certifies %s.' % (h, txt.format(None, mm.group(1)))
        mm = re.fullmatch(r'\(1 ?\+ ?1 : (\w+)\) != 0', st)
        if mm:
            return (r'The hypothesis~`%s` states that $1 + 1 \ne 0$ in~`%s`, that is, the characteristic'
                    r' of~`%s` is not~$2$.' % (h, mm.group(1), mm.group(1)))
        mm = re.fullmatch(r'\(0 < (\w) <= (\w)\)%N', st)
        if mm:
            return (r'The proof~`%s` certifies $0 < %s \le %s$. The suffix \rc{\%%N} marks an~inequality'
                    r' between natural numbers.' % (h, mm.group(1), mm.group(2)))
    return None

def ctx_units(box):
    """one unit for each line of a context box, with its indented continuation lines"""
    plain = [vb_plain(l) for l in box.split('\n')]
    units = []
    for i, l in enumerate(plain):
        if not l.strip(): continue
        if units and l[:1].isspace(): units[-1][1] = i + 1
        else: units.append([i, i + 1])
    return units, plain

def convert_ctx():
    D = decls(); auto = todo = new = 0
    ctxkeys = sorted((k for k in D if k.startswith('ctx ')), key=lambda k: (k.split()[1], int(k.split()[-1])))
    fns = sorted(globmod.glob(os.path.join(PROJ, 'expl', '*.txt')))
    fbl = {fn: blocks(fn) for fn in fns}
    for key in ctxkeys:
        mod = key.split()[1]
        if key in expl and quoted(expl[key]): continue
        units, plain = ctx_units(D[key][2])
        out = []
        for j, (a, z) in enumerate(units):
            out += ['> ' + plain[i].strip() for i in range(a, z)]
            t = ctx_text(plain[a]) if z == a + 1 else None
            if j == 0 and key in expl: t = expl[key].strip() + ('\n' + t if t else '')
            if t: auto += 1
            else: todo += 1
            out += [t or 'TODO', '']
        body = out + ['']
        placed = False
        for fn, bl in fbl.items():
            for i, b in enumerate(bl):
                if b[0] == key:
                    b[2] = body; placed = True; break
            if placed: break
        if not placed:
            for fn, bl in fbl.items():
                idx = [i for i, b in enumerate(bl) if b[0] and b[0].split(' :: ')[0] == mod]
                if idx:
                    bl.insert(idx[0], [key, '@@ ' + key, body]); placed = True; break
        assert placed, key
        new += 1
    for fn, bl in fbl.items():
        txt = '\n'.join((b[1] + '\n' if b[1] is not None else '') + '\n'.join(b[2]) for b in bl)
        open(fn, 'w', encoding='utf-8').write(txt)
    print('context boxes converted %d, items with a fixed text %d, TODO items %d' % (new, auto, todo))

def realign_ctx():
    """rebuild the explanations of the context boxes of every file whose boxes no longer match them (lines
    added or removed, boxes renumbered): an old item is kept where its quoted lines occur again, in order;
    a new line gets the fixed text of ctx_text or TODO"""
    D = decls(); kept = auto = todo = nmod = 0
    fns = sorted(globmod.glob(os.path.join(PROJ, 'expl', '*.txt')))
    fbl = {fn: blocks(fn) for fn in fns}
    norm = lambda l: ' '.join(l.split())
    bymod = collections.defaultdict(list)
    for k in D:
        if k.startswith('ctx '): bymod[k.split()[1]].append(k)
    oldmods = collections.defaultdict(list)
    for fn, bl in fbl.items():
        for b in bl:
            if b[0] and b[0].startswith('ctx '): oldmods[b[0].split()[1]].append((fn, b))
    for mod in sorted(set(bymod) | set(oldmods)):
        keys = sorted(bymod.get(mod, []), key=lambda k: int(k.split()[-1]))
        olds = sorted(oldmods.get(mod, []), key=lambda x: int(x[1][0].split()[-1]))
        # the old items: (quoted lines, text lines)
        items_ = []
        for _fn, b in olds:
            q, t = [], []
            for line in b[2] + ['> ']:
                if line.startswith('> '):
                    if t and any(x.strip() for x in t): items_.append([[norm(x) for x in q], t, False]); q, t = [], []
                    q.append(line[2:])
                elif q: t.append(line)
        def matches(key):
            units, plain = ctx_units(D[key][2])
            want = [norm(plain[i]) for a, z in units for i in range(a, z)]
            got = [norm(l[2:]) for l in expl.get(key, '').split('\n') if l.startswith('> ')]
            return want == got
        if keys and len(olds) == len(keys) and all(matches(k) for k in keys):
            continue
        nmod += 1; newbodies = []
        for key in keys:
            units, plain = ctx_units(D[key][2])
            lines = [(i, a, z) for a, z in units for i in [a]]
            out = []; j = 0
            while j < len(units):
                a, z = units[j]
                # the longest unused old item quoting the lines of units j, j+1, ...
                best = None
                for it in items_:
                    if it[2]: continue
                    n = len(it[0]); acc = []; jj = j
                    while jj < len(units) and len(acc) < n:
                        acc += [norm(plain[i]) for i in range(*units[jj])]; jj += 1
                    if acc == it[0] and (best is None or n > len(best[0][0])): best = (it, jj)
                if best:
                    it, jj = best; it[2] = True; kept += 1
                    out += ['> ' + plain[i].strip() for u in units[j:jj] for i in range(*u)]
                    out += [l for l in it[1]]
                    if out[-1].strip(): out.append('')
                    j = jj; continue
                out += ['> ' + plain[i].strip() for i in range(a, z)]
                t = ctx_text(plain[a]) if z == a + 1 else None
                if t: auto += 1
                else: todo += 1
                out += [t or 'TODO', '']
                j += 1
            newbodies.append((key, out + ['']))
        # replace the old entries of the module by the new ones, at the place of the first old entry
        place = None
        for fn, bl in fbl.items():
            for i, b in enumerate(bl):
                if b[0] and b[0].startswith('ctx ') and b[0].split()[1] == mod:
                    if place is None: place = (fn, i)
        if place is None:
            for fn, bl in fbl.items():
                idx = [i for i, b in enumerate(bl) if b[0] and b[0].split(' :: ')[0] == mod]
                if idx: place = (fn, idx[0]); break
        if place is None and newbodies:
            # a module new to the account: its boxes go to the end of the file of its library (a new
            # file expl/900_<library>.txt if the library has none)
            lib = mod.split('.')[0]
            fn = next((f for f in fns if os.path.basename(f).split('_', 1)[-1] == lib + '.txt'), None)
            if fn is None:
                fn = os.path.join(PROJ, 'expl', '900_%s.txt' % lib); fns.append(fn); fbl[fn] = []
            fbl[fn] = fbl[fn] + [[k, '@@ ' + k, body] for k, body in newbodies]
            continue
        for fn, bl in fbl.items():
            fbl[fn] = [b for b in bl if not (b[0] and b[0].startswith('ctx ') and b[0].split()[1] == mod)] \
                if fn != (place or (None,))[0] else bl
        if place:
            fn, i = place; bl = fbl[fn]
            first = bl[i] if i < len(bl) else None
            rest = [b for b in bl if not (b[0] and b[0].startswith('ctx ') and b[0].split()[1] == mod)]
            at = rest.index(first) if first in rest else len([b for b in bl[:i] if b in rest])
            fbl[fn] = rest[:at] + [[k, '@@ ' + k, body] for k, body in newbodies] + rest[at:]
    for fn, bl in fbl.items():
        txt = '\n'.join((b[1] + '\n' if b[1] is not None else '') + '\n'.join(b[2]) for b in bl)
        open(fn, 'w', encoding='utf-8').write(txt)
    print('files realigned %d; old items kept %d, items with a fixed text %d, TODO items %d' % (nmod, kept, auto, todo))

def check(fns):
    D = decls(); bad = 0; todo = 0; nq = 0; unq = []
    for fn in fns:
        for key, _h, body in blocks(fn):
            if key not in D: continue
            raw = '\n'.join(body).strip()
            if not quoted(raw): unq.append(key); continue
            nq += 1
            pre, its = parse_items(raw)
            t = sum(1 for _q, x in its if re.search(r'\bTODO\b', x) or not x)
            todo += t
            try:
                match_items(key, [(q, x if x and not re.search(r'\bTODO\b', x) else 'x') for q, x in its],
                            D[key][2])
                line_items(key, raw.replace('TODO', 'x'), D[key][2], D[key][0])
            except Exception as ex:
                bad += 1; print('ERROR', ex)
            if t: print('TODO  %s: %d item(s)' % (key, t))
    print('explanations by lines %d, errors %d, TODO items %d, without quotes %d'
          % (nq, bad, todo, len(unq)))
    for k in unq: print('  not by lines:', k)

if args[:1] == ['skeleton']: skeleton()
elif args[:1] == ['convert']: convert()
elif args[:1] == ['convert-ctx']: convert_ctx()
elif args[:1] == ['realign-ctx']: realign_ctx()
elif args[:1] == ['check']:
    fns = args[1:] or sorted(globmod.glob(os.path.join(PROJ, 'expl', '*.txt')))
    check([os.path.join(PROJ, 'expl', os.path.basename(x)) for x in fns])
else: print(__doc__)
