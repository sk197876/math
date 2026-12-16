#!/usr/bin/env python3
"""Write ../../atlas/article.js: aer.tex as HTML for the article view of the atlas, with
window.ATLAS_ARTICLE = {html, items, nodeItems}. The numbers of items, sections and equations, and the
targets of \\ref and \\eqref, come from aer.aux; the labels of citations from aer.bbl, which also gives the
bibliography. Every numbered item becomes <div class="item" data-item="N.M">; `items` maps N.M to the
nodes of the atlas formalising it (ITEMS of roots.py), `nodeItems` the reverse. Pandoc converts the
LaTeX, expanding the macros of preambule.tex and macros.tex; the formulas are rendered by KaTeX in the
page. Run after tool.py atlas (it reads ../../atlas/data.js)."""
import os, re, json, subprocess, html
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.abspath(os.environ.get('AER_PAPER', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'paper')))   # aer.tex: tools/statement/README.md
OUT = os.path.join(HERE, '..', '..', 'atlas', 'article.js')
os.environ['STATEMENT_DIR'] = HERE
exec(open(os.path.join(HERE, 'roots.py'), encoding='utf-8').read())
tex = open(os.path.join(SRC, 'aer.tex'), encoding='utf-8').read()
aux = open(os.path.join(SRC, 'aer.aux'), encoding='utf-8').read()
bbl = open(os.path.join(SRC, 'aer.bbl'), encoding='utf-8').read()
items = json.load(open(os.path.join(HERE, 'aer_items.json')))

def braced(t, i):
    d = 0
    for j in range(i, len(t)):
        if t[j] == '{' and t[j - 1] != '\\': d += 1
        elif t[j] == '}' and t[j - 1] != '\\':
            d -= 1
            if d == 0: return t[i + 1:j], j + 1
    raise ValueError(t[i:i + 80])

# labels of aer.aux: label -> number
LAB = {}
for m in re.finditer(r'\\newlabel\{([^}]*)\}\{\{', aux):
    try: LAB[m.group(1)] = braced(aux, m.end() - 1)[0]
    except ValueError: pass
# citation labels of aer.bbl
BIB = {m.group(2): re.sub(r'[{}]', '', m.group(1)) for m in re.finditer(r'\\bibitem\[([^\]]*)\]\{([^}]*)\}', bbl)}
ITEMLAB = {x['label']: x['num'] for x in items if x.get('label')}
NAME = dict(theorem='Theorem', lemma='Lemma', corollary='Corollary', definition='Definition', remark='Remark',
            example='Example', proposition='Proposition', miniremark='')

# the TikZ figures, rendered by figures.py to ../../atlas/figures/<name>.png: the line \input{figures/<name>}
# becomes, on the same line, its figure environment with the picture replaced by the image and the number of
# the figure (aer.aux) at the beginning of the caption
def _figure(m):
    name = m.group(1)
    t = re.sub(r'(?<!\\)%.*', '', open(os.path.join(SRC, 'figures', name + '.tex'), encoding='utf-8').read())
    a = t.index('\\begin{tikzpicture}'); b = t.index('\\end{tikzpicture}') + len('\\end{tikzpicture}')
    t = t[:a] + '\\includegraphics[width=0.8\\textwidth]{figures/%s.png}' % name + t[b:]
    lab = re.search(r'\\label\{([^}]*)\}', t)
    if lab and lab.group(1) in LAB: t = t.replace('\\caption{', '\\caption{Figure %s. ' % LAB[lab.group(1)], 1)
    return re.sub(r'\s+', ' ', t).strip()
_n = tex.count('\n')
tex = re.sub(r'^\\input\{figures/([\w-]+)\}', _figure, tex, flags=re.M)
assert tex.count('\n') == _n

# 1. the numbered items: markers around the environments, by the line ranges of aer_items.json
# (\protect does nothing in the PDF; pandoc drops it together with the group following it)
lines = tex.replace('\\protect', '').split('\n')
for x in sorted(items, key=lambda x: -x['start']):
    a, z = x['start'] - 1, x['end'] - 1
    assert re.search(r'\\begin\{%s\}' % x['env'], lines[a]), (x, lines[a])
    assert re.search(r'\\end\{%s\}' % x['env'], lines[z]), (x, lines[z])
    lines[z] = re.sub(r'\\end\{%s\}' % x['env'], '\n\nZZITEMEND\n\n', lines[z], count=1)
    m = re.search(r'\\begin\{%s\}' % x['env'], lines[a])
    rest = lines[a][m.end():]
    title = ''
    if rest.lstrip().startswith('['):
        k = rest.index('['); d = 0
        for j in range(k, len(rest)):
            if rest[j] == '[': d += 1
            elif rest[j] == ']':
                d -= 1
                if d == 0: break
        title, rest = rest[k + 1:j], rest[j + 1:]
    head = (NAME[x['env']] + ' ' if NAME[x['env']] else '') + x['num'] + '.'
    lines[a] = lines[a][:m.start()] + '\n\nZZITEMSTART:%s:%s:ZZ\n\n\\textbf{%s}%s %s' % (
        x['num'], x['env'], head, ' (%s)' % title if title else '', rest)
# the proofs (aer_proofs.json): a marker before each, made the attributes of pandoc's <div class="proof">
PROOFS = json.load(open(os.path.join(HERE, 'aer_proofs.json')))
for pr in PROOFS:
    assert '\\begin{proof}' in lines[pr['start'] - 1], pr
    lines[pr['start'] - 1] = '\n\nZZPROOF:%s:ZZ\n\n' % pr['id'] + lines[pr['start'] - 1]
body = '\n'.join(lines)
body = body[body.index('\\begin{document}') + len('\\begin{document}'):body.index('\\end{document}')]

# lists continued by [resume]: the number of the first item, marked for the HTML
def resume(t):
    out, stack, last, k = [], [], 0, 0
    for m in re.finditer(r'\\begin\{(enumerate|itemize|description)\}(\[resume\])?|\\end\{(enumerate|itemize|description)\}|\\item\b', t):
        if m.group(1):
            start = last + 1 if (m.group(2) and m.group(1) == 'enumerate' and not stack) else 1
            stack.append([m.group(1), start - 1])
            if m.group(2):
                out.append(t[k:m.start()] + '\n\nZZRESUME:%d:ZZ\n\n\\begin{enumerate}' % start); k = m.end()
        elif m.group(3):
            env, n = stack.pop()
            if env == 'enumerate' and not stack: last = n
        elif stack: stack[-1][1] += 1 if len(stack) >= 1 else 0
    return ''.join(out) + t[k:]
body = resume(body)

# 2. references and citations
def ref(lab, paren=False):
    n = LAB.get(lab, '??')
    t = '(%s)' % n if paren else n
    if lab in ITEMLAB: return '\\href{#item-%s}{%s}' % (ITEMLAB[lab], t)
    return t
body = re.sub(r'\\eqref\{([^}]*)\}', lambda m: ref(m.group(1), True), body)
body = re.sub(r'\\(?:c|auto|name)?ref\*?\{([^}]*)\}', lambda m: ref(m.group(1)), body)
def cite(m):
    loc, keys = m.group(1), [k.strip() for k in m.group(2).split(',')]
    labs = ['\\href{#bib-%s}{%s}' % (k, BIB.get(k, k)) for k in keys]
    return '[' + ', '.join(labs) + (', ' + loc if loc else '') + ']'
body = re.sub(r'\\cite\*?(?:\[([^\]]*)\])?\{([^}]*)\}', cite, body)
# a line holding only a label that disappears is removed whole: left empty, it would end the paragraph
body = re.sub(r'\n[ \t]*\\label\{([^}]*)\}[ \t]*(?=\n)', lambda m: '' if m.group(1).startswith(('sec', 'subsec')) or m.group(1) in ITEMLAB else m.group(0), body)

# equation numbers as in the PDF: aer.tex numbers equations within sections (\numberwithin{equation}{section})
# and numbers every row of a display except those with \notag or \nonumber and the starred environments; an
# explicit \tag is kept. KaTeX numbers the rows of gather and align by itself, so a numbered row gets \tag{n}
# and every other row of a gather, an align or a multline gets \notag. The numbers of labelled rows are
# compared with aer.aux (mismatch).
NUMBERED = ('equation', 'gather', 'multline', 'align', 'alignat', 'flalign')
UNNUMBERED = tuple(e + '*' for e in NUMBERED) + ('displaymath',)
def rows_of(t):
    """split t at the row separators \\ outside braces and nested environments"""
    rows, depth, envd, k, i = [], 0, 0, 0, 0
    while i < len(t):
        c = t[i]
        if c == '\\':
            m = re.match(r'\\(begin|end)\{', t[i:])
            if m: envd += 1 if m.group(1) == 'begin' else -1; i += len(m.group(0)); continue
            if t.startswith('\\\\', i) and depth == 0 and envd == 0:
                rows.append(t[k:i]); i += 2; k = i; continue
            i += 2; continue
        if c == '{': depth += 1
        elif c == '}': depth -= 1
        i += 1
    rows.append(t[k:])
    return rows
mismatch = []
SECTION = re.compile(r'\\section\{')
def number_displays(t):
    out, k, pos, sec, cnt = [], 0, 0, 0, 0
    pat = re.compile(r'\\begin\{(%s)\}' % '|'.join(re.escape(e) for e in NUMBERED + UNNUMBERED))
    def step(row):
        nonlocal cnt
        if re.search(r'\\(notag|nonumber|tag)\b', row): return None
        cnt += 1; num = '%d.%d' % (sec, cnt)
        for lab in re.findall(r'\\label\{([^}]*)\}', row):
            if LAB.get(lab, num) != num: mismatch.append((lab, LAB[lab], num))
        return num
    while True:
        m = pat.search(t, pos)
        if not m: break
        ns = len(SECTION.findall(t, k, m.start()))
        if ns: sec += ns; cnt = 0
        env = m.group(1); end = '\\end{%s}' % env
        e = t.index(end, m.end())
        inner = t[m.end():e]
        strip = lambda r: re.sub(r'\\label\{[^}]*\}', '', re.sub(r'\\nonumber\b', r'\\notag', r))
        if env in UNNUMBERED:
            new = '\\begin{%s}%s%s' % (env, strip(inner), end)
        elif env in ('equation', 'multline'):
            num = step(inner)
            rows = [strip(r) for r in rows_of(inner)]
            if num: rows[0] += ' \\tag{%s} ' % num
            elif env == 'multline' and not re.search(r'\\tag\b', inner): rows[0] += ' \\notag '
            if env == 'multline': rows = rows[:1] + [r + ' \\notag ' for r in rows[1:]]
            new = '\\begin{%s}%s%s' % (env, '\\\\'.join(rows), end)
        else:
            rows = []
            for r in rows_of(inner):
                if not r.strip(): rows.append(r); continue
                num = step(r)
                tagged = re.search(r'\\tag\b', r)
                r = re.sub(r'\\notag\b', '', strip(r))
                rows.append(r + (' \\tag{%s} ' % num if num else ('' if tagged else ' \\notag ')))
            new = '\\begin{%s}%s%s' % (env, '\\\\'.join(rows), end)
        out.append(t[k:m.start()] + new); k = e + len(end); pos = k
    return ''.join(out) + t[k:]
body = number_displays(body)
# the other labels (items, sections, items of lists) give no text
body = re.sub(r'\\label\{[^}]*\}', '', body)
# section numbers
k = [0]
def sec(m):
    k[0] += 1; return '\\section{ZZSEC%dZZ ' % k[0]
body = re.sub(r'\\section\{', sec, body)
body = body.replace('\\maketitle', '').replace('\\tableofcontents', '')
body = re.sub(r'\\bibliography\{[^}]*\}|\\bibliographystyle\{[^}]*\}', '', body)
bib = bbl[bbl.index('\\begin{thebibliography}'):]
bib = re.sub(r'\\bibitem\[([^\]]*)\]\{([^}]*)\}', lambda m: '\n\nZZBIB:%s:%s:ZZ\n\n' % (m.group(2), re.sub(r'[{}]', '', m.group(1))), bib)
bib = re.sub(r'\\begin\{thebibliography\}\{.*\}|\\end\{thebibliography\}', '', bib).replace('\\newblock', ' ')
body += '\n\\section*{References}\n' + bib

# 3. pandoc, with the macros of the manuscript
pre = open(os.path.join(SRC, 'macros.tex'), encoding='utf-8').read()
title = braced(tex, tex.index('\\title{') + 6)[0]
# the marginal notes of the author (\\attn), red in the PDF, become red notes in the text
pre += '\n\\renewcommand{\\attn}[2][0pt]{\\textcolor{red}{[#2]}}\n'
doc = pre + '\n\\begin{document}\n' + body + '\n\\end{document}\n'
r = subprocess.run(['pandoc', '-f', 'latex', '-t', 'html', '--katex', '--wrap=none'], input=doc, capture_output=True, text=True)
if r.returncode: raise SystemExit(r.stderr[:3000])
out = r.stdout
warn = [l for l in r.stderr.split('\n') if l.strip()]

# displays: pandoc makes gather and multline into gathered, align into aligned; with their rows numbered
# they become gather and align again, for KaTeX
def tags(m):
    t = m.group(2)
    t = re.sub(r'\\begin\{multlined\}(\[[^\]]*\])?', r'\\begin{gathered}', t).replace('\\end{multlined}', '\\end{gathered}')
    if m.group(1) == 'inline': t = re.sub(r'\\tag\{[^{}]*\}|\\notag\b', '', t)
    else:
        mm = re.fullmatch(r'\s*\\begin\{(gathered|aligned)\}(.*)\\end\{\1\}\s*', t, flags=re.S)
        if mm and re.search(r'\\tag\{|\\notag\b', mm.group(2)):
            env = mm.group(1)[:-2]
            t = '\\begin{%s}%s\\end{%s}' % (env, mm.group(2), env)
    return '<span class="math %s">%s</span>' % (m.group(1), t)
out = re.sub(r'<span class="math (inline|display)">(.*?)</span>', tags, out, flags=re.S)
# 4. markers -> elements
out = re.sub(r'<p>ZZITEMSTART:([^:]*):([^:]*):ZZ</p>', lambda m: '<div class="item %s" data-item="%s" id="item-%s">' % (m.group(2), m.group(1), m.group(1)), out)
out = re.sub(r'<p>ZZITEMEND</p>', '</div>', out)
nproof = len(re.findall(r'<p>ZZPROOF:[^:]*:ZZ</p>\s*<div class="proof">', out))
out = re.sub(r'<p>ZZPROOF:([^:]*):ZZ</p>\s*<div class="proof">', lambda m: '<div class="proof" data-proof="%s" id="proof-%s">' % (m.group(1), m.group(1)), out)
out = re.sub(r'<p>ZZRESUME:(\d+):ZZ</p>\s*<ol>', r'<ol start="\1">', out)
out = re.sub(r'ZZSEC(\d+)ZZ ', r'<span class="secno">\1</span>', out)
out = re.sub(r'<p>ZZBIB:([^:]*):([^:]*):ZZ</p>\s*<p>', lambda m: '<p class="bibitem" id="bib-%s"><span class="biblabel">[%s]</span> ' % (m.group(1), m.group(2)), out)
left = len(re.findall(r'ZZ(ITEM|BIB|SEC|RESUME|PROOF)', out))
head = '<h1 class="art-title">%s</h1>\n<p class="art-author">OpenAI</p>\n' % html.escape(re.sub(r'\s+', ' ', title))

# 5. items -> nodes of the atlas
s = open(os.path.join(HERE, '..', '..', 'atlas', 'data.js'), encoding='utf-8').read()
data = json.loads(s[s.index('=') + 1:].rstrip().rstrip(';'))
libs = data['meta']['libs']
idx = {(libs[n['l']], n['f'], n['n']): i for i, n in enumerate(data['nodes'])}
LIBNAME = {'OpenAI2026aer': 'OpenAI2026aer'}
amap, rev = {}, {}
# what each declaration formalises, and the assertions without a declaration (item_map.json)
IMAP = json.load(open(os.path.join(HERE, 'item_map.json'), encoding='utf-8'))
covers, missing = {}, {}
for num, lst in ITEMS.items():
    js = [idx[(mp.split('.')[0], mp.split('.', 1)[1], nm)] for mp, nm in lst if (mp.split('.')[0], mp.split('.', 1)[1], nm) in idx]
    # first the declaration carrying the notes on the item (notes/), then the one named after the item
    # (mk2_8_2 for 8.2), then the lemmas and theorems
    principal = IMAP.get(num, {}).get('principal')
    js.sort(key=lambda j: (not data['nodes'][j].get('notes'), data['nodes'][j]['n'] != principal, data['nodes'][j]['k'] != 'thm'))
    if js: amap[num] = js
    cov = {idx[(mp.split('.')[0], mp.split('.', 1)[1], nm)]: what for mp, nm, what in IMAP.get(num, {}).get('roots', [])
           if (mp.split('.')[0], mp.split('.', 1)[1], nm) in idx}
    if cov: covers[num] = cov
    if IMAP.get(num, {}).get('missing'): missing[num] = [m[:2] for m in IMAP[num]['missing']]
    for j in js: rev.setdefault(j, []).append(num)
with open(OUT, 'w', encoding='utf-8') as f:
    f.write('// aer.tex as HTML for the article view of the atlas; generated by tools/statement/article.py.\n')
    ENV = {x['num']: x['env'] for x in items}
    def plabel(pr):
        h = (NAME[ENV[pr['item']]] + ' ' if NAME[ENV[pr['item']]] else '') + pr['item']
        if pr['parts']: return 'Proof of ' + h + ' and '.join(pr['parts']) if len(pr['parts']) < 3 else 'Proof of ' + h + ', '.join(pr['parts'])
        if pr['title']:
            t = re.sub(r'[~{}]', ' ', pr['title']).replace('  ', ' ').strip()
            return t if h in t else t + ' (' + h + ')'
        return 'Proof of ' + h
    proofs = {pr['id']: dict(item=pr['item'], label=plabel(pr), parts=pr['parts']) for pr in PROOFS}
    f.write('window.ATLAS_ARTICLE = ' + json.dumps(dict(html=head + out, items=amap, nodeItems=rev, proofs=proofs, covers=covers, missing=missing, leqno='leqno' in open(os.path.join(SRC, 'preambule.tex')).read().split('\\documentclass[', 2)[-1].split(']')[0]), ensure_ascii=False) + ';\n')
# the formulas, for check_tex.js (README)
for kind in ('inline', 'display'):
    sn = [html.unescape(m.group(1)).strip() for m in re.finditer(r'<span class="math %s">(.*?)</span>' % kind, out, re.S)]
    sn = [re.sub(r'^\\[\(\[]|\\[\)\]]$', '', x) for x in sn]
    json.dump(sn, open(os.path.join(HERE, 'article-%s.json' % kind), 'w', encoding='utf-8'))
print('labelled equations whose number differs from aer.aux:', len(mismatch), mismatch[:8])
print('proofs marked', nproof, 'of', len(PROOFS))
print('items', len(re.findall(r'class="item ', out)), 'of', len(items), '; mapped to nodes', len(amap),
      '; markers left', left, '; pandoc warnings', len(warn), '; %.1f MB' % (os.path.getsize(OUT) / 1e6))
for w in warn[:15]: print('  ', w[:160])
