#!/usr/bin/env python3
"""Check notes/*.tex (or the files given): the header lines '%% key: Module :: name' and
'%% item: Kind N.M', three miniremarks, only the LaTeX that the atlas converts (inline math, the
environments displaymath, equation and gather, \\cite, \\ref{@name@}, `code`, \\rc{...}), citation keys
known to bib.py, a key and \\ref targets that are declarations of the account (closure.pkl), and
every formula rendered by KaTeX with the macros of the atlas. `tool.py gen` checks the rest."""
import os, re, sys, json, glob, subprocess, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)
files = [a for a in sys.argv[1:] if a.endswith('.tex')] or sorted(glob.glob('notes/*.tex'))
# citation keys: those bib.py can take
keys = set()
for b in ['../../blueprint/blueprint.bib', os.path.join(os.environ.get('HOR_SRC', 'manuscript'), 'all-refs.bib'),
          '../../../DPGPR2026/blueprint/blueprint.bib', '../../../Kolasinski2026hsys/blueprint/blueprint.bib']:
    if os.path.exists(b): keys |= set(re.findall(r'^@\w+\s*\{\s*([^,\s]+)\s*,', open(b, encoding='utf-8', errors='replace').read(), flags=re.M))
# names of the declarations of the account
cl = pickle.load(open('closure.pkl', 'rb'))
names, pairs = set(), set()
for key, v in cl['nodes'].items():
    mod = key[0]
    for q in v['names']:
        names.add(q.split('.')[-1]); pairs.add((mod, q.split('.')[-1]))
items = {x['num'] for x in json.load(open('hor_items.json'))}
ENVS = {'miniremark', 'displaymath', 'equation', 'gather'}
bad = 0; snippets = []
def err(f, msg):
    global bad; bad += 1; print('%s: %s' % (f, msg))
for f in files:
    t = open(f, encoding='utf-8').read()
    mk = re.search(r'^%% key: (\S+) :: (\S+)\s*$', t, flags=re.M)
    mi = re.search(r'^%% item: (Theorem|Lemma|Corollary|Definition|Remark|Example|Proposition|Paragraph) (\d+\.\d+)\s*$', t, flags=re.M)
    if not mk: err(f, 'no line %% key: Module :: name')
    elif (mk.group(1), mk.group(2)) not in pairs: err(f, 'the key names no declaration of the account: ' + mk.group(1) + ' :: ' + mk.group(2))
    if not mi: err(f, 'no line %% item: Kind N.M')
    elif mi.group(2) not in items: err(f, 'no item ' + mi.group(2) + ' in hor.tex')
    elif os.path.basename(f) != mi.group(2) + '.tex': err(f, 'the file should be named ' + mi.group(2) + '.tex')
    blocks = re.findall(r'\\begin\{miniremark\}(.*?)\\end\{miniremark\}', t, flags=re.S)
    if len(blocks) != 3: err(f, '%d miniremarks, not 3' % len(blocks))
    for e in set(re.findall(r'\\begin\{(\w+\*?)\}', t)) - ENVS: err(f, 'environment not converted by the atlas: ' + e)
    for c in ['\\label', '\\item', '\\[', '\\]', '$$', ':=', '\\mathfrak', '\\Big', '\\footnote', '\\textbf', '\\emph{']:
        if c in t: err(f, 'not allowed: ' + c)
    for m in re.finditer(r'\\cite(?:\[[^\]]*\])?\{([^}]*)\}', t):
        for k in m.group(1).split(','):
            if k.strip() not in keys: err(f, 'unknown citation key ' + k.strip())
    for m in re.finditer(r'\\ref\{([^}]*)\}', t):
        r = m.group(1)
        if not (r.startswith('@') and r.endswith('@')): err(f, '\\ref only as \\ref{@name@}: ' + r)
        elif r.strip('@') not in names: err(f, '\\ref to a name not in the account: ' + r)
    for m in re.finditer(r'(?<!\\)`([^`]*)`', t):
        if '$' in m.group(1): err(f, 'math inside `code`: ' + m.group(1))
    for b in blocks:
        for m in re.finditer(r'\\begin\{(displaymath|equation|gather)\}(.*?)\\end\{\1\}', b, flags=re.S):
            body = ' '.join(m.group(2).split())
            body = re.sub(r'\s*\\,\s*[.,;]\s*$', '', body)
            snippets.append(('\\begin{gathered}%s\\end{gathered}' % body) if m.group(1) == 'gather' else body)
        rest = re.sub(r'\\begin\{(displaymath|equation|gather)\}.*?\\end\{\1\}', '', b, flags=re.S)
        for m in re.finditer(r'\$(?:[^$\\]|\\text\{(?:[^{}$]|\$[^$]*\$|\{[^{}]*\})*\}|\\.)*\$', rest):
            snippets.append(' '.join(m.group(0)[1:-1].split()))
# macros that KaTeX knows but LaTeX does not, unless macros.tex defines them (the PDF would fail)
_defined = set(re.findall(r'\\(?:re)?newcommand\*?\{?\\(\w+)', open('../../blueprint/macros.tex', encoding='utf-8').read()))
for _s in snippets:
    for _m in set(re.findall(r'\\(N|Z|Q|C|natnums|reals|Reals|Complex|Bbb|bold|Bbbk)(?![A-Za-z])', _s)) - _defined:
        err('formulas', 'macro of KaTeX only, undefined in LaTeX: \\' + _m + ' in ' + _s[:80])
out = os.path.join(HERE, 'notes-snippets.json')
json.dump(snippets, open(out, 'w', encoding='utf-8'))
r = subprocess.run(['node', '../../../DPGPR2026/tools/atlas/check_tex.js', out, '../../atlas/macros-hor.js'],
                   capture_output=True, text=True)
fails = [l for l in r.stdout.split('\n') if l.startswith('FAIL') or 'KaTeX' in l]
for l in fails: print('KaTeX:', l[:200])
bad += sum(1 for l in fails if l.startswith('FAIL'))
print('%d files, %d formulas, %d problems' % (len(files), len(snippets), bad))
sys.exit(1 if bad else 0)
