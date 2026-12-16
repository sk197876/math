#!/usr/bin/env python3
"""Check the explanations of the proofs of aer.tex, proofs/<id>.tex (the proof view of the atlas): the
header lines '%% proof: <id>' (an id of aer_proofs.json, also the file name) and '%% decls: Module :: name,
...' (declarations of the account), citation keys known to bib.py, \\ref{@name@} only to declarations of
the account, `code` names that are declarations of OpenAI2026aer or of the account, and every formula
rendered by KaTeX with the macros of the atlas. Usage: python3 check_proofs.py [proofs/ID.tex ...]"""
import os, re, sys, json, glob, subprocess, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)
files = [a for a in sys.argv[1:] if a.endswith('.tex')] or sorted(glob.glob('proofs/*.tex'))
keys = set()
for b in ['../../blueprint/blueprint.bib', os.path.join(os.environ.get('HOR_SRC', 'manuscript'), 'all-refs.bib'),
          '../../../DPGPR2026/blueprint/blueprint.bib', '../../../Kolasinski2026hsys/blueprint/blueprint.bib']:
    if os.path.exists(b): keys |= set(re.findall(r'^@\w+\s*\{\s*([^,\s]+)\s*,', open(b, encoding='utf-8', errors='replace').read(), flags=re.M))
cl = pickle.load(open('closure.pkl', 'rb'))
names, pairs = set(), set()
for key, v in cl['nodes'].items():
    for q in v['names']:
        names.add(q.split('.')[-1]); pairs.add((key[0], q.split('.')[-1]))
src = ''.join(open(f, encoding='utf-8').read() for f in glob.glob('../../theories/*.v'))
mk2 = set(re.findall(r"^\s*(?:Local\s+)?(?:Theorem|Lemma|Corollary|Proposition|Fact|Remark|Definition|Fixpoint|Record|Inductive|Let)\s+([A-Za-z_][\w']*)", src, flags=re.M))
ids = {p['id'] for p in json.load(open('aer_proofs.json'))}
bad = 0; snippets = []
def err(f, msg):
    global bad; bad += 1; print('%s: %s' % (f, msg))
for f in files:
    t = open(f, encoding='utf-8').read()
    if re.search(r'(?m)^TODO\s*$', t): err(f, 'unfinished TODO')
    mp = re.search(r'^%% proof: (\S+)\s*$', t, flags=re.M)
    md = re.search(r'^%% decls: *(.*)$', t, flags=re.M)
    if not mp: err(f, 'no line %% proof: <id>')
    elif mp.group(1) not in ids: err(f, 'no proof ' + mp.group(1) + ' in aer_proofs.json')
    elif os.path.basename(f) != mp.group(1) + '.tex': err(f, 'the file should be named ' + mp.group(1) + '.tex')
    if not md: err(f, 'no line %% decls: Module :: name, ...')
    else:
        for k in [k.strip() for k in md.group(1).split(',') if k.strip()]:
            m = re.fullmatch(r'(\S+) :: (\S+)', k)
            if not m or (m.group(1), m.group(2)) not in pairs: err(f, 'not a declaration of the account: ' + k)
    body = re.sub(r'^%%.*\n', '', t, flags=re.M)
    for e in set(re.findall(r'\\begin\{(\w+\*?)\}', body)) - {'displaymath', 'equation', 'gather'}: err(f, 'environment not converted by the atlas: ' + e)
    for c in ['\\label', '\\item', '\\[', '\\]', '$$', ':=', '\\mathfrak', '\\Big', '\\footnote', '\\textbf', '\\emph{', 'miniremark']:
        if c in body: err(f, 'not allowed: ' + c)
    for m in re.finditer(r'\\cite\s*\{', body): err(f, 'citation without an exact locator')
    for m in re.finditer(r'\\cite(?:\[[^\]]*\])?\{([^}]*)\}', body):
        for k in m.group(1).split(','):
            if k.strip() not in keys: err(f, 'unknown citation key ' + k.strip())
    for m in re.finditer(r'\\ref\{([^}]*)\}', body):
        r = m.group(1)
        if not (r.startswith('@') and r.endswith('@')): err(f, '\\ref only as \\ref{@name@}: ' + r)
        elif r.strip('@') not in names: err(f, '\\ref to a name not in the account (write `name`): ' + r)
    for m in re.finditer(r'(?<!\\)`([^`]*)`', body):
        c = m.group(1)
        if '$' in c: err(f, 'math inside `code`: ' + c)
        elif re.fullmatch(r"aer_[\w']+", c) and c not in mk2: err(f, 'no declaration of OpenAI2026aer named ' + c)
    for m in re.finditer(r'\\begin\{(displaymath|equation|gather)\}(.*?)\\end\{\1\}', body, flags=re.S):
        b = re.sub(r'\s*\\,\s*[.,;]\s*$', '', ' '.join(m.group(2).split()))
        snippets.append(('\\begin{gathered}%s\\end{gathered}' % b) if m.group(1) == 'gather' else b)
    rest = re.sub(r'\\begin\{(displaymath|equation|gather)\}.*?\\end\{\1\}', '', body, flags=re.S)
    for m in re.finditer(r'\$(?:[^$\\]|\\text\{(?:[^{}$]|\$[^$]*\$|\{[^{}]*\})*\}|\\.)*\$', rest):
        snippets.append(' '.join(m.group(0)[1:-1].split()))
# macros that KaTeX knows but LaTeX does not, unless macros.tex defines them (the PDF would fail)
_defined = set(re.findall(r'\\(?:re)?newcommand\*?\{?\\(\w+)', open('../../blueprint/macros.tex', encoding='utf-8').read()))
for _s in snippets:
    for _m in set(re.findall(r'\\(N|Z|Q|C|natnums|reals|Reals|Complex|Bbb|bold|Bbbk)(?![A-Za-z])', _s)) - _defined:
        err('formulas', 'macro of KaTeX only, undefined in LaTeX: \\' + _m + ' in ' + _s[:80])
out = os.path.join(HERE, 'proofs-snippets.json')
json.dump(snippets, open(out, 'w', encoding='utf-8'))
r = subprocess.run(['node', '../../../DPGPR2026/tools/atlas/check_tex.js', out, '../../atlas/macros-aer.js'], capture_output=True, text=True)
fails = [l for l in r.stdout.split('\n') if l.startswith('FAIL')]
for l in fails: print('KaTeX:', l[:200])
bad += len(fails)
print('%d files, %d formulas, %d problems' % (len(files), len(snippets), bad))
sys.exit(1 if bad else 0)
