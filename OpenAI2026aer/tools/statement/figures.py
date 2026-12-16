#!/usr/bin/env python3
"""Render the TikZ figures of aer.tex (figures/*.tex in the compile directory SRC of article.py) to
../../atlas/figures/<name>.png for the article view: each picture is compiled alone, with the preamble
of the manuscript, by pdflatex in the class standalone, and converted by pdftoppm."""
import os, re, subprocess, glob
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.abspath(os.environ.get('AER_PAPER', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'paper')))
OUT = os.path.join(HERE, '..', '..', 'atlas', 'figures')
os.makedirs(OUT, exist_ok=True)
pre = open(os.path.join(SRC, 'preambule.tex'), encoding='utf-8').read()
pre = pre.replace('\\documentclass[11pt]{article}', '\\documentclass[border=6pt]{standalone}')
pre = re.sub(r'\\usepackage(\[[^]]*\])?\{geometry\}\n', '', pre)
for f in sorted(glob.glob(os.path.join(SRC, 'figures', '*.tex'))):
    name = os.path.basename(f)[:-4]
    t = open(f, encoding='utf-8').read()
    pic = t[t.index('\\begin{tikzpicture}'):t.index('\\end{tikzpicture}') + len('\\end{tikzpicture}')]
    job = 'figure-' + name
    open(os.path.join(SRC, job + '.tex'), 'w', encoding='utf-8').write(pre + '\\begin{document}\n' + pic + '\n\\end{document}\n')
    r = subprocess.run(['pdflatex', '-interaction=batchmode', '-halt-on-error', job + '.tex'], cwd=SRC, capture_output=True, text=True)
    if r.returncode: raise SystemExit('pdflatex failed for %s; see %s/%s.log' % (name, SRC, job))
    subprocess.run(['pdftoppm', '-png', '-r', '200', '-singlefile', job + '.pdf', os.path.join(os.path.abspath(OUT), name)], cwd=SRC, check=True)
    print(name, os.path.getsize(os.path.join(OUT, name + '.png')), 'bytes')
