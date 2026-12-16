#!/usr/bin/env python3
"""Run a tool of ../../../DPGPR2026/tools/statement on the account of this folder:

python3 tool.py closure            the tree of the items of hor.tex from the .glob files (closure.pkl)
python3 tool.py compare            check it against the kernel references of probe.out
python3 tool.py gen OUT.tex        the LaTeX account
python3 tool.py items ...          explanations by lines (skeleton, convert, convert-ctx, check)
python3 tool.py dump SECTION       the declarations of a section, for reading
python3 tool.py atlas              the atlas ../../atlas/data.js (DPGPR2026/tools/atlas/build.py)
"""
import os, sys, runpy
HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'DPGPR2026', 'tools', 'statement'))
if len(sys.argv) < 2 or sys.argv[1] not in ('closure', 'compare', 'gen', 'items', 'dump', 'atlas'):
    sys.exit(__doc__)
os.environ['STATEMENT_DIR'] = HERE
sys.path.insert(0, TOOLS)
script = (os.path.join(TOOLS, '..', 'atlas', 'build.py') if sys.argv[1] == 'atlas'
          else os.path.join(TOOLS, sys.argv[1] + '.py'))
sys.argv = [script] + sys.argv[2:]
runpy.run_path(script, run_name='__main__')
