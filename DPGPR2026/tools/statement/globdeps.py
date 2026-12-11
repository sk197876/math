#!/usr/bin/env python3
"""Source-level dependency closure of a Rocq statement, from .glob files."""
import os, re, sys, json, bisect, hashlib, collections

# The account: the folder STATEMENT_DIR (by default the folder of this file) and its project.py.
TOOLS = os.path.dirname(os.path.abspath(__file__))
PROJ = os.path.abspath(os.environ.get('STATEMENT_DIR', TOOLS))
PROJECT = {}
exec(open(os.path.join(PROJ, 'project.py'), encoding='utf-8').read(), PROJECT)
# Directories of the .glob files: the build trees, or ATLAS_GLOB_<LIB>.
BUILD_ROOT = os.path.abspath(os.environ.get('BUILD_ROOT', os.path.join(TOOLS, '..', '..', '..', '_build')))
ROOTS = {lib: os.environ.get('ATLAS_GLOB_' + lib.upper(), os.path.join(BUILD_ROOT, gl)) for lib, (_d, gl) in PROJECT['LIBS'].items()}
# Sources: the folders of the repository (the .v links of the build trees may be stale).
REPO = os.path.abspath(os.path.join(TOOLS, '..', '..', '..'))
SOURCES = {lib: os.path.join(REPO, d, 'theories') for lib, (d, _gl) in PROJECT['LIBS'].items()}
LIBDIR = {lib: d for lib, (d, _gl) in PROJECT['LIBS'].items()}
DEFKINDS = {'def', 'prf', 'thm', 'rec', 'ind', 'constr', 'proj', 'ax', 'var', 'abbrev', 'not',
            'inst', 'coe', 'scheme', 'mod', 'modtype', 'sec', 'class', 'meth', 'defax', 'prfax',
            'syndef', 'ex', 'subclass', 'canonstruc', 'coind', 'lem'}

class Mod:
    def __init__(self, modpath):
        self.modpath = modpath
        lib, name = modpath.split('.', 1)
        base = os.path.join(ROOTS[lib], name.replace('.', '/'))
        self.vpath = os.path.join(SOURCES[lib], name.replace('.', '/')) + '.v'
        self.src = open(self.vpath, 'rb').read()
        with open(base + '.glob', 'rb') as f:
            digest = f.readline().split()
        if len(digest) != 2 or digest[1].decode() != hashlib.md5(self.src).hexdigest():
            raise RuntimeError('%s: %s differs from the text compiled into %s.glob'
                               % (modpath, self.vpath, base))
        self.defs = []   # (kind, s, e, secpath, name)
        self.refs = []   # (s, e, modpath, secpath, name, kind)
        for line in open(base + '.glob', encoding='utf-8', errors='replace'):
            line = line.rstrip('\n')
            if line.startswith('R'):
                m = re.match(r'R(\d+):(\d+) (\S+) (\S+) (.*) (\S+)$', line)
                if not m:
                    continue
                s, e, mp, sp, nm, kd = m.groups()
                self.refs.append((int(s), int(e), mp, sp, nm, kd))
            else:
                # Rocq writes two spaces after the kind of a Context binder: "var  1175:1175 Sec T"
                m = re.match(r'(\w+) +(\d+):(\d+) (\S+) (.*)$', line)
                if m and m.group(1) != 'binder':
                    kd, s, e, sp, nm = m.groups()
                    self.defs.append((kd, int(s), int(e), sp, nm))
        self.refs.sort()
        self.refstarts = [r[0] for r in self.refs]
        self._split()

    def _split(self):
        """Sentences: list of (start, end) byte offsets; start skips comments/blank."""
        b = self.src
        n = len(b)
        i = 0
        sents = []
        start = None
        depth = 0
        instr = False
        comments = []  # (s,e) top-level comments
        cstart = None
        while i < n:
            c = b[i:i+1]
            if instr:
                if c == b'"':
                    instr = False
                i += 1
                continue
            if depth > 0:
                if b[i:i+2] == b'(*':
                    depth += 1; i += 2; continue
                if b[i:i+2] == b'*)':
                    depth -= 1; i += 2
                    if depth == 0 and cstart is not None:
                        comments.append((cstart, i)); cstart = None
                    continue
                if c == b'"':
                    # strings inside comments
                    j = b.find(b'"', i + 1)
                    i = n if j < 0 else j + 1
                    continue
                i += 1
                continue
            if b[i:i+2] == b'(*':
                depth = 1
                if start is None:
                    cstart = i
                i += 2
                continue
            if c == b'"':
                if start is None:
                    start = i
                instr = True; i += 1; continue
            if c.isspace():
                i += 1; continue
            if start is None:
                start = i
            if c == b'.' and (i + 1 >= n or b[i+1:i+2].isspace()) and b[i-1:i] != b'.':
                sents.append((start, i + 1))
                start = None
            i += 1
        self.sents = sents
        self.sentstarts = [s for s, _ in sents]
        self.comments = comments

    def sentence_at(self, off):
        k = bisect.bisect_right(self.sentstarts, off) - 1
        if k < 0:
            return None
        s, e = self.sents[k]
        if off >= e:
            return None
        return k

    def text(self, k):
        s, e = self.sents[k]
        return self.src[s:e].decode('utf-8')

    def doc(self, k):
        """Comment immediately preceding sentence k."""
        s, _ = self.sents[k]
        prev_end = self.sents[k-1][1] if k > 0 else 0
        cs = [c for c in self.comments if prev_end <= c[0] and c[1] <= s]
        return '\n'.join(self.src[a:b].decode('utf-8') for a, b in cs)

    def refs_in(self, s, e):
        lo = bisect.bisect_left(self.refstarts, s)
        hi = bisect.bisect_left(self.refstarts, e)
        return self.refs[lo:hi]

_mods = {}
def mod(mp):
    if mp not in _mods:
        _mods[mp] = Mod(mp)
    return _mods[mp]

def internal(mp):
    return mp.split('.', 1)[0] in ROOTS

def find_def(mp, sp, nm, kd):
    """Return (kind, s, e, secpath, name) of the definition referred to, or None."""
    m = mod(mp)
    if kd == 'var':
        if ':' in nm:
            return None
        parts = nm.split('.')
        cands = [d for d in m.defs if d[0] == 'var' and d[4] == parts[-1]
                 and (d[3] + '.' + d[4]).endswith(nm)]
        return cands  # may be several (same name in several sections): resolved by caller
    cands = [d for d in m.defs if d[4] == nm and d[0] not in ('var', 'sec', 'binder')]
    if sp != '<>':
        c2 = [d for d in cands if d[3] == sp or d[3].endswith('.' + sp)]
        if c2:
            cands = c2
    else:
        pass
    return cands
