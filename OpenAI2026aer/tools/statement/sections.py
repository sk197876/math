# Sections of the account of aer.tex and the assignment of source files to them. A file of OpenAI2026aer belongs
# to the section of the manuscript whose items it formalises (the roots of roots.py, else the first
# item number in its opening comment); a file of the Federer library to the
# chapter of Federer's book cited most often in its comments; other files to their subproject.
import re as _re, collections as _co, os as _os
SECTIONS = [
    ('intro', 'Introduction'),
    ('index', 'The items of the manuscript'),
    ('aer1', 'Section 1 of the manuscript: Introduction'),
    ('aer2', 'Section 2 of the manuscript: Local first variation and height estimates'),
    ('aer3', 'Section 3 of the manuscript: The signed-excess estimate'),
    ('aer4', 'Section 4 of the manuscript: Heat-potential contacts and separated configurations'),
    ('aer5', 'Section 5 of the manuscript: The outward envelope and the low-frequency barrier'),
    ('aer6', 'Section 6 of the manuscript: Witness scales and the signed estimate'),
    ('aer7', 'Section 7 of the manuscript: A center adapted to the multiplicity defects'),
    ('aer8', 'Section 8 of the manuscript: Inward comparison and the conclusion'),
    ('aer9', 'Section 9 of the manuscript: The round-sphere consequence'),
    ('Allard', 'Declarations of the subproject Allard1972'),
    ('CalderonZygmund1952', 'Declarations of the subproject CalderonZygmund1952'),
    ('Federer1959', 'Declarations of the subproject Federer1959'),
    ('HytonenKairema2012', 'Declarations of the subproject HytonenKairema2012'),
    ('KolasinskiMenne2017', 'Declarations of the subproject KolasinskiMenne2017'),
    ('Menne2010', 'Declarations of the subproject Menne2010'),
    ('Menne2012', 'Declarations of the subproject Menne2012'),
    ('Menne2013', 'Declarations of the subproject Menne2013'),
    ('MK2', 'Declarations of the subproject Kolasinski2026hor'),
    ('Simon1983', 'Declarations of the subproject Simon1983'),
    ('further', 'Declarations of further subprojects'),
    ('fed1', 'Federer library: chapter 1, Grassmann algebra'),
    ('fed2', 'Federer library: chapter 2, general measure theory'),
    ('fed3', 'Federer library: chapter 3, rectifiability'),
    ('fed4', 'Federer library: chapter 4, homological integration theory'),
    ('fed5', 'Federer library: chapter 5, applications to the calculus of variations'),
    ('external', 'Symbols of Rocq and MathComp'),
    ('tree', 'The dependency trees'),
]
_HERE = _os.environ['STATEMENT_DIR']
_REPO = _os.path.abspath(_os.path.join(_HERE, '..', '..', '..'))
_DIRS = {'OpenAI2026aer': 'OpenAI2026aer', 'Federer': 'Federer1969'}
def _src(mp):
    lib, name = mp.split('.', 1)
    return open(_os.path.join(_REPO, _DIRS[lib], 'theories', name.replace('.', '/') + '.v'), encoding='utf-8').read()
_cache = {}
_ROOTSEC = {}
_ns = {}
exec(open(_os.path.join(_HERE, 'roots.py'), encoding='utf-8').read(), _ns)
for _it, _lst in _ns['ITEMS'].items():
    for _mp, _nm in _lst:
        _ROOTSEC[_mp] = min(_ROOTSEC.get(_mp, 99), int(_it.split('.')[0]))
def section_of(mp):
    if mp in _cache: return _cache[mp]
    lib, name = mp.split('.', 1)
    if mp in _ROOTSEC:
        s = 'aer%d' % _ROOTSEC[mp]
    elif lib == 'OpenAI2026aer':
        _m = _re.search(r'(?:Theorem|Lemma|Proposition|Corollary|Remark)s? ([1-9])\.\d', _src(mp)[:400])
        s = 'aer' + (_m.group(1) if _m else '2')
    elif lib == 'Federer':
        t = _src(mp)
        ch = _re.findall(r'Federer(?: \(1969\),?)? ([1-5])\.\d+', t)
        s = 'fed' + (_co.Counter(ch).most_common(1)[0][0] if ch else '1')
    elif lib in dict(SECTIONS):
        s = lib
    else:
        s = 'further'
    _cache[mp] = s
    return s
