# Sections of the account of hor.tex and the assignment of source files to them. A file of MK2 belongs
# to the section of the manuscript whose items it formalises (the section numbers in the names
# mk2_<section>_<item> declared in it, else those it refers to); a file of the Federer library to the
# chapter of Federer's book cited most often in its comments; other files to their subproject.
import re as _re, collections as _co, os as _os
SECTIONS = [
    ('intro', 'Introduction'),
    ('index', 'The items of the manuscript and the cited results'),
    ('hor1', 'Section 1 of the manuscript: the main theorem'),
    ('hor2', 'Section 2 of the manuscript: notation'),
    ('hor3', 'Section 3 of the manuscript: reach of a graph'),
    ('hor4', 'Section 4 of the manuscript: height controls the tilt'),
    ('hor5', 'Section 5 of the manuscript: comparison of two different heights'),
    ('hor6', 'Section 6 of the manuscript: estimates for second order elliptic systems'),
    ('hor7', 'Section 7 of the manuscript: approximating functions'),
    ('hor8', 'Section 8 of the manuscript: estimates for the bad set'),
    ('hor9', 'Section 9 of the manuscript: the decay of the height'),
    ('hor10', 'Section 10 of the manuscript: rectifiability of every finite order'),
    ('Allard', 'Declarations of the subproject Allard1972'),
    ('Allard1976', 'Declarations of the subproject Allard1976'),
    ('Federer1959', 'Declarations of the subproject Federer1959'),
    ('Menne2009', 'Declarations of the subproject Menne2009'),
    ('Menne2010', 'Declarations of the subproject Menne2010'),
    ('Menne2012', 'Declarations of the subproject Menne2012'),
    ('Menne2013', 'Declarations of the subproject Menne2013'),
    ('Santilli2019d', 'Declarations of the subproject Santilli2019d'),
    ('KolasinskiMenne2017', 'Declarations of the subproject KolasinskiMenne2017'),
    ('Kolasinski2017', 'Declarations of the subproject Kolasinski2017'),
    ('Simon1983', 'Declarations of the subproject Simon1983'),
    ('Simon1997', 'Declarations of the subproject Simon1997'),
    ('GT2001', 'Declarations of the subproject GT2001'),
    ('Giusti2003', 'Declarations of the subproject Giusti2003'),
    ('Carmo1992', 'Declarations of the subproject Carmo1992'),
    ('Isakov1987', 'Declarations of the subproject Isakov1987'),
    ('Whitney1934', 'Declarations of the subproject Whitney1934'),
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
_DIRS = {'MK2': 'Kolasinski2026hor', 'Federer': 'Federer1969'}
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
        s = 'hor%d' % _ROOTSEC[mp]
    elif lib == 'MK2':
        t = _src(mp)
        decl = _re.findall(r'^\s*(?:Theorem|Lemma|Corollary|Definition|Fact|Record|Remark)\s+mk2_(\d+)_', t, _re.M)
        refs = decl or _re.findall(r'\bmk2_(\d+)_', t)
        s = 'hor' + (_co.Counter(refs).most_common(1)[0][0] if refs else '2')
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
