#!/usr/bin/env python3
"""Write the generated section texts of the account: sec_index.tex (the items of hor.tex and the cited
results with their declarations, from roots.py, hor_items.json and hor_cites.json) and the opening
miniremark of every section of declarations. sec_intro.tex, sec_tree.tex and sec_external.tex are
written by hand."""
import os, json, re, collections
HERE = os.path.dirname(os.path.abspath(__file__))
os.environ['STATEMENT_DIR'] = HERE
exec(open(os.path.join(HERE, 'roots.py')).read())
exec(open(os.path.join(HERE, 'sections.py')).read())
items = [x for x in json.load(open(os.path.join(HERE, 'hor_items.json'))) if x['env'] != 'miniremark']
cites = json.load(open(os.path.join(HERE, 'hor_cites.json')))
KIND = dict(theorem='Theorem', lemma='Lemma', corollary='Corollary', definition='Definition', remark='Remark',
            example='Example', proposition='Proposition')
def refs(lst):
    return ', '.join(r'\ref{@%s@}' % nm for _mp, nm in lst)
out = [r'''\begin{miniremark}
    The first table lists the numbered items of~\cite{Kolasinski2026hor} other than miniremarks, with
    the numbers of the declarations of this account which formalise them; the second lists the results
    which~\cite{Kolasinski2026hor} cites in sections 3--10, with the numbers of the declarations of the
    cited work to which the code of the subproject Kolasinski2026hor refers. Both lists are provisional:
    they were computed from the names of the declarations and from the \rc{.glob} files, and they are to
    be checked against the text when the explanations are written. An~empty entry means that no
    declaration has been identified yet.
\end{miniremark}

{\small\begin{longtable}{@{}p{0.08\textwidth}p{0.14\textwidth}p{0.72\textwidth}@{}}
\textit{Item} & \textit{Kind} & \textit{Declarations} \\[2pt]
\endhead''']
for x in items:
    out.append(r'%s & %s & %s \\' % (x['num'], KIND.get(x['env'], x['env']), refs(ITEMS.get(x['num'], []))))
out.append(r'\end{longtable}}')
out.append(r'''
{\small\begin{longtable}{@{}p{0.36\textwidth}p{0.18\textwidth}p{0.40\textwidth}@{}}
\textit{Citation} & \textit{Items citing it} & \textit{Declarations} \\[2pt]
\endhead''')
by = collections.OrderedDict()
for c in cites:
    if c['item'] == 'intro': continue
    k = '%s %s' % (c['key'], c['loc'])
    by.setdefault(k, set()).add(c['item'].split()[0])
def nkey(s): return tuple(int(t) for t in s.split('.'))
for k, its in sorted(by.items(), key=lambda kv: kv[0].lower()):
    key, loc = k.split(' ', 1)
    hit = []
    for ck, v in CITED.items():
        cw, cl = ck.split(' ', 1)
        if cw == key and re.search(r'(?<![\d.])%s(?![\d.(])' % re.escape(cl.split('(')[0]), loc) and (('(' not in cl) or cl[cl.index('('):] in loc.replace(' ', '')):
            hit += [r for r in v if r not in hit]
    cite = r'\cite[%s]{%s}' % (loc, key) if loc else r'\cite{%s}' % key
    out.append(r'%s & %s & %s \\' % (cite, ', '.join(sorted(its, key=nkey)), refs(hit)))
out.append(r'\end{longtable}}')
open(os.path.join(HERE, 'sec_index.tex'), 'w', encoding='utf-8').write('\n'.join(out) + '\n')

# opening miniremarks of the sections of declarations
bysec = collections.defaultdict(list)
for x in items:
    for mp, nm in ITEMS.get(x['num'], []):
        bysec[section_of(mp)].append(x['num'])
TEXT = {
 'fed': 'This section lists the declarations of the Federer library to which the statements and definitions above refer, '
        'directly or through other declarations, and whose source files cite chapter~%s of~\\cite{Federer1969} most often.',
 'lib': 'This section lists the declarations of the subproject %s to which the statements and definitions of this account '
        'refer, directly or through other declarations, among them the results of the cited work which the second table '
        'of section~\\ref{sec:index} names.',
}
for sid, title in SECTIONS:
    if sid in ('intro', 'index', 'external', 'tree'): continue
    if sid.startswith('hor'):
        k = sid[3:]
        its = sorted(set(bysec.get(sid, [])), key=nkey)
        t = ('This section lists the declarations of the subproject Kolasinski2026hor whose source files formalise items of '
             'section~%s of~\\cite{Kolasinski2026hor}' % k)
        t += (', namely %s, together with the definitions of the subproject to which they refer.' % ', '.join(its)) if its else \
             ', or define notions used by such items.'
    elif sid.startswith('fed'):
        t = TEXT['fed'] % sid[3:]
    elif sid == 'further':
        t = 'This section lists the declarations of further subprojects to which the declarations of this account refer.'
    else:
        t = TEXT['lib'] % sid
    open(os.path.join(HERE, 'sec_%s.tex' % sid), 'w', encoding='utf-8').write('\\begin{miniremark}\n    %s\n\\end{miniremark}\n' % t)
print('written')

# regions of the atlas for Kolasinski2026hor: one \section per section of the manuscript, naming its files
import pickle
_d = pickle.load(open(os.path.join(HERE, 'closure.pkl'), 'rb'))
_files = collections.defaultdict(set)
for _n in _d['nodes']:
    if _n[0].startswith('MK2.'): _files[section_of(_n[0])].add(_n[0].split('.', 1)[1])
with open(os.path.join(HERE, 'regions.tex'), 'w', encoding='utf-8') as _f:
    _f.write('% Generated by secs.py: the regions of the atlas for the files of Kolasinski2026hor.\n')
    for sid, title in SECTIONS:
        if sid in _files:
            _f.write('\\section{%s}\n%s\n\n' % (title, ' '.join('\\file{%s.v}' % x for x in sorted(_files[sid]))))
