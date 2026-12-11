#!/usr/bin/env python3
"""dump.py SECTION [first [last]] : print keys, doc comments and code of the items of a section"""
import sys
args = sys.argv[1:]
import os
HERE_ = os.path.dirname(os.path.abspath(__file__))
sys.argv = ['gen', '--lib']
__file__ = os.path.join(HERE_, 'gen.py')
exec(open(__file__).read())
nodoc = '--nodoc' in args
args = [a for a in args if a != '--nodoc']
sid = args[0]
fl = sec_files[sid]
lo = int(args[1]) if len(args) > 1 else 0
hi = int(args[2]) if len(args) > 2 else len(fl)
import re
def clean(t):
    return re.sub(r'\n\s*\n', '\n', t)
for i, f in enumerate(fl):
    if not (lo <= i < hi): continue
    m = g.mod(f)
    its = sorted(files[f], key=node_start)
    ctxs = set()
    for n in its: ctxs.update(ctx_closure(n))
    print('=' * 20, i, f)
    seq = sorted([(node_start(n), 'item', n) for n in its] + [(node_start(c), 'ctx', c) for c in ctxs])
    for off, kind, n in seq:
        v = nodes[n]
        if kind == 'ctx':
            print('  | ' + ' '.join(v['text'].split()))
            continue
        nm = primary_name(n)
        key = '%s :: %s' % (f, nm if nm != 'HB.instance' else 'HB.instance@%d' % line_of(n))
        print('@@ ' + key + '   [' + label[n] + ', depth %d]' % depth[n])
        if nodoc:
            b = bytearray(v['text'].encode())
            for cs, ce in comment_spans(bytes(b)):
                for i in range(cs, ce):
                    if b[i] != 10: b[i] = 32
            t = '\n'.join(l.rstrip() for l in bytes(b).decode('utf-8','replace').split('\n') if l.strip())
            print(t)
        else:
            if v['doc'] and v['kind'] != 'sig': print(' '.join(v['doc'].split()))
            print(v['text'])
        print()
