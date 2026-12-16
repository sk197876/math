#!/usr/bin/env python3
"""Dependency data of the manuscript and of the blueprint.

Reads the TeX sources of the manuscript and the parts of the blueprint, records
which numbered item refers to which, and writes

    docs/dependencies.md    diagrams (Mermaid) and tables
    docs/manuscript.dot     the graph of the manuscript (Graphviz)
    docs/blueprint.dot      the graph of the parts of the blueprint (Graphviz)

A reference is counted when a label owned by an item occurs in the statement or
in a proof of another item.  The data are citations in the sources, not a
verified logical dependency: an item may use another without naming it, and a
reference in a remark is not a use.  Run from the folder OpenAI2026aer:

    python3 tools/depgraph.py MATH

where MATH is a checkout of the repository openai/math, after compiling the
blueprint in the folder named by AER_WORK (default _build/OpenAI2026aer-work
at the root of the repository).
"""
import collections
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SOURCE_REPO = (sys.argv[1] if len(sys.argv) == 2 else
               os.environ['OPENAI_MATH'])
MANUSCRIPT = os.path.normpath(os.path.join(
    SOURCE_REPO, 'preprints',
    'Almost-everywhere-regularity-of-stationary-integral-varifolds-'
    'September-23-2026', 'build'))
BLUEPRINT = os.path.join(HERE, 'blueprint')
WORK = os.environ.get('AER_WORK', os.path.join(HERE, '..', '_build', 'OpenAI2026aer-work'))
DOCS = os.path.join(WORK, 'docs')

STATEMENTS = {'theorem', 'lemma', 'proposition', 'corollary', 'claim',
              'definition', 'remark', 'miniremark', 'example', 'conjecture'}
# Environments whose references are comments and not uses.
COMMENTS = {'remark', 'miniremark', 'example'}

RE_BEGIN = re.compile(r'\\begin\{([a-z*]+)\}(\[.*)?')
RE_END = re.compile(r'\\end\{([a-z*]+)\}')
RE_LABEL = re.compile(r'\\label\{([^}]*)\}')
RE_REF = re.compile(r'\\(?:[Cc]ref|ref|eqref|autoref)\{([^}]*)\}')
RE_SECTION = re.compile(r'\\section\*?\{(.*)')
RE_INPUT = re.compile(r'\\(?:input|inputpart)\{([^}]*)\}')


class Item:
    def __init__(self, kind, source, line, part):
        self.kind = kind
        self.source = source
        self.line = line
        self.part = part
        self.label = None
        self.number = None
        self.title = ''
        self.uses = collections.OrderedDict()      # label -> place
        self.comments = collections.OrderedDict()  # references in remarks


def strip_comment(line):
    return re.sub(r'(?<!\\)%.*', '', line)


def parse(files, counted, preceding_sections=0):
    """Parse TeX files; return (items, owner of every label, section labels).

    counted: environments which advance the common counter of items.
    """
    items = []
    owner = {}
    sections = []        # (number, title, label, part)
    section = preceding_sections
    count = 0
    current = None       # item whose statement is open
    last = None          # target of a following proof
    proof = None         # a proof may continue in the next input file
    pending_section = None
    depth = 0
    for path in files:
        part = os.path.basename(path)
        with open(path, encoding='utf-8') as handle:
            lines = handle.readlines()
        for number, raw in enumerate(lines, 1):
            line = strip_comment(raw)
            found = RE_SECTION.search(line)
            if found and '\\section*' not in line:
                section += 1
                count = 0
                last = None
                pending_section = [section, found.group(1).split('}')[0],
                                   None, part]
                sections.append(pending_section)
            for found in RE_BEGIN.finditer(line):
                env = found.group(1)
                if env in STATEMENTS and current is None and proof is None:
                    current = Item(env, path, number, part)
                    if env in counted:
                        count += 1
                        current.number = '%d.%d' % (section, count)
                    option = found.group(2) or ''
                    if option.startswith('['):
                        current.title = option[1:].rsplit(']', 1)[0]
                    items.append(current)
                elif env == 'proof' and proof is None:
                    target = last
                    option = found.group(2) or ''
                    cited = RE_REF.search(option)
                    if cited:
                        name = cited.group(1).split(',')[0].strip()
                        if name in owner and isinstance(owner[name], Item):
                            target = owner[name]
                    proof = target
                    depth = 1
                elif env == 'proof':
                    depth += 1
            for found in RE_LABEL.finditer(line):
                name = found.group(1)
                holder = current or proof
                if holder is not None:
                    if current is not None and current.label is None:
                        current.label = name
                    owner[name] = holder
                else:
                    if pending_section is not None \
                            and pending_section[2] is None \
                            and name.startswith('sec'):
                        pending_section[2] = name
                    owner[name] = ('text', section, part)
            for found in RE_REF.finditer(line):
                holder = current or proof
                if holder is None:
                    continue
                for name in found.group(1).split(','):
                    name = name.strip()
                    place = '%s:%d' % (part, number)
                    if current is not None and current.kind in COMMENTS:
                        holder.comments.setdefault(name, place)
                    else:
                        holder.uses.setdefault(name, place)
            for found in RE_END.finditer(line):
                env = found.group(1)
                if current is not None and env == current.kind:
                    last = current
                    current = None
                elif env == 'proof' and proof is not None:
                    depth -= 1
                    if depth == 0:
                        proof = None
    return items, owner, sections


def read_numbers(aux):
    numbers = {}
    if not os.path.exists(aux):
        return numbers
    pattern = re.compile(r'\\newlabel\{([^}]*)\}\{\{([^}]*)\}')
    with open(aux, encoding='utf-8', errors='replace') as handle:
        for line in handle:
            found = pattern.match(line)
            if found:
                numbers[found.group(1)] = found.group(2)
    return numbers


def name_of(item):
    return item.number or item.label or '%s:%d' % (item.part, item.line)


def edges_of(items, owner):
    """Return (item -> ordered set of items, item -> text sections, unknown)."""
    uses = collections.OrderedDict()
    text = collections.OrderedDict()
    unknown = collections.OrderedDict()
    for item in items:
        uses[item] = collections.OrderedDict()
        text[item] = collections.OrderedDict()
        for name, place in item.uses.items():
            target = owner.get(name)
            if target is None:
                unknown.setdefault(name, []).append(place)
            elif isinstance(target, Item):
                if target is not item:
                    uses[item].setdefault(target, place)
            else:
                text[item].setdefault(target, place)
    return uses, text, unknown


def components(nodes, uses):
    """Strongly connected components with more than one member (Tarjan)."""
    index = {}
    low = {}
    stack = []
    on_stack = set()
    result = []
    counter = [0]

    def visit(node):
        index[node] = low[node] = counter[0]
        counter[0] += 1
        stack.append(node)
        on_stack.add(node)
        for target in uses[node]:
            if target not in uses or not target.number:
                continue
            if target not in index:
                visit(target)
                low[node] = min(low[node], low[target])
            elif target in on_stack:
                low[node] = min(low[node], index[target])
        if low[node] == index[node]:
            group = []
            while True:
                member = stack.pop()
                on_stack.discard(member)
                group.append(member)
                if member is node:
                    break
            if len(group) > 1:
                result.append(sorted(group, key=lambda item: [
                    int(x) for x in item.number.split('.')]))

    for node in nodes:
        if node not in index:
            visit(node)
    return result


def clean(title):
    title = re.sub(r'\\cite\[([^\]]*)\]\{[^}]*\}', r'\1', title)
    title = re.sub(r'\\[A-Za-z]+', '', title)
    return re.sub(r'[{}~$]', ' ', title).strip()


def mermaid_id(text):
    return 'n' + re.sub(r'[^A-Za-z0-9]', '_', text)


def manuscript():
    order = []
    with open(os.path.join(MANUSCRIPT, 'paper.tex'), encoding='utf-8') as handle:
        for line in handle:
            found = RE_INPUT.search(strip_comment(line))
            if found and found.group(1).startswith('sections/'):
                order.append(os.path.join(MANUSCRIPT, found.group(1) + '.tex'))
    counted = STATEMENTS - {'miniremark'}
    return parse(order, counted), order


def blueprint():
    order = []
    with open(os.path.join(BLUEPRINT, 'aer_blueprint.tex'),
              encoding='utf-8') as handle:
        for line in handle:
            found = RE_INPUT.search(strip_comment(line))
            if found and found.group(1).endswith('.tex') \
                    and '#' not in found.group(1):
                order.append(found.group(1))
    present = [os.path.join(BLUEPRINT, name) for name in order
               if os.path.exists(os.path.join(BLUEPRINT, name))
               and name not in ('preambule.tex', 'macros.tex',
                                'aer_header.tex')]
    missing = [name for name in order
               if not os.path.exists(os.path.join(BLUEPRINT, name))]
    return parse(present, STATEMENTS, preceding_sections=1), present, missing


def main():
    os.makedirs(DOCS, exist_ok=True)
    out = []
    out.append('# Dependencies')
    out.append('')
    out.append('Generated by `tools/depgraph.py`; do not edit. The data are the')
    out.append('references between numbered items in the TeX sources: an item')
    out.append('*uses* another when a label of the second occurs in the statement')
    out.append('or in a proof of the first. References in remarks are not counted.')
    out.append('The tables are an aid for planning and not a verified account of')
    out.append('the logical dependencies; an item may use another without naming it.')
    out.append('')

    # The manuscript.
    (items, owner, sections), files = manuscript()
    uses, text, unknown = edges_of(items, owner)
    main_items = [item for item in items if item.number]
    out.append('## 1. The manuscript')
    out.append('')
    out.append('Items of the manuscript by their numbers; an arrow `A --> B`')
    out.append('means that the statement or the proof of `A` refers to `B`.')
    out.append('')
    out.append('```mermaid')
    out.append('flowchart BT')
    by_section = collections.OrderedDict()
    for item in main_items:
        by_section.setdefault(item.number.split('.')[0], []).append(item)
    titles = {str(entry[0]): entry[1] for entry in sections}
    for number, group in by_section.items():
        out.append('  subgraph S%s["section %s: %s"]' % (
            number, number, clean(titles.get(number, ''))))
        for item in group:
            out.append('    %s["%s"]' % (mermaid_id(item.number), item.number))
        out.append('  end')
    for item in main_items:
        for target in uses[item]:
            if target.number:
                out.append('  %s --> %s' % (mermaid_id(item.number),
                                            mermaid_id(target.number)))
    out.append('```')
    out.append('')
    out.append('| Item | Label | Title | Source | Uses (items) | Uses (running text of section) |')
    out.append('| --- | --- | --- | --- | --- | --- |')
    for item in main_items:
        out.append('| %s | `%s` | %s | `%s:%d` | %s | %s |' % (
            item.number, item.label or '', clean(item.title),
            item.part, item.line,
            ', '.join(sorted({name_of(target) for target in uses[item]},
                             key=lambda s: [int(x) for x in s.split('.')]
                             if re.fullmatch(r'[\d.]+', s) else [99])),
            ', '.join(sorted({str(target[1]) for target in text[item]}))))
    out.append('')
    cycles = components(main_items, uses)
    if cycles:
        out.append('Mutual references. The following groups of items refer to')
        out.append('one another, directly or through a chain. Each must be')
        out.append('resolved in the blueprint: an induction (as for 3.1 and 4.3,')
        out.append('where 4.3 uses 3.1 at smaller integers), a forward reference')
        out.append('to a constant or a definition, or a circular argument.')
        out.append('')
        for group in cycles:
            out.append('- ' + ', '.join(item.number for item in group) + ':')
            for item in group:
                for target, place in uses[item].items():
                    if target in group:
                        out.append('  - %s refers to %s at `%s`'
                                   % (item.number, target.number, place))
        out.append('')
    if unknown:
        out.append('References of the manuscript to labels not found: '
                   + ', '.join('`%s`' % name for name in unknown) + '.')
        out.append('')
    with open(os.path.join(DOCS, 'manuscript.dot'), 'w', encoding='utf-8') as dot:
        dot.write('digraph manuscript {\n  rankdir=BT;\n  node [shape=box];\n')
        for number, group in by_section.items():
            dot.write('  subgraph cluster_%s { label="section %s";\n'
                      % (number, number))
            for item in group:
                dot.write('    "%s";\n' % item.number)
            dot.write('  }\n')
        for item in main_items:
            for target in uses[item]:
                if target.number:
                    dot.write('  "%s" -> "%s";\n' % (item.number, target.number))
        dot.write('}\n')

    # The blueprint.
    (items, owner, sections), present, missing = blueprint()
    numbers = read_numbers(os.path.join(WORK, 'blueprint', 'aer_blueprint.aux'))
    for item in items:
        item.number = numbers.get(item.label, item.number)
    uses, text, unknown = edges_of(items, owner)
    parts = [os.path.basename(path) for path in present]
    between = collections.OrderedDict()
    for item in items:
        for target in uses[item]:
            if target.part != item.part:
                between.setdefault((item.part, target.part), 0)
                between[(item.part, target.part)] += 1
    out.append('## 2. The parts of the blueprint')
    out.append('')
    out.append('An arrow `A --> B` means that an item of the part `A` refers to an')
    out.append('item of the part `B`. The number counts the pairs of items.')
    out.append('Section 10 of `PLAN.md` gives the order and content of the parts.')
    out.append('')
    out.append('```mermaid')
    out.append('flowchart BT')
    for part in parts:
        out.append('  %s["%s"]' % (mermaid_id(part), part))
    for (source, target), number in between.items():
        out.append('  %s -->|%d| %s' % (mermaid_id(source), number,
                                        mermaid_id(target)))
    out.append('```')
    out.append('')
    if missing:
        out.append('Parts named in `aer_blueprint.tex` and not yet written: '
                   + ', '.join('`%s`' % name for name in missing) + '.')
    out.append('')
    if unknown:
        out.append('Labels referred to in statements or proofs and not yet '
                   'defined:')
        out.append('')
        for name, places in unknown.items():
            out.append('- `%s` (%s)' % (name, ', '.join(places[:4])))
        out.append('')
    with open(os.path.join(DOCS, 'blueprint.dot'), 'w', encoding='utf-8') as dot:
        dot.write('digraph blueprint {\n  rankdir=BT;\n  node [shape=box];\n')
        for part in parts:
            dot.write('  "%s";\n' % part)
        for (source, target), number in between.items():
            dot.write('  "%s" -> "%s" [label="%d"];\n' % (source, target, number))
        dot.write('}\n')

    out.append('## 3. The items of the blueprint')
    out.append('')
    out.append('Numbers are those of `blueprint/aer_blueprint.pdf` at the time of')
    out.append('generation (from `aer_blueprint.aux`; compile before running the')
    out.append('script). Unlabelled remarks use the shared item counter. A proof')
    out.append('belongs to the preceding item unless its heading names another.')
    out.append('')
    for part in parts:
        out.append('### `%s`' % part)
        out.append('')
        out.append('| No. | Label | Kind | Heading | Line | Uses |')
        out.append('| --- | --- | --- | --- | --- | --- |')
        for item in items:
            if item.part != part:
                continue
            listed = []
            for target in uses[item]:
                listed.append('%s `%s`' % (target.number or '', target.label)
                              if target.label else name_of(target))
            out.append('| %s | `%s` | %s | %s | %d | %s |' % (
                item.number or '', item.label or '', item.kind,
                clean(item.title), item.line, ', '.join(listed)))
        out.append('')
    with open(os.path.join(DOCS, 'dependencies.md'), 'w',
              encoding='utf-8') as handle:
        handle.write('\n'.join(out) + '\n')
    sys.stdout.write(f'written under {WORK}: docs/dependencies.md, docs/manuscript.dot, '
                     'docs/blueprint.dot\n')


if __name__ == '__main__':
    main()
