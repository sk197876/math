"""Prepare a separate Rocq build tree, or relocate existing generated files.

Sources remain in the checkout and are symlinked individually into the build
tree. Compilation runs there, so Rocq's ordinary relative paths still work.
The owner marker records which checkout the links point to. Two checkouts may
use the same tree in turn, never at the same time. A checkout takes the tree
over in two steps: ``prepare --adopt`` (``ADOPT=1 make prepare-build``) only
prints the adoption plan and changes nothing; ``prepare --adopt --confirm``
(``ADOPT=confirm make prepare-build``) carries it out and rewrites the marker.

Adoption repoints the links to the current checkout and keeps the artifacts
of every module compiled from the current bytes of its source. The first
line of a ``.glob`` file is the MD5 digest of the source that was compiled.
It counts only when the ``.vo``, ``.vos`` and ``.vok`` were written together
with that ``.glob``: a failed compile rewrites the ``.glob`` and leaves the
older ``.vo`` in place. Without such a digest, adoption compares the source
with the file named by the old link, if that file still exists. A kept source
newer than its artifacts takes the earlier timestamp, so make sees them as
current. Stale outputs are never touched to look fresh.

Artifacts are never deleted. Those of changed, unverifiable or removed modules
move to a dated folder under ``quarantine/`` in the build tree, outside the
load paths, together with a manifest; make then recompiles these modules and
their dependents. Moving the files back undoes the move. A preparation that
would quarantine more than a tenth of the compiled modules, and at least
fifty, stops unless ``--force-quarantine`` (``FORCE_QUARANTINE=1``) is given.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import time

ROOT = Path(__file__).resolve().parent.parent
MARKER = '.federer-build.json'
QUARANTINE = 'quarantine'
SUFFIXES = {'.vo', '.vos', '.vok', '.glob', '.aux'}
# One successful compile writes the .glob, .vo, .vos and .vok; on the shared
# trees their modification times differ by at most 72 ms. Make deletes the
# .glob of a failed compile; a failed direct `rocq compile` leaves it, written
# at least 0.2 s after the older .vo.
TOGETHER_NS = 150_000_000
# Copies that keep whole seconds only may round those times one second apart.
TOGETHER_ROUNDED_NS = 1_000_000_000
# A preparation may quarantine at most this share of the compiled modules,
# or fewer than LARGE_MINIMUM modules, without --force-quarantine.
LARGE_SHARE = 0.10
LARGE_MINIMUM = 50


def build_directory(value=None):
    config = ROOT / '.build-dir'
    value = value or os.environ.get('BUILD_DIR')
    if not value:
        value = config.read_text().strip() if config.exists() else (Path(os.environ.get('BUILD_ROOT', ROOT.parent / '_build')) / ROOT.name)
    path = (ROOT / value).resolve()
    if path == ROOT or path in ROOT.parents or any(c.isspace() for c in str(path)):
        raise ValueError('Build directory must be separate from the checkout and contain no whitespace')
    if path.is_relative_to(ROOT) and path.parts[len(ROOT.parts)] != '_build':
        raise ValueError('Within the checkout, use _build/ for generated output')
    return path


def check_owner(build, adopt=False):
    marker = build / MARKER
    if marker.exists():
        state = json.loads(marker.read_text())
        if state['source'] != str(ROOT) and not adopt:
            raise ValueError(f'{build} belongs to another checkout: {state["source"]}; '
                             'run `ADOPT=1 make prepare-build` to see the adoption plan')
        return state
    if build.exists() and any(build.iterdir()):
        raise ValueError(f'Refusing to adopt a nonempty unmarked directory: {build}')
    return {'source': str(ROOT), 'links': []}


def artifact_paths(source):
    for suffix in ('.vo', '.vos', '.vok', '.glob'):
        yield source.with_suffix(suffix)
    yield source.parent / ('.' + source.stem + '.aux')


def existing_artifacts(source):
    return [artifact for artifact in artifact_paths(source) if artifact.exists()]


def same_bytes(old, new):
    try:
        return old.is_file() and digest(old) == digest(new)
    except OSError:
        return False


def glob_digest(link):
    """Return the source digest recorded on the first line of the .glob."""
    try:
        with link.with_suffix('.glob').open('rb') as stream:
            words = stream.readline().split()
    except OSError:
        return None
    if len(words) == 2 and words[0] == b'DIGEST':
        return words[1].decode('ascii', 'replace')
    return None


def written_together(first, second):
    gap = abs(first - second)
    if first % 1_000_000_000 == 0 and second % 1_000_000_000 == 0:
        return gap <= TOGETHER_ROUNDED_NS
    return gap <= TOGETHER_NS


def compiled_from(link, source):
    """Whether the artifacts beside ``link`` were compiled from ``source``."""
    recorded = glob_digest(link)
    if recorded is None or not link.with_suffix('.vo').exists():
        return False
    try:
        with source.open('rb') as stream:
            if hashlib.file_digest(stream, 'md5').hexdigest() != recorded:
                return False
        glob_time = link.with_suffix('.glob').stat().st_mtime_ns
        for suffix in ('.vo', '.vos', '.vok'):
            artifact = link.with_suffix(suffix)
            if artifact.exists() and not written_together(glob_time, artifact.stat().st_mtime_ns):
                return False
    except OSError:
        return False
    return True


def link_target(link):
    target = Path(os.readlink(link))
    return target if target.is_absolute() else link.parent / target


def keep_timestamp(source, earliest_ns):
    """Give ``source`` the time ``earliest_ns`` if it is newer, so make keeps its artifacts."""
    stat = source.stat()
    if stat.st_mtime_ns > earliest_ns:
        os.utime(source, ns=(stat.st_atime_ns, earliest_ns))


class Quarantine:
    """A dated folder that receives artifacts instead of deleting them."""

    def __init__(self, build, reason, details):
        self.build, self.reason, self.details = build, reason, details
        self.folder = None
        self.modules = {}

    def move(self, rel, why, paths):
        if self.folder is None:
            stamp = time.strftime('%Y%m%d-%H%M%S')
            self.folder = self.build / QUARANTINE / f'{stamp}-{self.reason}-{os.getpid()}'
            self.folder.mkdir(parents=True)
        for path in paths:
            destination = self.folder / path.relative_to(self.build)
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists() or destination.is_symlink():
                raise ValueError(f'Quarantine destination already exists: {destination}')
            os.rename(path, destination)
        self.modules[rel] = why

    def close(self):
        if self.folder is not None:
            manifest = dict(self.details, reason=self.reason, modules=self.modules,
                            created=time.strftime('%Y-%m-%dT%H:%M:%S%z'),
                            restore='Move the files back to the same paths relative to the build tree.')
            (self.folder / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')


def plan(build, state, links, takeover):
    """List the changes that prepare would make, without changing anything."""
    previous = Path(state['source'])
    actions = []
    for rel in links:
        target, new = build / rel, ROOT / rel
        if target.is_symlink() and os.readlink(target) == str(new):
            continue
        if takeover and target.is_symlink():
            if not rel.endswith('.v') or not existing_artifacts(target):
                actions.append(('relink', rel))
            elif compiled_from(target, new):
                actions.append(('keep-digest', rel))
            elif same_bytes(link_target(target), new):
                actions.append(('keep-bytes', rel))
            else:
                actions.append(('recompile', rel))
            continue
        if target.exists() or target.is_symlink():
            raise ValueError(f'Refusing to replace existing file: {target}')
        actions.append(('add', rel))
    # Removed or renamed modules must not remain importable from the build tree.
    for rel in sorted(set(state['links']) - set(links)):
        old = build / rel
        if old.is_symlink() and os.readlink(old) in {str(ROOT / rel), str(previous / rel)}:
            actions.append(('remove', rel))
    return actions


def describe(build, previous, actions, compiled, takeover):
    counts = {kind: [rel for k, rel in actions if k == kind] for kind in
              ('keep-digest', 'keep-bytes', 'recompile', 'remove', 'relink', 'add')}
    state = 'present' if previous.exists() else 'missing'
    title = (f'Adoption of {build} from {previous} ({state}) by {ROOT}:' if takeover
             else f'Preparation of {build} for {ROOT}:')
    lines = [title,
             f'  {len(counts["keep-digest"]) + len(counts["keep-bytes"])} modules keep their '
             f'artifacts ({len(counts["keep-digest"])} by .glob digest, '
             f'{len(counts["keep-bytes"])} by comparison with the previous source);',
             f'  {len(counts["recompile"])} changed or unverifiable and '
             f'{len(counts["remove"])} removed modules move to {QUARANTINE}/ '
             f'(of {compiled} compiled modules);',
             f'  {len(counts["relink"])} uncompiled links are repointed and '
             f'{len(counts["add"])} new links are added.']
    for kind in ('recompile', 'remove'):
        if counts[kind]:
            shown = ', '.join(counts[kind][:10]) + (', ...' if len(counts[kind]) > 10 else '')
            lines.append(f'  {kind}: {shown}')
    return '\n'.join(lines)


def compiled_modules(build):
    return sum(1 for folder in ('theories', 'tests') if (build / folder).is_dir()
               for _ in (build / folder).rglob('*.vo'))


def prepare(build, adopt=None, force_quarantine=False):
    """Prepare ``build``; ``adopt`` is None, 'plan' or 'confirm'."""
    state = check_owner(build, adopt is not None)
    previous = Path(state['source'])
    takeover = previous != ROOT
    sources = sorted(str(p.relative_to(ROOT)) for folder in ('theories', 'tests')
                     for p in (ROOT / folder).rglob('*.v'))
    links = ['_CoqProject'] + sources
    actions = plan(build, state, links, takeover)
    moving = [rel for kind, rel in actions if kind in ('recompile', 'remove')
              and existing_artifacts(build / rel)]
    report = ''
    large = False
    if takeover or moving:
        compiled = compiled_modules(build)
        report = describe(build, previous, actions, compiled, takeover)
        large = len(moving) >= LARGE_MINIMUM and len(moving) > LARGE_SHARE * compiled
    if takeover and adopt != 'confirm':
        note = ('\nThis moves more than a tenth of the compiled modules: carrying it out also '
                'needs FORCE_QUARANTINE=1.' if large else '')
        raise SystemExit(report + note + '\nNothing has been changed. To carry out this '
                         'adoption, run `ADOPT=confirm make prepare-build`.')
    if large and not force_quarantine:
        raise ValueError(f'{report}\nRefusing to quarantine the artifacts of {len(moving)} of '
                         f'{compiled} compiled modules; check the plan, then rerun with '
                         'FORCE_QUARANTINE=1 (--force-quarantine).')
    if takeover:
        for folder in ('', 'theories', 'tests'):
            if (build / folder).exists() and not os.access(build / folder, os.W_OK):
                raise ValueError(f'{build / folder} is not writable by this user; '
                                 'the owner must grant write access before adoption')
    build.mkdir(parents=True, exist_ok=True)
    # Claim the directory before creating links, so an interrupted preparation
    # can be retried without adopting someone else's files. During a takeover
    # the previous owner stays recorded until every link has been repointed.
    (build / MARKER).write_text(json.dumps(state, indent=2) + '\n')
    quarantine = Quarantine(build, 'adopt' if takeover else 'prepare',
                            {'checkout': str(ROOT), 'previous': str(previous)})
    try:
        for kind, rel in actions:
            target, new = build / rel, ROOT / rel
            if kind == 'remove':
                quarantine.move(rel, 'source removed', [target] + existing_artifacts(target))
                continue
            if kind == 'keep-digest':
                keep_timestamp(new, min(a.stat().st_mtime_ns for a in existing_artifacts(target)
                                        if a.suffix != '.aux'))
            elif kind == 'keep-bytes':
                keep_timestamp(new, link_target(target).stat().st_mtime_ns)
            elif kind == 'recompile':
                quarantine.move(rel, 'source changed or artifacts unverifiable',
                                existing_artifacts(target))
            if target.is_symlink():
                target.unlink()
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(new)
    finally:
        quarantine.close()
    (build / MARKER).write_text(json.dumps({'source': str(ROOT), 'links': links}, indent=2) + '\n')
    if takeover:
        print(report)
    if quarantine.folder is not None:
        print(f'Moved the artifacts of {len(quarantine.modules)} modules to {quarantine.folder}.')


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def migrate(build):
    """Copy, verify, then remove each old artifact; preserve timestamps exactly.

    This relocates caches, not validation status. Older outputs remain older
    than edited sources and will be rebuilt normally by make.
    """
    prepare(build)
    files = [p for folder in ('theories', 'tests') for p in (ROOT / folder).rglob('*')
             if p.is_file() and (p.suffix in SUFFIXES or p.name in
                                {'.lia.cache', '.nia.cache', '.nra.cache'})]
    files += [ROOT / name for name in ('Makefile.coq', 'Makefile.coq.conf',
              '.Makefile.coq.d', '.lia.cache', '.nia.cache', '.nra.cache')
              if (ROOT / name).is_file()]
    # Generated Makefiles contain checkout paths: preserve them as history,
    # then generate fresh ones in the external tree.
    count = size = 0
    for source in files:
        rel = source.relative_to(ROOT)
        if source.name in {'Makefile.coq', 'Makefile.coq.conf', '.Makefile.coq.d'}:
            rel = Path('previous-build') / rel
        elif source.suffix in SUFFIXES:
            stem = source.stem.lstrip('.') if source.suffix == '.aux' else source.stem
            if not (source.parent / (stem + '.v')).exists():
                rel = Path('previous-build') / rel
        target = build / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists() or target.is_symlink():
            raise ValueError(f'Migration destination already exists: {target}')
        shutil.copy2(source, target)
        if digest(source) != digest(target):
            raise ValueError(f'Copy verification failed: {source}')
        size += source.stat().st_size
        source.unlink()
        count += 1
    for folder in ('html', 'theories/.coq-native', 'tests/.coq-native', '.coq-native'):
        source, target = ROOT / folder, build / folder
        if source.exists():
            if target.exists():
                raise ValueError(f'Migration destination already exists: {target}')
            shutil.copytree(source, target, copy_function=shutil.copy2)
            for p in source.rglob('*'):
                if p.is_file() and digest(p) != digest(target / p.relative_to(source)):
                    raise ValueError(f'Copy verification failed: {p}')
            shutil.rmtree(source)
    print(f'Relocated {count} files ({size:,} bytes) to {build}; SHA-256 copies verified.')


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--build-dir')
    parser.add_argument('--adopt', action='store_true',
                        help='print the plan for taking over a tree whose marker names '
                             'another checkout')
    parser.add_argument('--confirm', action='store_true',
                        help='with --adopt, carry the adoption out')
    parser.add_argument('--force-quarantine', action='store_true',
                        help='allow moving the artifacts of many modules to quarantine/')
    parser.add_argument('action', choices=('prepare', 'migrate', 'path'))
    args = parser.parse_args()
    try:
        build = build_directory(args.build_dir)
        if args.action == 'path':
            print(build)
        elif args.action == 'prepare':
            adopt = ('confirm' if args.confirm else 'plan') if args.adopt else None
            prepare(build, adopt=adopt, force_quarantine=args.force_quarantine)
        else:
            migrate(build)
    except ValueError as error:
        raise SystemExit(f'build_tree.py: {error}')


if __name__ == '__main__':
    main()
