"""Prepare the external build tree of a Rocq subproject other than Federer1969.

The sources stay in the checkout. ``prepare`` links every ``.v`` file named in
the subproject's ``_CoqProject`` into the build directory, copies
``_CoqProject`` there and regenerates ``Makefile.coq`` when needed.
Compilation then runs in the build directory, so the ordinary relative load
paths of ``_CoqProject`` work and no artifact is written beside the sources.

Artifacts are never deleted. When a link is broken or names another file, as
after the checkout has moved, the artifacts stay if they were compiled from
the current bytes of the source. The first line of a ``.glob`` file is the
MD5 digest of the source that was compiled. It counts only when the ``.vo``,
``.vos`` and ``.vok`` were written together with that ``.glob``: a failed
compile rewrites the ``.glob`` and leaves the older ``.vo`` in place.
Without such a digest, the source is compared with the file named by the old
link, if that file still exists. A kept source newer than its artifacts takes
the earlier timestamp, so make sees them as current. The artifacts of other
modules, and the links of sources that have disappeared, move to a dated
folder under ``quarantine/`` in the build tree, outside the load paths,
together with a manifest. Moving the files back undoes the move. Make
decides what to recompile from the timestamps of the linked sources.

Usage (from a subproject folder; the Makefile does this):

    python3 -B ../tools/subproject_build.py --build-dir DIR prepare
"""
import argparse
import filecmp
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

SUFFIXES = ('.vo', '.vos', '.vok', '.glob')
QUARANTINE = 'quarantine'
# One successful compile writes the .glob, .vo, .vos and .vok; on the shared
# trees their modification times differ by at most 72 ms. Make deletes the
# .glob of a failed compile; a failed direct `rocq compile` leaves it, written
# at least 0.2 s after the older .vo.
TOGETHER_NS = 150_000_000
# Copies that keep whole seconds only may round those times one second apart.
TOGETHER_ROUNDED_NS = 1_000_000_000


def sources(project):
    return [line.strip() for line in project.read_text().splitlines()
            if line.strip().endswith('.v') and not line.startswith('-')]


def artifacts(link):
    for suffix in SUFFIXES:
        yield link.with_suffix(suffix)
    yield link.parent / ('.' + link.stem + '.aux')


def existing_artifacts(link):
    return [artifact for artifact in artifacts(link) if artifact.exists()]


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


def keep(link, source):
    """Whether the artifacts of ``link`` may serve ``source``; adjust its timestamp if so."""
    found = existing_artifacts(link)
    if not found:
        return True
    if compiled_from(link, source):
        keep_timestamp(source, min(a.stat().st_mtime_ns for a in found if a.suffix != '.aux'))
        return True
    old = link_target(link)
    try:
        same = old.is_file() and filecmp.cmp(old, source, shallow=False)
    except OSError:
        same = False
    if same:
        keep_timestamp(source, old.stat().st_mtime_ns)
    return same


class Quarantine:
    """A dated folder that receives artifacts instead of deleting them."""

    def __init__(self, build, root):
        self.build, self.root = build, root
        self.folder = None
        self.modules = {}

    def move(self, rel, why, paths):
        if self.folder is None:
            stamp = time.strftime('%Y%m%d-%H%M%S')
            self.folder = self.build / QUARANTINE / f'{stamp}-prepare-{os.getpid()}'
            self.folder.mkdir(parents=True)
        for path in paths:
            destination = self.folder / path.relative_to(self.build)
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists() or destination.is_symlink():
                raise SystemExit(f'quarantine destination already exists: {destination}')
            os.rename(path, destination)
        self.modules[rel] = why

    def close(self):
        if self.folder is not None:
            manifest = {'checkout': str(self.root), 'reason': 'prepare', 'modules': self.modules,
                        'created': time.strftime('%Y-%m-%dT%H:%M:%S%z'),
                        'restore': 'Move the files back to the same paths relative to the build tree.'}
            (self.folder / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
            print(f'Moved the artifacts of {len(self.modules)} modules to {self.folder}.')


def prepare(root, build, coqmakefile):
    if build == root or root in build.parents or build in root.parents:
        raise SystemExit(f'build directory {build} must be outside the checkout {root}')
    project = root / '_CoqProject'
    wanted = sources(project)
    for rel in wanted:
        if not (root / rel).exists():
            raise SystemExit(f'missing source named in _CoqProject: {rel}')
    build.mkdir(parents=True, exist_ok=True)
    for folder in ('theories', 'tests'):
        (build / folder).mkdir(exist_ok=True)
    quarantine = Quarantine(build, root)
    try:
        # Links whose source has disappeared, for example after the checkout moved.
        for folder in ('theories', 'tests'):
            for link in sorted((build / folder).rglob('*.v')):
                if not link.is_symlink() or link.exists():
                    continue
                rel = str(link.relative_to(build))
                source = root / rel
                if rel in wanted and keep(link, source):
                    link.unlink()
                    link.symlink_to(source)
                elif rel in wanted:
                    quarantine.move(rel, 'artifacts unverifiable', existing_artifacts(link))
                else:
                    quarantine.move(rel, 'source removed', [link] + existing_artifacts(link))
        for rel in wanted:
            source = root / rel
            link = build / rel
            link.parent.mkdir(parents=True, exist_ok=True)
            if link.is_symlink() and os.readlink(link) == str(source):
                continue
            if link.exists() or link.is_symlink():
                if not link.is_symlink():
                    raise SystemExit(f'refusing to replace a regular file: {link}')
                if not keep(link, source):
                    quarantine.move(rel, 'source changed or artifacts unverifiable',
                                    existing_artifacts(link))
                link.unlink()
            link.symlink_to(source)
    finally:
        quarantine.close()
    target = build / '_CoqProject'
    text = project.read_text()
    if not target.exists() or target.read_text() != text:
        target.write_text(text)
    makefile = build / 'Makefile.coq'
    if not makefile.exists() or target.stat().st_mtime > makefile.stat().st_mtime:
        subprocess.run([*coqmakefile.split(), '-f', '_CoqProject', '-o', 'Makefile.coq'],
                       cwd=build, check=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--build-dir', required=True)
    parser.add_argument('--coqmakefile', default='rocq makefile')
    parser.add_argument('command', choices=['prepare', 'path'])
    args = parser.parse_args()
    root = Path.cwd().resolve()
    build = Path(args.build_dir).resolve()
    if args.command == 'path':
        print(build)
    else:
        prepare(root, build, args.coqmakefile)


if __name__ == '__main__':
    main()
