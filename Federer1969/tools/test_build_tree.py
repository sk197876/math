"""Run with python3 -B -m unittest discover -s tools -p 'test_build_tree.py'."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import build_tree


class BuildTreeTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / 'source'
        self.build = Path(self.temp.name) / 'build'
        (self.root / 'theories').mkdir(parents=True)
        (self.root / 'tests').mkdir()
        (self.root / '_CoqProject').write_text('-Q theories Federer\ntheories/Example.v\n')
        (self.root / 'theories/Example.v').write_text('Lemma example : True. Proof. exact I. Qed.\n')
        patcher = patch.object(build_tree, 'ROOT', self.root)
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_prepare_is_repeatable_and_preserves_source(self):
        build_tree.prepare(self.build)
        build_tree.prepare(self.build)
        link = self.build / 'theories/Example.v'
        self.assertTrue(link.is_symlink())
        self.assertEqual(link.resolve(), self.root / 'theories/Example.v')

    def test_refuse_another_checkout(self):
        build_tree.prepare(self.build)
        with patch.object(build_tree, 'ROOT', Path(self.temp.name) / 'different'):
            with self.assertRaises(ValueError):
                build_tree.prepare(self.build)

    def test_refuse_nonempty_unmarked_directory(self):
        self.build.mkdir()
        (self.build / 'unrelated').write_text('preserve me')
        with self.assertRaises(ValueError):
            build_tree.prepare(self.build)
        self.assertEqual((self.build / 'unrelated').read_text(), 'preserve me')

    def test_removed_source_cannot_leave_importable_artifact(self):
        build_tree.prepare(self.build)
        for artifact in build_tree.artifact_paths(self.build / 'theories/Example.v'):
            artifact.write_bytes(b'old artifact')
        (self.root / 'theories/Example.v').unlink()
        build_tree.prepare(self.build)
        self.assertEqual(list((self.build / 'theories').iterdir()), [])
        [folder] = (self.build / build_tree.QUARANTINE).iterdir()
        self.assertEqual((folder / 'theories/Example.vo').read_bytes(), b'old artifact')
        self.assertTrue((folder / 'theories/Example.v').is_symlink())
        manifest = json.loads((folder / 'manifest.json').read_text())
        self.assertEqual(list(manifest['modules']), ['theories/Example.v'])

    # Adoption by a second checkout.

    def compile_fake(self, rel='theories/Example.v', glob_delay_ns=0):
        """Write artifacts as one successful compile of the current source would."""
        link = self.build / rel
        md5 = hashlib.md5(link.read_bytes()).hexdigest()
        when = self.now - 100 * 10**9
        for artifact in build_tree.artifact_paths(link):
            if artifact.suffix == '.glob':
                artifact.write_text(f'DIGEST {md5}\nFExample\n')
                os.utime(artifact, ns=(when + glob_delay_ns, when + glob_delay_ns))
            else:
                artifact.write_bytes(b'artifact ' + rel.encode())
                os.utime(artifact, ns=(when, when))
        return when

    def second_checkout(self, change=None):
        other = Path(self.temp.name) / 'other'
        shutil.copytree(self.root, other)
        for path in other.rglob('*.v'):
            os.utime(path, ns=(self.now, self.now))
        if change:
            (other / change).write_text('Lemma changed : True. Proof. exact I. Qed.\n')
        return other

    def adopt(self, other, mode='confirm', **options):
        with patch.object(build_tree, 'ROOT', other):
            build_tree.prepare(self.build, adopt=mode, **options)

    def marker_source(self):
        return json.loads((self.build / build_tree.MARKER).read_text())['source']

    def setup_adoption(self):
        self.now = 1_800_000_000 * 10**9
        build_tree.prepare(self.build)

    def test_adoption_plan_changes_nothing(self):
        self.setup_adoption()
        self.compile_fake()
        other = self.second_checkout()
        with self.assertRaises(SystemExit) as stop:
            self.adopt(other, 'plan')
        self.assertIn('ADOPT=confirm', str(stop.exception.code))
        self.assertEqual(self.marker_source(), str(self.root))
        link = self.build / 'theories/Example.v'
        self.assertEqual(os.readlink(link), str(self.root / 'theories/Example.v'))
        self.assertFalse((self.build / build_tree.QUARANTINE).exists())

    def test_adoption_keeps_artifacts_when_previous_checkout_is_gone(self):
        self.setup_adoption()
        compiled = self.compile_fake()
        other = self.second_checkout()
        shutil.rmtree(self.root)
        self.adopt(other)
        self.assertEqual(self.marker_source(), str(other))
        self.assertTrue((self.build / 'theories/Example.vo').exists())
        self.assertLessEqual((other / 'theories/Example.v').stat().st_mtime_ns, compiled)
        self.assertFalse((self.build / build_tree.QUARANTINE).exists())

    def test_adoption_moves_artifacts_of_changed_source_to_quarantine(self):
        self.setup_adoption()
        self.compile_fake()
        other = self.second_checkout(change='theories/Example.v')
        before = (other / 'theories/Example.v').stat().st_mtime_ns
        self.adopt(other)
        self.assertFalse((self.build / 'theories/Example.vo').exists())
        [folder] = (self.build / build_tree.QUARANTINE).iterdir()
        self.assertEqual((folder / 'theories/Example.vo').read_bytes(),
                         b'artifact theories/Example.v')
        self.assertEqual(os.readlink(self.build / 'theories/Example.v'),
                         str(other / 'theories/Example.v'))
        self.assertEqual((other / 'theories/Example.v').stat().st_mtime_ns, before)

    def test_glob_rewritten_by_failed_compile_is_not_trusted(self):
        self.setup_adoption()
        self.compile_fake(glob_delay_ns=5 * 10**9)
        other = self.second_checkout()
        shutil.rmtree(self.root)
        self.adopt(other)
        self.assertFalse((self.build / 'theories/Example.vo').exists())
        self.assertTrue((self.build / build_tree.QUARANTINE).exists())

    def test_glob_of_quick_failed_direct_compile_is_not_trusted(self):
        # A failed `rocq compile` started at once after a successful one left
        # its .glob 0.22 s after the older .vo (measured on 25 November 2026).
        self.setup_adoption()
        self.compile_fake(glob_delay_ns=220_000_000)
        other = self.second_checkout()
        shutil.rmtree(self.root)
        self.adopt(other)
        self.assertFalse((self.build / 'theories/Example.vo').exists())

    def test_whole_second_copy_of_artifacts_is_trusted(self):
        self.setup_adoption()
        self.compile_fake(glob_delay_ns=10**9)
        other = self.second_checkout()
        shutil.rmtree(self.root)
        self.adopt(other)
        self.assertTrue((self.build / 'theories/Example.vo').exists())

    def test_previous_source_decides_without_glob(self):
        self.setup_adoption()
        self.compile_fake()
        (self.build / 'theories/Example.glob').unlink()
        os.utime(self.root / 'theories/Example.v', ns=(self.now - 10**12, self.now - 10**12))
        other = self.second_checkout()
        self.adopt(other)
        self.assertTrue((self.build / 'theories/Example.vo').exists())
        self.assertEqual((other / 'theories/Example.v').stat().st_mtime_ns, self.now - 10**12)

    def test_large_quarantine_needs_explicit_permission(self):
        self.setup_adoption()
        (self.root / 'theories/Second.v').write_text('Lemma second : True. Proof. exact I. Qed.\n')
        build_tree.prepare(self.build)
        self.compile_fake()
        self.compile_fake('theories/Second.v')
        other = self.second_checkout()
        for name in ('Example', 'Second'):
            (other / f'theories/{name}.v').write_text(f'Lemma {name.lower()}2 : True. Proof. exact I. Qed.\n')
        with patch.object(build_tree, 'LARGE_MINIMUM', 2):
            with self.assertRaises(ValueError):
                self.adopt(other)
            self.assertEqual(self.marker_source(), str(self.root))
            self.assertTrue((self.build / 'theories/Second.vo').exists())
            self.adopt(other, force_quarantine=True)
        self.assertEqual(self.marker_source(), str(other))
        self.assertFalse((self.build / 'theories/Second.vo').exists())

    def test_migration_preserves_bytes_and_age_and_archives_obsolete_files(self):
        source = self.root / 'theories/Example.vo'
        source.write_bytes(b'cached artifact')
        os.utime(source, ns=(1_000_000_000, 2_000_000_000))
        (self.root / 'theories/Removed.vo').write_bytes(b'obsolete')
        (self.root / 'Makefile.coq').write_text('old absolute paths')
        build_tree.migrate(self.build)
        target = self.build / 'theories/Example.vo'
        self.assertEqual(target.read_bytes(), b'cached artifact')
        self.assertEqual(target.stat().st_mtime_ns, 2_000_000_000)
        self.assertFalse(source.exists())
        self.assertTrue((self.root / 'theories/Example.v').is_file())
        self.assertTrue((self.build / 'previous-build/theories/Removed.vo').is_file())
        self.assertTrue((self.build / 'previous-build/Makefile.coq').is_file())
        self.assertFalse((self.build / 'theories/Removed.vo').exists())

    def test_collision_preserves_original(self):
        build_tree.prepare(self.build)
        original = self.root / 'theories/Example.vo'
        original.write_bytes(b'original')
        (self.build / 'theories/Example.vo').write_bytes(b'existing')
        with self.assertRaises(ValueError):
            build_tree.migrate(self.build)
        self.assertEqual(original.read_bytes(), b'original')

    def test_reject_source_and_parent_as_destination(self):
        for path in (self.root, self.root.parent, self.root / 'theories'):
            with self.assertRaises(ValueError):
                build_tree.build_directory(str(path))


if __name__ == '__main__':
    unittest.main()
