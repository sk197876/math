"""Run with python3 -B -m unittest discover -s tools -p 'test_subproject_build.py'."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import subproject_build

NOW = 1_800_000_000 * 10**9


class SubprojectBuildTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / 'checkout'
        self.build = Path(self.temp.name) / 'build'
        (self.root / 'theories').mkdir(parents=True)
        (self.root / 'tests').mkdir()
        (self.root / '_CoqProject').write_text('-Q theories Sub\ntheories/Example.v\n')
        (self.root / 'theories/Example.v').write_text('Lemma example : True. Proof. exact I. Qed.\n')
        os.utime(self.root / 'theories/Example.v', ns=(NOW, NOW))

    def prepare(self, root=None):
        # `true` stands in for rocq makefile.
        subproject_build.prepare(root or self.root, self.build, 'true')

    def compile_fake(self, glob_delay_ns=0):
        """Write artifacts as one successful compile of the current source would."""
        link = self.build / 'theories/Example.v'
        md5 = hashlib.md5(link.read_bytes()).hexdigest()
        when = NOW + 100 * 10**9
        for artifact in subproject_build.artifacts(link):
            if artifact.suffix == '.glob':
                artifact.write_text(f'DIGEST {md5}\nFExample\n')
                os.utime(artifact, ns=(when + glob_delay_ns, when + glob_delay_ns))
            else:
                artifact.write_bytes(b'artifact')
                os.utime(artifact, ns=(when, when))
        return when

    def moved_checkout(self):
        moved = Path(self.temp.name) / 'moved'
        shutil.copytree(self.root, moved)
        later = NOW + 10**12
        os.utime(moved / 'theories/Example.v', ns=(later, later))
        shutil.rmtree(self.root)
        return moved

    def quarantined(self):
        folder = self.build / subproject_build.QUARANTINE
        return sorted(str(p.relative_to(folder)).split('/', 1)[1]
                      for p in folder.rglob('*') if p.is_file() or p.is_symlink()) \
            if folder.exists() else []

    def test_moved_checkout_keeps_artifacts(self):
        self.prepare()
        compiled = self.compile_fake()
        moved = self.moved_checkout()
        self.prepare(moved)
        link = self.build / 'theories/Example.v'
        self.assertEqual(os.readlink(link), str(moved / 'theories/Example.v'))
        self.assertTrue((self.build / 'theories/Example.vo').exists())
        self.assertLessEqual((moved / 'theories/Example.v').stat().st_mtime_ns, compiled)
        self.assertEqual(self.quarantined(), [])

    def test_glob_rewritten_by_failed_compile_is_not_trusted(self):
        self.prepare()
        self.compile_fake(glob_delay_ns=5 * 10**9)
        moved = self.moved_checkout()
        self.prepare(moved)
        self.assertFalse((self.build / 'theories/Example.vo').exists())
        self.assertIn('theories/Example.vo', self.quarantined())
        self.assertEqual(os.readlink(self.build / 'theories/Example.v'),
                         str(moved / 'theories/Example.v'))

    def test_glob_of_quick_failed_direct_compile_is_not_trusted(self):
        # Measured gap of a failed `rocq compile` started at once after a successful one.
        self.prepare()
        self.compile_fake(glob_delay_ns=220_000_000)
        moved = self.moved_checkout()
        self.prepare(moved)
        self.assertIn('theories/Example.vo', self.quarantined())

    def test_changed_source_in_other_checkout_is_quarantined(self):
        self.prepare()
        self.compile_fake()
        other = Path(self.temp.name) / 'other'
        shutil.copytree(self.root, other)
        (other / 'theories/Example.v').write_text('Lemma changed : True. Proof. exact I. Qed.\n')
        self.prepare(other)
        self.assertFalse((self.build / 'theories/Example.vo').exists())
        self.assertIn('theories/Example.vo', self.quarantined())

    def test_removed_source_moves_link_and_artifacts(self):
        self.prepare()
        self.compile_fake()
        (self.root / '_CoqProject').write_text('-Q theories Sub\n')
        (self.root / 'theories/Example.v').unlink()
        self.prepare()
        self.assertEqual(list((self.build / 'theories').iterdir()), [])
        self.assertIn('theories/Example.v', self.quarantined())
        self.assertIn('theories/Example.vo', self.quarantined())
        [folder] = (self.build / subproject_build.QUARANTINE).iterdir()
        manifest = json.loads((folder / 'manifest.json').read_text())
        self.assertEqual(manifest['modules'], {'theories/Example.v': 'source removed'})

    def test_missing_source_changes_nothing(self):
        self.prepare()
        self.compile_fake()
        (self.root / '_CoqProject').write_text('-Q theories Sub\ntheories/Example.v\ntheories/Gone.v\n')
        with self.assertRaises(SystemExit):
            self.prepare()
        self.assertTrue((self.build / 'theories/Example.vo').exists())


if __name__ == '__main__':
    unittest.main()
