"""Focused negative control for the offline batch reader."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import nu8_parallel_batch_focus as focus


class ExecutableControls(unittest.TestCase):
    def test_missing_production_executable_is_refused(self):
        production = dict(path='/build/nu8-spend-batch', bytes=101, sha256='a' * 64)
        test = dict(path='/build/deps/nu8_spend_batch-test', bytes=102, sha256='b' * 64)
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            build = out / focus.BUILD_IDENTITIES
            focus.batch.dump(build, dict(production=production, test=test))
            focus.batch.dump(out / 'run.json', dict(buildIdentities=focus.batch.info(build), executables={
                'test': dict(argv=[test['path'], *focus.TEST_ARGV], bytes=test['bytes'], sha256=test['sha256'])}))
            with self.assertRaisesRegex(ValueError, 'focused executable inventory or build identity'):
                focus.check(out)


if __name__ == '__main__':
    unittest.main()
