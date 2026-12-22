#!/usr/bin/env python3
"""Exercise authored configuration and strict exchange consumers without toolchains."""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import offline_config as config, offline_exchange as exchange


class OfflineConfigurationRegressions(unittest.TestCase):
    def clone(self, root):
        for name in config.check(ROOT):
            relative = Path(name)
            (root / relative).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / relative, root / relative)

    def test_detects_authoring_drift_and_every_edited_output(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            self.clone(root)
            authored = root / config.DESCRIPTION
            old = authored.read_bytes()
            description = json.loads(old)
            description["deployment"]["nu7_activation_height"]["value"] -= 1
            authored.write_text(json.dumps(description))
            with self.assertRaisesRegex(ValueError, "stale offline configuration outputs"):
                config.check(root)
            self.assertEqual((root / config.PROFILE).read_bytes(), (ROOT / config.PROFILE).read_bytes())
            config.generate(root)
            config.check(root)
            profile = json.loads((root / config.PROFILE).read_bytes())
            self.assertEqual(profile["network_routing"]["deployment"]["nu7_activation_height"], 99)
            for name, original in config.outputs(root).items():
                path = root / name
                path.write_bytes(original + b"\n")
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, name):
                    config.check(root)
                self.assertEqual(path.read_bytes(), original + b"\n", "check must never repair drift")
                path.write_bytes(original)

    def test_matching_generated_profile_cannot_hide_a_stale_toolchain(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            self.clone(root)
            (root / "lean/lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
            with self.assertRaisesRegex(ValueError, "stale offline dependency lock: lean/lean-toolchain"):
                config.check(root)

    def test_invalid_authored_fields_do_not_regenerate_outputs(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            self.clone(root)
            authored = root / config.DESCRIPTION
            valid = authored.read_text()
            expected = (root / config.PROFILE).read_bytes()
            invalid = (
                (valid.replace('"schema_version": 1,', '"schema_version": 1, "schema_version": 1,', 1), "duplicate JSON key"),
                (valid.replace('"value": 100}', '"value": true}', 1), "nu7_activation_height.*expected u32"),
                (valid.replace('"value": 144}', '"value": 4294967296}', 1), "pre_blossom_halving_interval.*expected u32"),
                (valid.replace('"5a503431"', '"5a5034"'), "network_magic.*four"),
                (valid.replace('"equihash_n":', '"equihash_n_wrong":'), "equihash_n.*required field"),
                (valid.replace('"type": "bytes4",', '"type": "bytes4", "typo": 1,'), "network_magic.*unknown"),
            )
            for value, reason in invalid:
                with self.subTest(reason=reason):
                    authored.write_text(value)
                    with self.assertRaisesRegex(ValueError, reason):
                        config.generate(root)
                    self.assertEqual((root / config.PROFILE).read_bytes(), expected)

    def test_exchange_never_coerces_omits_or_accepts_duplicate_fields(self):
        profile = json.loads((ROOT / config.PROFILE).read_bytes())
        valid = {**exchange.REQUEST, "outcome": "ok", "configuration": {
            "deployment": exchange.expected_deployment(profile),
            "effective_upgrade_before_nu7": 11,
            "effective_upgrade_at_nu7": 12,
        }}
        exchange.verify_observation(profile, exchange.validate_response(valid))
        duplicate = json.dumps(valid).replace('"outcome": "ok"', '"outcome": "ok", "outcome": "ok"')
        with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
            config.strict_json(duplicate, "offline configuration response")
        for path, replacement, reason in (
            (("effective_upgrade_at_nu7",), 256, "expected upgrade"),
            (("deployment", "maximum_height"), True, "expected u32"),
            (("deployment", "network_magic"), [90, 80, 52, 256], "expected bytes4"),
            (("deployment", "initial_nsm_zat"), 1 << 64, "expected u64"),
        ):
            mutated = deepcopy(valid)
            target = mutated["configuration"]
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] = replacement
            with self.subTest(field=path), self.assertRaisesRegex(ValueError, reason):
                exchange.validate_response(mutated)
        missing = deepcopy(valid)
        missing["configuration"].pop("effective_upgrade_before_nu7")
        with self.assertRaisesRegex(ValueError, "missing.*effective_upgrade_before_nu7"):
            exchange.validate_response(missing)
        extra = deepcopy(valid)
        extra["configuration"]["deployment"]["surprise"] = True
        with self.assertRaisesRegex(ValueError, "unknown.*surprise"):
            exchange.validate_response(extra)

    def test_generation_is_path_independent_without_native_or_lean_tools(self):
        with tempfile.TemporaryDirectory() as temporary:
            outputs = config.outputs(ROOT)
            for relative in ("a", "different path/b"):
                root = Path(temporary) / relative
                self.clone(root)
                for script in (ROOT / "tools").glob("*.py"):
                    shutil.copyfile(script, root / "tools" / script.name)
                for name in outputs:
                    (root / name).unlink()
                command = [sys.executable, "-B", str(root / "tools/zpoon.py"), "config"]
                env = {"PATH": "", "HOME": temporary}
                def run(mode):
                    return subprocess.run([*command, mode], cwd=temporary, env=env, text=True, capture_output=True, check=False)
                absent = run("check")
                self.assertEqual(absent.returncode, 1, absent)
                self.assertIn(config.PYTHON_EXCHANGE, absent.stderr)
                for _ in range(2):
                    generated = run("generate")
                    self.assertEqual(generated.returncode, 0, generated)
                    self.assertEqual({name: (root / name).read_bytes() for name in outputs}, outputs)
                check = run("check")
                self.assertEqual(check.returncode, 0, check)


if __name__ == "__main__":
    unittest.main()
