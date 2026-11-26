#!/usr/bin/env python3
"""Verify real source content independently of administrative Git metadata."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.observations import source_closure
from tools.source_identity import PIN, provision_vendor, vendor_content, verify_vendor


class SourcePackageRegressions(unittest.TestCase):
    def test_git_directory_pointers_and_export_have_the_same_content_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            vendor = root / "vendor/zebra"
            vendor.mkdir(parents=True)
            source = vendor / "validation.rs"
            source.write_bytes(b"fn check() -> bool { true }\n")
            (vendor / "projection.rs").symlink_to("validation.rs")
            for name in ("Cargo.toml", "Cargo.lock", "toolchains.lock.toml", "rust-toolchain.toml", ".cargo/config.toml"):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("fixture\n")
            original = vendor_content(vendor), source_closure(root)
            marker = vendor / ".git"
            marker.mkdir()
            (marker / "config").write_text("[core]\n\tbare = false\n")
            self.assertEqual((vendor_content(vendor), source_closure(root)), original)
            shutil.rmtree(marker)
            for pointer in ("../../.git/modules/vendor/zebra", "/absolute/checkout/admin/worktrees/zebra"):
                marker.write_text(f"gitdir: {pointer}\n")
                self.assertEqual((vendor_content(vendor), source_closure(root)), original)
            source.write_bytes(b"fn check() -> bool { false }\n")
            self.assertNotEqual(vendor_content(vendor), original[0])
            self.assertNotEqual(source_closure(root), original[1])

    def test_packaged_sources_still_require_exact_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            vendor = root / "vendor/zebra"
            vendor.mkdir(parents=True)
            item = vendor / "consensus.rs"
            item.write_bytes(b"complete source bytes\n")
            expected_revision = "1" * 40
            count, content = vendor_content(vendor)
            pin = {"schemaVersion": 1, "revision": expected_revision, "fileCount": count, "contentSha256": content}
            (root / PIN).parent.mkdir()
            (root / PIN).write_text(json.dumps(pin))
            self.assertEqual(verify_vendor(root, expected_revision), pin)
            item.write_bytes(b"changed source bytes\n")
            with self.assertRaisesRegex(ValueError, "content differs from the pinned source inventory"):
                verify_vendor(root, expected_revision)

    @unittest.skipUnless(shutil.which("git"), "additional checkout check requires Git")
    def test_valid_git_metadata_is_checked_in_addition_to_content(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            vendor = root / "vendor/zebra"
            vendor.mkdir(parents=True)
            (vendor / "consensus.rs").write_text("unchanged between two commits\n")

            def git(*args):
                command = ["git", "-C", str(vendor), "-c", "user.name=Source test", "-c", "user.email=source@example.invalid",
                           "-c", "commit.gpgSign=false", "-c", "core.hooksPath=/dev/null", *args]
                return subprocess.check_output(command, text=True, stderr=subprocess.PIPE).strip()

            git("init", "--quiet")
            git("add", "consensus.rs")
            git("commit", "--quiet", "-m", "pinned")
            expected_revision = git("rev-parse", "HEAD")
            count, content = vendor_content(vendor)
            (root / PIN).parent.mkdir()
            pin = {"schemaVersion": 1, "revision": expected_revision, "fileCount": count, "contentSha256": content}
            (root / PIN).write_text(json.dumps(pin))
            self.assertEqual(verify_vendor(root, expected_revision), pin)
            # A real separate Git directory and a real linked worktree both
            # carry pointer files, but neither pointer participates in identity.
            git("init", "--quiet", "--separate-git-dir", str(root / "admin.git"))
            self.assertEqual(verify_vendor(root, expected_revision), pin)
            worktree = root / "worktree"
            git("worktree", "add", "--quiet", "--detach", str(worktree), expected_revision)
            package = root / "package"
            (package / "vendor").mkdir(parents=True)
            (package / "vendor/zebra").symlink_to(worktree, target_is_directory=True)
            (package / PIN).parent.mkdir()
            shutil.copyfile(root / PIN, package / PIN)
            self.assertEqual(verify_vendor(package, expected_revision), pin)
            git("commit", "--quiet", "--allow-empty", "-m", "another revision")
            with self.assertRaisesRegex(ValueError, "Git revision differs from the pinned revision"):
                verify_vendor(root, expected_revision)

            # A Gitless package must fetch the pin, not the current tip, and
            # must reject unavailable or inconsistent contents before install.
            exported = root / "exported"
            (exported / PIN).parent.mkdir(parents=True)
            (exported / PIN).write_text(json.dumps({**pin, "contentSha256": "0" * 64}))
            with self.assertRaisesRegex(ValueError, "content differs from the pinned source inventory"):
                provision_vendor(exported, str(vendor))
            self.assertFalse((exported / "vendor/zebra").exists())
            shutil.copyfile(root / PIN, exported / PIN)
            provision_vendor(exported, str(vendor))
            self.assertFalse((exported / "vendor/zebra/.git").exists())
            self.assertEqual(verify_vendor(exported, expected_revision), pin)

    @unittest.skipUnless(shutil.which("git"), "export provisioning requires Git")
    def test_empty_export_publishes_only_the_verified_tree(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            repository = base / "upstream"
            repository.mkdir()
            source = repository / "consensus.rs"
            source.write_bytes(b"pinned content\n")
            git = ["git", "-C", str(repository), "-c", "user.name=Source test", "-c", "user.email=source@example.invalid",
                   "-c", "commit.gpgSign=false", "-c", "core.hooksPath=/dev/null"]
            subprocess.run([*git, "init", "--quiet", "--template="], check=True)
            subprocess.run([*git, "add", source.name], check=True)
            subprocess.run([*git, "commit", "--quiet", "-m", "pinned"], check=True)
            revision = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
            count, content = vendor_content(repository)
            pin = {"schemaVersion": 1, "revision": revision, "fileCount": count, "contentSha256": content}
            root = base / "export"
            vendor = root / "vendor/zebra"
            vendor.mkdir(parents=True)
            (root / PIN).parent.mkdir()

            real_run = subprocess.run

            def capture_fetch(command, **options):
                if "fetch" in command:
                    options["stderr"] = subprocess.PIPE
                return real_run(command, **options)

            for bad_pin, error in (({"revision": "1" * 40}, subprocess.CalledProcessError),
                                   ({"contentSha256": "0" * 64}, ValueError)):
                with self.subTest(bad_pin=bad_pin):
                    (root / PIN).write_text(json.dumps({**pin, **bad_pin}))
                    with patch("tools.source_identity.subprocess.run", side_effect=capture_fetch):
                        with self.assertRaises(error):
                            provision_vendor(root, str(repository))
                    self.assertEqual(list(vendor.iterdir()), [])
                    self.assertEqual(list(vendor.parent.iterdir()), [vendor])

            (root / PIN).write_text(json.dumps(pin))

            def interrupt_checkout(command, **options):
                if command[-1] == "FETCH_HEAD":
                    raise KeyboardInterrupt
                return real_run(command, **options)

            with patch("tools.source_identity.subprocess.run", side_effect=interrupt_checkout):
                with self.assertRaises(KeyboardInterrupt):
                    provision_vendor(root, str(repository))
            self.assertEqual(list(vendor.iterdir()), [])
            self.assertEqual(list(vendor.parent.iterdir()), [vendor])

            self.assertEqual(provision_vendor(root, str(repository)), pin)
            self.assertFalse((vendor / ".git").exists())
            self.assertEqual((vendor / source.name).read_bytes(), source.read_bytes())
            self.assertEqual(provision_vendor(root, "unused-repository"), pin)
            (vendor / source.name).write_bytes(b"user-modified\n")
            with self.assertRaisesRegex(ValueError, "differs from the pinned source inventory"):
                provision_vendor(root, str(repository))
            self.assertEqual((vendor / source.name).read_bytes(), b"user-modified\n")

            symlink_export = base / "linked"
            (symlink_export / "vendor").mkdir(parents=True)
            (symlink_export / PIN).parent.mkdir()
            (symlink_export / PIN).write_text(json.dumps(pin))
            linked = symlink_export / "vendor/zebra"
            linked.symlink_to(repository, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "symbolic link"):
                provision_vendor(symlink_export, str(repository))
            self.assertTrue(linked.is_symlink())
            self.assertEqual(source.read_bytes(), b"pinned content\n")


if __name__ == "__main__":
    unittest.main()
