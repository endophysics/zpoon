#!/usr/bin/env python3
"""Run the real configuration probe after changing only its imported selector."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import offline_config, offline_exchange


def check():
    lake = os.environ.get("ZPOON_LAKE", "lake")
    with tempfile.TemporaryDirectory(prefix="zpoon-offline-policy-") as scratch:
        copied = Path(scratch) / "lean"
        shutil.copytree(ROOT / "lean", copied, ignore=shutil.ignore_patterns(".lake"))
        selector = copied / "Zcash/Upgrades/Offline.lean"
        before = selector.read_text()
        targets = ["Zcash.Header.Offline.Spec", "Zcash.Runtime.Offline.Configuration"]
        needle = "{ activeUpgrade := .nu7"
        if before.count(needle) != 1:
            raise ValueError("offline selector control could not identify the actual NU7 policy branch")
        profile = json.loads((ROOT / offline_config.PROFILE).read_bytes())
        request = Path(scratch) / "request.json"
        request.write_text(json.dumps(offline_exchange.REQUEST, separators=(",", ":")))

        def observe():
            # Elaborate the actual probe with the copied selector and dependencies.
            subprocess.run([lake, "build", *targets], cwd=copied, check=True)
            response = subprocess.check_output([lake, "env", "lean", "--run",
                                                "Zcash/Runtime/Offline/ContextProbe.lean", str(request)], cwd=copied)
            return offline_exchange.validate_response(offline_config.strict_json(response, "Lean probe output"))

        baseline = observe()
        offline_exchange.verify_observation(profile, baseline)
        selector.write_text(before.replace(needle, "{ activeUpgrade := .nu6_3"))
        changed = observe()
        if changed["deployment"] != baseline["deployment"] or changed["effective_upgrade_at_nu7"] == baseline["effective_upgrade_at_nu7"]:
            raise ValueError("recompiled policy control did not change the actual observed boundary")
        try:
            offline_exchange.verify_observation(profile, changed)
        except ValueError as error:
            if "selectors disagree" not in str(error):
                raise
        else:
            raise ValueError("live configuration agreement accepted the changed Lean selector")
        print("rejected: offline effective-policy drift (live Lean selector observation)", flush=True)


if __name__ == "__main__":
    check()
