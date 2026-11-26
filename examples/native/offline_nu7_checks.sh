#!/usr/bin/env bash
# Execute the selected configured-NU7 offline scenario. The profile is an
# explicit argument so the harness can bind it to the instantiated Zebra and
# Lean configurations before it builds a fixture, exports a declared-trusted
# seed, retains raw-byte projection and native receipts, and compares accepted
# state with a separate pinned-Zebra full-Commit observation.
set -euo pipefail

if [[ $# -ne 4 ]]; then
  echo "usage: $0 PROFILE OFFLINE_WORKER OFFLINE_CONTEXT_PROBE FRESH_OUTPUT_DIR" >&2
  exit 2
fi

repo_root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$repo_root"
exec cargo run --offline --locked --release --manifest-path crates/offline-native/Cargo.toml --example offline_checks -- "$@"
