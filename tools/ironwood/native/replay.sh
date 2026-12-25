#!/usr/bin/env bash
# Run the preserved selected leaves with workers built by build.sh.
set -euo pipefail
if [[ $# != 3 ]]; then
    echo "usage: $0 RELOCATED_CAPSULE BUILD_SH_OUTPUT NEW_RUN_DIR" >&2
    exit 2
fi
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
capsule=$(cd "$1" && pwd)
build=$(cd "$2" && pwd)
mkdir "$3"
run=$(cd "$3" && pwd)
python3 "$here/audit.py" "$capsule"

cd "$run"
mkdir -p corpus/{blocks,controls} worker/{Campaign,MixedFixtures}
evidence="$capsule/evidence"
for name in manifest.json prefix.index.jsonl controls.index.jsonl; do
    ln -s "$evidence/historical-$name" "corpus/$name"
done
while read -r h name; do
    printf -v target 'corpus/blocks/%010d.raw' "$h"
    ln -s "$evidence/$name/block.raw" "$target"
done <<'EOF'
420 h420-ironwood-one-coinbase
421 h421-ironwood-one
422 h422-v5-orchard-multi
424 h424-v6-orchard-multi
428 h428-v6-ironwood-multi
EOF
for name in nu63-mixed-ironwood-proof-invalid nu63-fixed-circuit-v5-orchard nu63-ironwood-proof-short nu63-ironwood-proof-long; do
    ln -s "$evidence/$name/block.raw" "corpus/controls/$name.raw"
done
while read -r case origin block; do
    ln -s "$evidence/$case/acceptance.json" "worker/Campaign/$origin.json"
    ln -s "$evidence/$case/acceptance.request.json" "worker/Campaign/$origin.request.json"
    ln -s "$evidence/$case/block.raw" "worker/MixedFixtures/$block.raw"
done <<'EOF'
v7-h601-ironwood expired-09-h601 h601
v7-h602-ironwood-disabled-spends expired-14-h602 h602
split-h603-v5-orchard expired-16-h603 h603
v7-h603-orchard modern-spends-05-h603-v7 h603-v7
EOF

python3 "$here/qualify.py" --worker-artifacts worker --corpus corpus \
    --profile "$evidence/historical-profile.json" \
    --historical-acceptance "$evidence/historical-acceptance.json" \
    --historical-original "$build/target-original-historical/release/historical-canopy-reference" \
    --historical-capture "$build/target-capture-historical/release/historical-canopy-reference" \
    --v7-original "$build/target-original-v7/release/shielded-native" \
    --v7-capture "$build/target-capture-v7/release/shielded-native" \
    --v7-control "$build/target-control/release/shielded-native" --output evidence
