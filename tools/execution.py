"""Run one observed native check per selected deployment/execution profile."""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from hashlib import blake2b
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

from observations import identity, seal_row, source_closure, write_report
import branch_qualification as branch
import seed_qualification as seed
import work_qualification as work_selection
from envelope_dispatch import TARGET as ENVELOPE_PROBE
from historical_capture import SessionCapture, records
from historical_nu5_evidence import (
    NU5_WRONG_HEIGHT, funded_sprout, nu5_controls, proof_provider_regression,
    zip212_coinbase,
)
from historical_nu6_evidence import qualify_ledger
from historical_nu61_evidence import observe_nu61_accounting_component, qualify_nu61_ledger
from historical_nu62_evidence import NU62_ACTIVATION, qualify_nu62_ledger
from historical_nu63_evidence import CAPABILITY_CONTROLS, qualify_nu63_ledger
from historical_nu7_evidence import FUNDING_PROFILE, PRIMARY_PROFILE, qualify_nu7_ledger, qualify_nu7_public_parameters
from historical_difficulty_qualification import (
    DRIVER as DIFFICULTY_DRIVER, FAMILY as DIFFICULTY_FAMILY, qualify_difficulty_vectors,
)
from historical_policy import (
    MAINNET_PROFILE, qualify_mainnet_funding_profiles, qualify_nu61_policy, qualify_nu61_profiles,
    qualify_nu62_policy, qualify_nu63_policy, qualify_policy,
)
from historical_pool_fold import LEAN_TARGET as POOL_FOLD_LEAN, ZEBRA_TARGET as POOL_FOLD_ZEBRA, qualify_pool_fold
from historical_effective_v2_bytes import (
    FAMILIES as EFFECTIVE_V2_FAMILIES, GATE as EFFECTIVE_V2_GATE, TARGET as EFFECTIVE_V2_PROBE,
    input_identities as effective_v2_inputs,
)
from historical_legacy_identity import (
    FAMILIES as IDENTITY_FAMILIES, GATE as IDENTITY_GATE, TARGET as IDENTITY_PROBE,
    input_identities as identity_inputs,
)
from historical_v1_bytes import (
    FAMILIES as V1_FAMILIES, GATE as V1_GATE, TARGET as V1_PROBE, input_identities as v1_inputs,
)
from historical_v1_block_bytes import (
    FAMILIES as V1_BLOCK_FAMILIES, GATE as V1_BLOCK_GATE, TARGET as V1_BLOCK_PROBE,
    input_identities as v1_block_inputs,
)
from historical_v3_bytes import (
    FAMILIES as V3_FAMILIES, GATE as V3_GATE, TARGET as V3_PROBE, input_identities as v3_inputs,
)
from historical_v3_signature_digest import (
    FAMILIES as ZIP143_FAMILIES, GATE as ZIP143_GATE, TARGET as ZIP143_PROBE, input_identities as zip143_inputs,
)
from historical_v4_bytes import (
    FAMILIES as V4_FAMILIES, GATE as V4_GATE, TARGET as V4_PROBE, input_identities as v4_inputs,
)
from historical_v4_signature_digest import (
    FAMILIES as ZIP243_FAMILIES, GATE as ZIP243_GATE, TARGET as ZIP243_PROBE, input_identities as zip243_inputs,
)
from historical_v5_bytes import (
    FAMILIES as V5_FAMILIES, GATE as V5_GATE, TARGET as V5_PROBE, input_identities as v5_inputs,
)
from historical_v5_digests import (
    FAMILIES as ZIP244_FAMILIES, GATE as ZIP244_GATE, TARGET as ZIP244_PROBE, input_identities as zip244_inputs,
)
from historical_mixed_block_commitments import (
    ACCOUNTING_PROBE as POOL_ACCOUNTING_PROBE, ACCOUNTING_SOURCE as POOL_ACCOUNTING_SOURCE,
    ACTION_CONTEXT_GENERATOR, ACTION_PRIMITIVES, ACTION_WITNESS,
    FAMILIES as MIXED_FAMILIES, GATE as MIXED_GATE, TARGET as MIXED_PROBE, ZEBRA_TARGET as MIXED_ZEBRA,
    input_identities as mixed_inputs,
)
from historical_v6_bytes import (
    FAMILIES as V6_FAMILIES, GATE as V6_GATE, TARGET as V6_PROBE, ZEBRA_TARGET as V6_ZEBRA,
    input_identities as v6_inputs,
)
from historical_v6_digests import (
    FAMILIES as ZIP229_FAMILIES, GATE as ZIP229_GATE, GENUINE as ZIP229_GENUINE, TARGET as ZIP229_PROBE,
    input_identities as zip229_inputs,
)
from history_mmr_qualification import FAMILIES as HISTORY_FAMILIES, GATE as HISTORY_GATE, TARGET as HISTORY_COMPONENT
from historical_note_tree_qualification import FAMILIES as NOTE_TREE_FAMILIES, GATE as NOTE_TREE_GATE, TARGET as NOTE_TREE_COMPONENT
from history_worker_recovery import FAILURES as HISTORY_WORKER_FAILURES, FAMILY as HISTORY_WORKER_RECOVERY
from utxo_provenance_component import FAMILIES as UTXO_FAMILIES, GATE as UTXO_GATE, TARGET as UTXO_COMPONENT
import script_sigops_qualification as sigops
import script_vm_qualification as script_vm
import sapling_tree_qualification as sapling_tree
import utxo_provenance_execution as utxo_history
import nu8_capability_qualification as nu8
import sapling_qualification as sapling
import ironwood_recovery_qualification as recovery
import offline_exchange
from qualification import CATALOG_TESTS


class InvalidObservation(ValueError):
    pass

BYTE_COMPONENTS = {
    V1_GATE: (V1_PROBE, v1_inputs),
    V1_BLOCK_GATE: (V1_BLOCK_PROBE, v1_block_inputs),
    EFFECTIVE_V2_GATE: (EFFECTIVE_V2_PROBE, effective_v2_inputs),
    V3_GATE: (V3_PROBE, v3_inputs),
    V4_GATE: (V4_PROBE, v4_inputs),
    V5_GATE: (V5_PROBE, v5_inputs),
    ZIP244_GATE: (ZIP244_PROBE, zip244_inputs),
    MIXED_GATE: (MIXED_PROBE, mixed_inputs),
    V6_GATE: (V6_PROBE, v6_inputs),
    ZIP229_GATE: (ZIP229_PROBE, zip229_inputs),
    IDENTITY_GATE: (IDENTITY_PROBE, identity_inputs),
    ZIP143_GATE: (ZIP143_PROBE, zip143_inputs),
    ZIP243_GATE: (ZIP243_PROBE, zip243_inputs),
}
COMPONENT_BACKENDS = {
    IDENTITY_GATE: {"sha-backend": "sha256-batch", "zebra-merkle": "zebra-merkle-observe"},
    ZIP143_GATE: {"blake-backend": "blake2b256-batch", "zebra-zip143": "zip143-zebra-observe"},
    ZIP243_GATE: {"blake-backend": "blake2b256-batch", "zebra-zip243": "zip243-zebra-observe"},
    V5_GATE: {"zebra-v5": "v5-zebra-observe", "sha-backend": "sha256-batch"},
    ZIP244_GATE: {"blake-backend": "blake2b256-batch", "zebra-zip244": "zip244-zebra-observe"},
    ZIP229_GATE: {"blake-backend": "blake2b256-batch", "zebra-zip229": "zip229-zebra-observe"},
    MIXED_GATE: {"sha-backend": "sha256-batch", "blake-backend": "blake2b256-batch"},
    sigops.GATE: {"sha-backend": "sha256-batch", "blake-backend": "blake2b256-batch"},
    script_vm.GATE: {"sha-backend": "sha256-batch", "blake-backend": "blake2b256-batch"},
    sapling_tree.GATE: {"sha-backend": "sha256-batch", "blake-backend": "blake2b256-batch"},
    sapling.GATE: {"sha-backend": "sha256-batch", "blake-backend": "blake2b256-batch"},
    recovery.GATE: {"sha-backend": "sha256-batch", "blake-backend": "blake2b256-batch"},
}
OFFLINE_NATIVE_COMPONENTS = {MIXED_GATE: MIXED_ZEBRA, V6_GATE: V6_ZEBRA, ZIP229_GATE: ZIP229_GENUINE,
                             sigops.GATE: sigops.NATIVE, script_vm.GATE: script_vm.NATIVE}

HISTORY_BACKEND = "blake2b256-batch"
HISTORY_BACKEND_ENV = "ZPOON_HISTORY_BLAKE2B"
HISTORY_STAGE_MODE = "zip221-checked-v1"
HISTORY_EPOCHS = (
    ("heartwood", 1, 0xf5b9230b), ("canopy", 1, 0xe9ff75a6),
    ("nu5", 2, 0xc2d6d0b4), ("nu6", 2, 0xc8e71055), ("nu6_1", 2, 0x4dec4df0),
    ("nu6_2", 2, 0x5437f330), ("nu6_3", 3, 0x37a5165b), ("nu7", 3, 0x77190ad9),
)

SAPLING_RECOVERY_GATE = "sapling-coinbase-recovery"
SAPLING_RECOVERY_FAMILIES = {
    "sapling-recovery-native-v5", "sapling-recovery-native-v6", "sapling-recovery-wrong-ovk",
    "sapling-recovery-absence", "sapling-recovery-association", "sapling-recovery-late-check",
    "sapling-recovery-continuation", "sapling-recovery-branch", "sapling-recovery-reference",
    "sapling-recovery-mutations", "sapling-recovery-transport", "sapling-recovery-native-comparison",
    "sapling-recovery-downstream", "sapling-recovery-build-provenance",
}

CONTROL_GATES = {
    SAPLING_RECOVERY_GATE: {"families": SAPLING_RECOVERY_FAMILIES,
        "assessment": {"roles": ["feature behavior", "formal contract/integrity", "native boundary/conformance", "harness/evidence reliability"],
                       "prerequisites": "authority, corpus, recovery fixtures, selected contract and built Lean/native providers",
                       "domain": "selected historical Sapling coinbase recovery V5/V6 cases",
                       "observation": "bound original requests, native and staged results, mutation and transport refusals"}},
    branch.GATE: {"families": branch.FAMILIES,
        "assessment": {"roles": ["feature behavior", "formal contract/integrity", "native boundary/conformance", "harness/evidence reliability"],
                       "prerequisites": "issued Script VM authority, configured NU7 corpus, selected contract and built actors",
                       "domain": "selected complete-state branch operations and activation boundaries",
                       "observation": "named branch, lifecycle, native-state and mutation cases"}},
    seed.GATE: {"families": seed.FAMILIES},
    work_selection.GATE: {"families": work_selection.FAMILIES,
        "assessment": {"roles": ["feature behavior", "formal contract/integrity", "native boundary/conformance", "harness/evidence reliability"],
                       "prerequisites": "issued Script VM authority, selected contract and built selection actors",
                       "domain": "selected eligible checked histories and cross-activation greatest-work selection",
                       "observation": "selection, complete state, lifecycle, dependency audit and mutation cases"}},
    sigops.GATE: {"families": sigops.FAMILIES,
        "assessment": {"roles": ["feature behavior", "formal contract/integrity", "native boundary/conformance", "harness/evidence reliability"],
                       "prerequisites": "selected corpora, source/native inputs and Lean and native providers",
                       "domain": "registered bounded historical Script sigops routes and wire cases",
                       "observation": "source and native counts, route execution, wire, mutants and evidence refusals"}},
    script_vm.GATE: {"families": script_vm.FAMILIES,
        "assessment": {"roles": ["feature behavior", "formal contract/integrity", "native boundary/conformance", "harness/evidence reliability"],
                       "prerequisites": "selected corpora, built Lean VM and native providers",
                       "domain": "registered historical and modern Script execution and signing cases",
                       "observation": "VM results and signature context, native observations, mutations and dependency controls"}},
    sapling_tree.GATE: {"families": sapling_tree.FAMILIES},
    HISTORY_GATE: {"families": HISTORY_FAMILIES},
    NOTE_TREE_GATE: {"families": NOTE_TREE_FAMILIES},
    sapling.GATE: {"families": sapling.FAMILIES},
    recovery.GATE: {"families": recovery.FAMILIES},
    UTXO_GATE: {"families": UTXO_FAMILIES},
    utxo_history.GATE: {"families": utxo_history.FAMILIES},
    nu8.GATE: {"families": nu8.FAMILIES},
    "catalog-integrity": {"families": {"catalog-structural"},
        "assessment": {"roles": ["feature behavior", "formal contract/integrity", "harness/evidence reliability"],
                       "prerequisites": "selected Python and dependencies used by registered control scripts",
                       "domain": "registered catalog-integrity unittest controls",
                       "observation": "discovered and executed test identities and registered mandatory identities"}},
    "lean-integrity": {"families": {"elaborated-mutations"},
        "assessment": {"roles": ["formal contract/integrity", "harness/evidence reliability"],
                       "prerequisites": "working selected Lean toolchain and pristine elaborated baseline",
                       "domain": "registered elaborated mutation controls",
                       "observation": "exact named mutation rejections and unchanged proof control"}},
    "historical-retention": {"families": {"fast-parity", "canopy-parity", "nu6-parity", "nu63-parity", "handoff-mismatch"}},
    "linux-supervisor": {"families": {"whole-job-supervision"}},
    "mainnet-preflight-fixtures": {"families": {"mainnet-adapter-close-fixtures"},
        "assessment": {"roles": ["harness/evidence reliability"],
                       "prerequisites": "selected Python interpreter and local process support",
                       "domain": "adapter close acknowledgement, timeout, unsolicited output and exit cases",
                       "observation": "registered subprocess lifecycle test identities and outcomes"}},
    "historical-adversarial": {"families": {"independent-component-cases", "implementation-mutations",
                                           "coupled-mutations", "native-boundary-mutations",
                                           "evidence-consumer-controls", "oracle-expectation-controls",
                                           "zebra-v4-nullifier-uniqueness", "source-domain-mutations",
                                           "profile-validation-mutations", "compiled-difficulty-countermodels"}},
    V1_GATE: {"families": V1_FAMILIES},
    V1_BLOCK_GATE: {"families": V1_BLOCK_FAMILIES},
    EFFECTIVE_V2_GATE: {"families": EFFECTIVE_V2_FAMILIES},
    V3_GATE: {"families": V3_FAMILIES},
    V4_GATE: {"families": V4_FAMILIES},
    V5_GATE: {"families": V5_FAMILIES},
    ZIP244_GATE: {"families": ZIP244_FAMILIES},
    MIXED_GATE: {"families": MIXED_FAMILIES},
    V6_GATE: {"families": V6_FAMILIES},
    ZIP229_GATE: {"families": ZIP229_FAMILIES},
    IDENTITY_GATE: {"families": IDENTITY_FAMILIES},
    ZIP143_GATE: {"families": ZIP143_FAMILIES},
    ZIP243_GATE: {"families": ZIP243_FAMILIES},
}
LEGACY_ADAPTER = ("crates/historical-native/eras/legacy_era_adapter.cpp",
                  "crates/historical-native/eras/legacy_script_job.hpp")
CONTROL_SCRIPTS = {
    SAPLING_RECOVERY_GATE: ("tools/sapling_recovery_qualification.py", "tools/sapling_recovery_reference.py",
                           "tools/sapling_recovery_sessions.py", "tools/sapling_recovery_transport.py",
                           "tools/sapling_recovery_mutations.py", "tests/test_sapling_recovery.py",
                           "tools/sapling_recovery_build.py", "tools/sapling_recovery_native.py",
                           "tools/sapling_recovery_source.py", "tools/sapling_recovery_capsule.py",
                           "examples/downstream/SaplingRecovery.lean", "lean/Tests/ConcreteBlakeRuntime.lean",
                           "tests/test_sapling_recovery_transport.py", "tests/test_sapling_recovery_native.py",
                           "tests/test_sapling_recovery_mutations.py", "tests/test_sapling_recovery_source.py",
                           "fixtures/golden/sapling-recovery-model.json", "lean/Tests/SaplingRecoveryWitness.lean",
                           "crates/offline-native/src/historical/sapling_recovery.rs",
                           "crates/offline-native/src/historical/nu5_sapling_adapter.rs",
                           "crates/offline-native/src/historical/sapling_recovery_fixture.rs",
                           "tests/test_sapling_recovery_gate.py", "fixtures/golden/sapling-recovery-nu7-h412.json",
                           "lean/Tests/SaplingRecovery.lean",
                           "lean/Zcash/Runtime/Historical/Protocol.lean",
                           "lean/Zcash/Validation/Historical/MixedBlockValidationExec.lean",
                           "crates/offline-native/src/historical/nu5_primitives.rs",
                           "crates/offline-native/Cargo.lock", "atlas/source/source.lock.json",
                           "requirements/vendor-zebra.json", "toolchains.lock.toml"),
    branch.GATE: branch.SOURCES,
    seed.GATE: seed.SOURCES,
    work_selection.GATE: work_selection.SOURCES,
    sigops.GATE: sigops.SOURCES,
    script_vm.GATE: script_vm.SOURCES,
    sapling_tree.GATE: sapling_tree.SOURCES,
    nu8.GATE: ("tools/nu8_capability_qualification.py", "tools/nu8_native_controls.py", nu8.PROFILE,
               "crates/validation-runner/src/historical_replay/nu8_qualification.rs",
               "crates/validation-runner/src/historical_replay.rs", "crates/offline-native/src/historical/engine.rs",
               "crates/offline-native/src/historical/main.rs", "crates/offline-native/Cargo.lock",
               "lean/Tests/HistoricalNu8RawProbe.lean", "lean/Tests/HistoricalSourceDomain.lean", "lean/Tests/NU8Source.lean",
               "lean/Zcash/Runtime/Historical/MixedBlockProbe.lean", "atlas/source/source.lock.json",
               "requirements/vendor-zebra.json", "toolchains.lock.toml"),
    recovery.GATE: ("tools/ironwood_recovery_qualification.py", "tools/ironwood_recovery_reference.py",
                    "tools/ironwood_recovery_mutations.py", "tests/test_ironwood_recovery.py",
                    "tests/test_ironwood_recovery_gate.py", "lean/Tests/IronwoodRecovery.lean",
                    "lean/Tests/IronwoodRecoveryWitness.lean", "lean/Zcash/Runtime/Historical/Protocol.lean",
                    "lean/Zcash/Runtime/Historical/MixedBlockProbe.lean",
                    "lean/Zcash/Validation/Historical/MixedBlockValidationExec.lean",
                    "lean/Zcash/Chain/Historical/IronwoodRecoveryProofs.lean",
                    *(f"lean/Zcash/Pools/Orchard/Recovery/{name}.lean"
                      for name in ("Types", "Spec", "Exec", "Replay", "Proofs", "ReplayProofs")),
                    *(f"lean/Zcash/Validation/Historical/IronwoodRecovery{name}.lean"
                      for name in ("Spec", "Exec", "Proofs", "Ownership")),
                    *(f"crates/offline-native/src/historical/{name}.rs" for name in
                      ("nu5_primitives", "ironwood_recovery", "nu5_fixture", "nu63_fixture", "action_context_fixture",
                       "ironwood_context_fixture")),
                    "crates/offline-native/Cargo.lock", "atlas/source/source.lock.json", "requirements/vendor-zebra.json"),
    sapling.GATE: ("tools/sapling_qualification.py", "tools/sapling_evidence.py", "tools/sapling_context.py",
                   "tools/sapling_components.py", "tools/sapling_replay.py", "tools/sapling_omissions.py",
                   "tools/sapling_boundary.py", "lean/Tests/SaplingBoundary.lean",
                   "crates/offline-native/src/historical/nu5_sapling_tests.rs",
                   "vendor/zebra/zebra-consensus/src/primitives/sapling.rs",
                   "tools/sapling_reference.py", "tools/sapling_relation_reference.py",
                   "tools/sapling_balance_reference.py", "tests/test_sapling_balance.py",
                   "lean/Zcash/Pools/Sapling/Statement/Balance.lean",
                   "lean/Zcash/Validation/Historical/SaplingBalanceSpec.lean",
                   "lean/Zcash/Validation/Historical/SaplingBalanceProofs.lean",
                   "lean/Zcash/Chain/Historical/SaplingBalanceProofs.lean",
                   "lean/Tests/SaplingBalance.lean", "lean/Tests/SaplingBalancePremises.lean",
                   "lean/Zcash/Runtime/Historical/MixedBlockProbe.lean",
                   "crates/offline-native/src/historical/nu5_fixture.rs",
                   "crates/offline-native/src/historical/nu62_fixture.rs",
                   "crates/offline-native/src/historical/nu63_fixture.rs",
                   "tests/test_sapling_evidence.py", "tests/test_sapling_context.py",
                   "lean/Zcash/Pools/Sapling/Statement/Spec.lean", "lean/Zcash/Pools/Sapling/Statement/Coordinates.lean",
                   "lean/Zcash/Validation/Historical/SaplingPlanSpec.lean",
                   "lean/Tests/SaplingStatement.lean", "lean/Zcash/Validation/Historical/SaplingAuthorizationExec.lean",
                   "lean/Zcash/Validation/Historical/SaplingAuthorizationProofs.lean",
                   "crates/offline-native/src/historical/nu5_primitives.rs",
                   "crates/offline-native/src/historical/nu5_sapling_adapter.rs",
                   "crates/offline-native/src/historical/action_context_fixture.rs",
                   "crates/offline-native/Cargo.lock", "atlas/source/source.lock.json", "requirements/vendor-zebra.json"),
    NOTE_TREE_GATE: ("tools/historical_note_tree_qualification.py", "tools/historical_note_tree_reference.py",
                     "tools/note_tree_semantic_mutations.py", "tools/note_tree_wire_controls.py",
                     "tools/v5_wire_mutations.py", "tools/lean_header.py", "tools/lean_artifacts.py",
                     "tools/note_tree_schedule.py",
                     "tools/note_tree_occurrence_controls.py", "tools/mixed_block_cases.py",
                     "lean/Tests/NoteTreeDependencies.lean",
                     "lean/Tests/NoteTreeComponent.lean", "crates/offline-native/src/historical/note_tree_probe.rs",
                     "crates/offline-native/Cargo.lock", "atlas/source/source.lock.json", "requirements/vendor-zebra.json"),
    UTXO_GATE: ("tools/utxo_provenance_component.py", "tools/utxo_provenance_evidence.py",
                "tools/utxo_provenance_reference.py", "tests/utxo_provenance_controls.py",
                "tests/utxo_provenance_inventory_controls.py", "tools/utxo_provenance_requirements.py",
                "tools/utxo_provenance_execution.py", "requirements/model.json",
                "tools/mixed_block_cases.py", "tools/mixed_block_reference.py", "tools/zip244_reference.py",
                "tools/zip229_reference.py", "tools/historical_mutation.py", "profiles/configured-regtest-nu5.json",
                "lean/Tests/UtxoProvenance.lean", "lean/Tests/UtxoProvenanceSource.lean"),
    utxo_history.GATE: ("tools/utxo_provenance_execution.py", utxo_history.PROVIDER,
                        "tools/utxo_provenance_evidence.py", "tools/utxo_provenance_reference.py",
                        "tools/historical_capture.py", "tools/mixed_block_cases.py", "tools/mixed_block_reference.py",
                        "tools/historical_mixed_block_commitments.py", "tools/historical_note_tree_reference.py",
                        "tools/note_tree_schedule.py", "tools/mixed_block_context.py",
                        "tools/zip244_reference.py", "tools/zip229_reference.py", "tests/utxo_provenance_controls.py",
                        "tools/utxo_provenance_requirements.py", "tools/utxo_provenance_keyed_controls.py",
                        "tools/utxo_provenance_structural.py", "tools/utxo_provenance_reset.py", "tools/historical_mutation.py",
                        "requirements/current-contract.json",
                        "lean/Tests/UtxoMixedExecution.lean",
                        "lean/Zcash/Runtime/Historical/NoteTree.lean",
                        *(f"profiles/{name}.json" for name in utxo_history.PROFILES)),
    HISTORY_GATE: ("tools/history_mmr_qualification.py", "tools/historical_nu63_evidence.py",
                   "tools/historical_history_evidence.py", "tests/historical_history_evidence_controls.py",
                   "tests/history_mmr_component.py", "tests/history_reference_controls.py",
                   "tests/history_stage_runtime_controls.py", "lean/Tests/HistoryMmrComponent.lean",
                   "lean/Tests/HistoryStagedRuntime.lean", "crates/zebra-oracle/src/bin/blake2b256-batch.rs",
                   "lean/Tests/HistorySourceControls.lean", "lean/Tests/WireV1BlockFixtures.lean",
                   "tools/historical_mutation.py", "lean/Zcash/Commitments/History/NodeSpec.lean",
                   "lean/Zcash/Commitments/History/NodeProofs.lean",
                   "lean/Tests/HistoryNumericControls.lean", "tools/history_numeric_expectations.py",
                   "tools/history_source_expectations.py", "tools/history_review_evidence.py",
                   "tests/history_review_evidence_controls.py",
                   "Cargo.lock", "atlas/source/source.lock.json"),
    "catalog-integrity": (*(f"tests/{name}" for name in CATALOG_TESTS), "tools/historical_review_capsule.py",
                          "tools/qualification.py", "tools/source_inventory.py", "tools/native_semantics.py",
                          "tools/shielded_witness_history.py", "tools/shielded_witness_reference.py",
                          "tools/shielded_witness_controls.py", "profiles/configured-regtest-nu63.json",
                          "tools/lifecycle_controls.py", "tools/lifecycle_history.py", "tools/lifecycle_notes.py",
                          "crates/offline-native/examples/lifecycle_notes.rs", "examples/public/LifecycleClient.lean",
                          "examples/public/LifecycleFormal.lean", "tools/lifecycle_review.py", "tools/lifecycle_actors.py",
                          "tools/concrete_sha_qualification.py", "tools/concrete_sha_vectors.py",
                          "tools/concrete_sha_script.py", "tools/concrete_sha_history.py", "tools/sha_review.py",
                          "fixtures/sha256/SHA256ShortMsg.rsp", "fixtures/sha256/openssl-reference.json", "toolchains.lock.toml",
                          "tools/historical_script_mutations.py", "tools/script_sigops_mutations.py",
                          "tools/historical_mutation.py", "crates/historical-native/eras/legacy_era_adapter.cpp",
                          "tools/seed_distribution.py", "tools/review_transport.py", "tools/script_vm_capsule.py",
                          "tools/lean_header.py", "tools/lean_artifacts.py", "tools/concrete_blake_build.py",
                          "tools/blake2b256_controls.py", "fixtures/golden/blake2b256.json",
                          "tools/zip_source.py", "atlas/source/source.lock.json", "atlas/source/source-manifest.json",
                          "tools/note_tree_schedule.py", "tools/note_tree_wire_controls.py",
                          "tools/historical_note_tree_qualification.py", "fixtures/historical/note-tree-traces.json.gz"),
    "lean-integrity": ("tests/lean_integrity_mutations.py", "tests/offline_policy_drift.py",
                       "tools/qualification.py", "tools/upgrade_identities.py",
                       "tools/lean_header.py", "tools/module_audits.py", "tools/integrity.py",
                       "lean/Zcash/Meta/IntegrityExport.lean",
                       "tests/upgrade_identity_lean_controls.py"),
    "historical-retention": ("tests/historical_retention.py",),
    "linux-supervisor": ("tests/measure_mainnet_stage_regressions.py", "scripts/measure_mainnet_stage.py"),
    "mainnet-preflight-fixtures": ("tests/mainnet_canopy_preflight_regressions.py", "scripts/preflight_mainnet_canopy.py"),
    V1_GATE: ("tools/historical_v1_bytes.py", "tools/legacy_v1_cases.py", "lean/Tests/WireV1Cases.lean",
              "lean/Tests/WireV1Native.lean", *LEGACY_ADAPTER,
              "crates/historical-native/eras/transaction_projection.hpp"),
    V1_BLOCK_GATE: ("tools/historical_v1_block_bytes.py", "lean/Tests/WireV1BlockNative.lean",
                    "tools/legacy_v1_block_cases.py", "tools/legacy_v1_cases.py",
                    "profiles/zcash-historical-mainnet-v2.json",
                    "profiles/zcash-historical-fixed-sprout-regtest-v1.json",
                    *LEGACY_ADAPTER,
                    "crates/historical-native/eras/transaction_projection.hpp"),
    EFFECTIVE_V2_GATE: ("tools/historical_effective_v2_bytes.py", "tools/effective_v2_cases.py",
                        "tools/sprout_cases.py",
                        "lean/Tests/WireEffectiveV2Native.lean",
                        "lean/Tests/WireSproutNative.lean",
                        "lean/Tests/WireEffectiveV2.lean", "lean/Tests/WireSproutAmountAndProofPrefix.lean",
                        "lean/Tests/WireLegacy.lean", "lean/Tests/WireLegacyBlock.lean",
                        "lean/Tests/WireLegacyFixtures.lean", "lean/Tests/WireLegacyProjection.lean",
                        "profiles/zcash-historical-mainnet-v2.json",
                        "profiles/zcash-historical-fixed-sprout-regtest-v1.json",
                        *LEGACY_ADAPTER,
                        "crates/historical-native/eras/transaction_projection.hpp"),
    V3_GATE: ("tools/historical_v3_bytes.py", "tools/v3_cases.py", "tools/sprout_cases.py",
              "tools/envelope_dispatch.py", "lean/Tests/WireEnvelopeDispatch.lean",
              "lean/Tests/WireV3Native.lean", "lean/Tests/WireSproutNative.lean",
              "lean/Tests/WireV3.lean", "lean/Tests/WireEnvelope.lean",
              "profiles/zcash-historical-mainnet-v2.json",
              *LEGACY_ADAPTER,
              "crates/historical-native/eras/transaction_projection.hpp"),
    V4_GATE: ("tools/historical_v4_bytes.py", "tools/v4_cases.py", "tools/sprout_cases.py",
              "tools/v3_cases.py", "tools/envelope_dispatch.py", "lean/Tests/WireEnvelopeDispatch.lean",
              "lean/Tests/WireV4Native.lean", "lean/Tests/WireSproutNative.lean",
              "lean/Tests/WireV4.lean", "lean/Tests/WireV4Coupled.lean",
              "lean/Tests/WireSaplingV4Fields.lean", "lean/Tests/WireGroth16Sprout.lean",
              "profiles/zcash-historical-mainnet-v2.json",
              *LEGACY_ADAPTER,
              "crates/historical-native/eras/transaction_projection.hpp"),
    V5_GATE: ("tools/historical_v5_bytes.py", "tools/v5_cases.py", "tools/v5_wire_mutations.py",
              "tools/lean_header.py", "tools/lean_artifacts.py",
              "lean/Tests/WireV5Coupled.lean", "lean/Tests/WirePreV5IdentityDomain.lean",
              "lean/Zcash/Runtime/WireV5/Probe.lean", "tests/v5_comparator_controls.py",
              "lean/Zcash/Runtime/Wire/Observation.lean",
              "crates/zebra-oracle/src/bin/v5-zebra-observe.rs", "Cargo.lock",
              "atlas/source/source.lock.json", "requirements/vendor-zebra.json",
              "atlas/source/zcash-zips-source/zips/zip-0225.rst",
              "atlas/source/zcash-zips-source/zips/zip-0257.md"),
    ZIP244_GATE: ("tools/historical_v5_digests.py", "tools/zip244_reference.py", "tools/zip244_cases.py",
                  "tools/zip244_inventory.py", "tools/zip244_fault_backend.py", "tools/zip244_transport_controls.py",
                  "tools/zip244_observations.py",
                  "tools/zip244_signed_values.py", "tools/zip244_source_obligations.py",
                  "tools/zip244_admission_controls.py", "tools/zip244_prepared_controls.py",
                  "tools/zip244_mutations.py", "tools/v5_cases.py", "tests/zip244_inventory_controls.py",
                  "tools/v5_wire_mutations.py", "tools/lean_header.py", "tools/lean_artifacts.py",
                  "tests/v5_zip244_reference.py",
                  "tests/zip244_semantic_obligations.py",
                  "tests/zip244_prepared_controls.py",
                  "tests/zip244_transport_controls.py",
                  "lean/Tests/Zip244History.lean", "lean/Tests/Zip244Coupled.lean",
                  "lean/Zcash/Validation/Historical/V5SignatureDigestSpec.lean",
                  "lean/Zcash/Validation/Historical/V5PreparedEndpointProofs.lean",
                  "lean/Zcash/Runtime/SignatureDigest/V5Probe.lean",
                  "crates/zebra-oracle/src/bin/zip244-zebra-observe.rs",
                  "crates/zebra-oracle/src/bin/blake2b256-batch.rs", "Cargo.lock",
                  "atlas/source/source.lock.json", "requirements/vendor-zebra.json",
                  "atlas/source/zcash-zips-source/zips/zip-0244.rst"),
    MIXED_GATE: ("tools/historical_mixed_block_commitments.py", "tools/mixed_block_cases.py",
                 "tools/mixed_block_reference.py", "tools/mixed_block_context.py", "tools/mixed_block_fault_backend.py",
                 "tools/mixed_block_review_evidence.py", "tools/mixed_block_history_fault_provider.py",
                 "tools/mixed_block_common_mode.py",
                 "tools/orchard_action_mutation.py", "tools/historical_mutation.py", "tools/historical_capture.py",
                 "tools/historical_note_tree_reference.py", "lean/Zcash/Runtime/Historical/NoteTree.lean",
                 "tools/note_tree_schedule.py", "tests/mixed_block_context_regressions.py",
                 "tools/cross_pool_accounting_evidence.py", "tools/cross_pool_mixed_evidence.py",
                 "tools/shielded_history_reference.py", "tools/shielded_history_evidence.py",
                 "tests/shielded_history_reference.py", "tests/shielded_history_evidence.py",
                 "tools/checked_shielded_history.py", "tools/shielded_history_adequacy.py",
                 "lean/Tests/ShieldedHistoryAdequacy.lean",
                 "lean/Zcash/Runtime/Historical/Protocol.lean", "crates/offline-native/src/historical/snapshot.rs",
                 "lean/Tests/CrossPoolAccountingSource.lean", "lean/Tests/CrossPoolAccounting.lean",
                 "tools/orchard_action_evidence.py", "tools/orchard_action_reference.py",
                 "tools/orchard_action_witness.py", "tools/orchard_action_prepared.py", "tools/orchard_action_omission.py",
                 "tools/qualification_concurrency.py",
                 "tests/orchard_action_reference.py",
                 "tools/orchard_action_context.py", "tools/orchard_action_relation.py",
                 "tools/orchard_action_wiring_mutation.py", "tools/orchard_action_balance_mutation.py",
                 "tests/orchard_action_context.py", "tests/orchard_action_prepared.py",
                 "tests/orchard_action_omission.py", "tests/orchard_action_relation.py",
                 "tests/orchard_action_omission_rehearsal_controls.py", "tests/orchard_action_omission_fast_harness.py", "tests/orchard_action_omission_receipt_rehearsal.py",
                 "lean/Tests/OrchardActionReplay.lean", "lean/Tests/OrchardActionBalanceCorrections.lean",
                 "lean/Tests/OrchardActionStatement.lean", "lean/Tests/OrchardActionConsumers.lean",
                 "lean/Zcash/Pools/Orchard/Statement/Spec.lean", "lean/Zcash/Pools/Orchard/Statement/Balance.lean",
                 "lean/Zcash/Validation/Historical/ActionAuthorizationSpec.lean",
                 "lean/Zcash/Validation/Historical/ActionAuthorizationExec.lean",
                 "lean/Zcash/Validation/Historical/ActionAuthorizationProofs.lean",
                 "lean/Zcash/Validation/Historical/ActionAuthorizationOwnership.lean",
                 "lean/Zcash/Chain/Historical/ActionCompositionProofs.lean",
                 "crates/offline-native/examples/orchard_action_witness.rs",
                 "crates/offline-native/examples/orchard_action_primitives.rs",
                 "crates/offline-native/src/historical/nu5_fixture.rs", "crates/offline-native/src/historical/nu63_fixture.rs",
                 "crates/offline-native/src/historical/nu5_action_tests.rs",
                 "crates/offline-native/src/historical/nu5_primitives.rs",
                 "lean/Tests/CrossPoolDependencies.lean",
                 "lean/Zcash/Accounting/PoolEffects/Spec.lean",
                 "lean/Zcash/Validation/Historical/PoolEffectsSpec.lean",
                 "lean/Zcash/Validation/Historical/PoolEffectsProofs.lean",
                 "lean/Zcash/Validation/Historical/PoolStateEffectsSpec.lean",
                 "lean/Zcash/Validation/Historical/PoolStateEffectsProofs.lean",
                 "lean/Zcash/Validation/Historical/PoolReceiptOwnership.lean",
                 "lean/Zcash/Chain/Historical/PoolLedgerSpec.lean",
                 "lean/Zcash/Chain/Historical/PoolCompositionProofs.lean",
                 "tools/mixed_block_mutations.py", "tools/zip244_reference.py", "tools/zip229_reference.py",
                 "tools/v5_wire_mutations.py", "tools/lean_header.py", "tools/lean_artifacts.py",
                 "tests/mixed_block_reference_controls.py",
                 "tests/mixed_block_integrity.py", "tests/mixed_block_runner_controls.py",
                 "tests/mixed_block_context_regressions.py",
                 "tests/cross_pool_accounting_evidence.py", "tests/cross_pool_mixed_evidence.py",
                 "lean/Tests/MixedAuthorizationTrees.lean",
                 "lean/Tests/MixedBlockMutations.lean",
                 "lean/Tests/MixedBlockCommonMode.lean", "lean/Tests/MixedBlockSha256d.lean",
                 "lean/Zcash/Runtime/Historical/MixedBlockProbe.lean",
                 "tools/v6_reference.py", "tools/v5_cases.py",
                 "crates/offline-native/src/bin/mixed-block-zebra-observe.rs"),
    V6_GATE: ("tools/historical_v6_bytes.py", "tools/v6_reference.py", "tools/v6_cases.py",
              "tools/v6_writer_cases.py", "tools/mixed_block_reference.py", "tools/v5_cases.py",
              "tools/v6_wire_mutations.py", "tools/v6_mutation_evidence.py", "tools/v5_wire_mutations.py",
              "tools/lean_header.py", "tools/lean_artifacts.py",
              "tests/v6_original_reference_controls.py", "tests/v6_original_runner_controls.py",
              "lean/Tests/WireV6Mutations.lean",
              "lean/Zcash/Runtime/WireV6/Probe.lean", "lean/Zcash/Runtime/Wire/Observation.lean",
              "crates/offline-native/Cargo.toml", "crates/offline-native/src/bin/v6-zebra-observe.rs"),
    ZIP229_GATE: ("tools/historical_v6_digests.py", "tools/zip229_reference.py", "tools/zip229_cases.py",
                  "tools/zip229_inventory.py", "tools/zip229_genuine.py", "tools/zip229_occurrence_controls.py",
                  "tools/zip229_observation_controls.py", "tools/zip229_mutations.py", "tools/zip229_prepared_observations.py",
                  "tools/v5_wire_mutations.py", "tools/lean_header.py", "tools/lean_artifacts.py",
                  "tools/zip229_transport_controls.py", "tools/zip244_fault_backend.py", "tools/zip244_observations.py",
                  "tools/v6_reference.py", "tools/v6_cases.py", "tools/historical_v5_digests.py",
                  "crates/zebra-oracle/src/bin/zip229-zebra-observe.rs",
                  "crates/zebra-oracle/src/bin/blake2b256-batch.rs",
                  "crates/offline-native/src/bin/zip229-genuine-observe.rs",
                  "lean/Zcash/Runtime/SignatureDigest/V6Probe.lean", "lean/Tests/Zip229Prepared.lean",
                  "lean/Tests/Zip229Mutations.lean", "lean/Tests/Zip229ModeApplications.lean", "lean/Tests/WireV6Mutations.lean"),
    IDENTITY_GATE: ("tools/historical_legacy_identity.py", "tools/legacy_v1_block_cases.py",
                    "tools/legacy_identity_cases.py",
                    "tools/effective_v2_cases.py", "tools/v3_cases.py", "tools/v4_cases.py",
                    "lean/Zcash/Runtime/LegacyIdentity/Probe.lean", "lean/Zcash/Runtime/LegacyIdentity/Sha256.lean",
                    "crates/zebra-oracle/src/bin/sha256-batch.rs", "crates/zebra-oracle/src/bin/zebra-merkle-observe.rs",
                    *LEGACY_ADAPTER,
                    "profiles/zcash-historical-mainnet-v2.json"),
    ZIP143_GATE: ("tools/historical_v3_signature_digest.py", "tools/v3_signature_digest_cases.py",
                  "tools/signature_digest_comparison.py",
                  "tools/v3_cases.py", "tools/sprout_cases.py", "lean/Tests/V3SignatureDigestCoupled.lean",
                  "lean/Zcash/Runtime/SignatureDigest/Probe.lean", "lean/Zcash/Runtime/SignatureDigest/Blake2b.lean",
                  "crates/zebra-oracle/src/bin/blake2b256-batch.rs", *LEGACY_ADAPTER,
                  "crates/zebra-oracle/src/bin/zip143-zebra-observe.rs",
                  "Cargo.lock", "atlas/source/source.lock.json", "requirements/vendor-zebra.json",
                  "vendor/zebra/zebra-test/src/zip0143.rs"),
    ZIP243_GATE: ("tools/historical_v4_signature_digest.py", "tools/v4_signature_digest_cases.py",
                  "tools/signature_digest_comparison.py", "fixtures/zip243/zip_0243_edge_cases.json",
                  "lean/Tests/V4SignatureDigestCoupled.lean", "lean/Tests/V4SignatureDigestContext.lean",
                  "lean/Zcash/Runtime/SignatureDigest/Probe.lean", "lean/Zcash/Runtime/SignatureDigest/Blake2b.lean",
                  "crates/zebra-oracle/src/bin/blake2b256-batch.rs", *LEGACY_ADAPTER,
                  "crates/zebra-oracle/src/bin/zip243-zebra-observe.rs",
                  "Cargo.lock", "atlas/source/source.lock.json", "requirements/vendor-zebra.json",
                  "vendor/zebra/zebra-test/src/zip0243.rs"),
    "historical-adversarial": ("profiles/execution.json", "tools/historical_adversarial.py", "tools/historical_cases.py",
                               "tools/historical_mutants.py", "tools/historical_mutation.py",
                               "tools/qualification_concurrency.py",
                               "tools/historical_native_mutation.py", "tools/monetary_cases.py",
                               "tools/historical_policy.py", "lean/Tests/HistoricalSourceDomain.lean",
                               "lean/Tests/HistoricalLegacyVersion.lean",
                               "lean/Tests/HistoricalLegacyVersionExecCap.lean",
                               "lean/Tests/HistoricalLegacyVersionCoupledCap.lean",
                               "lean/Tests/HistoricalCompactTarget.lean",
                               "lean/Tests/HistoricalCompactExecCap.lean",
                               "lean/Tests/HistoricalCompactCoupledCap.lean",
                               "lean/Tests/HistoricalFundingPhase.lean",
                               "lean/Tests/HistoricalFundingPhaseFixtures.lean",
                               "lean/Tests/HistoricalFundingQueryPhase.lean",
                               "lean/Tests/HistoricalFundingLateBlossom.lean",
                               "tools/historical_genesis_mutants.py", "lean/Tests/HistoricalGenesisMutationControls.lean",
                               "lean/Tests/HistoricalGenesisFixtures.lean", "lean/Tests/HistoricalGenesisWitnessAudit.lean",
                               "tools/historical_difficulty_mutants.py", "lean/Tests/HistoricalDifficultyMutationControls.lean",
                               "lean/Tests/HistoricalLegacyDifficulty.lean",
                               "lean/Tests/HistoricalDifficultyMutationFixtures.lean", "lean/Tests/HistoricalDifficultyMutationWitnessAudit.lean",
                               "lean/Tests/HistoricalDifficultyWitnessAuditControls.lean",
                               "lean/Tests/HistoricalDifficultyMutationWitnesses.lean",
                               "lean/Tests/HistoricalDifficultyMedianMutationControls.lean",
                               "lean/Tests/HistoricalDifficultyMeanCarryMutationControls.lean",
                               "tools/historical_ironwood_monetary_mutants.py", "tools/historical_ironwood_nullifier_mutants.py",
                               "tools/historical_nu7_accounting_mutants.py", "tools/historical_capture.py",
                               "tools/transition_cases.py", "tools/nullifier_cases.py",
                               "tools/historical_nullifier_reference.py",
                               "tools/legacy_v1_cases.py", "lean/Tests/WireV1Cases.lean",
                               "lean/Tests/WireEndianCoupled.lean", "lean/Tests/WireV1ProjectionCoupled.lean",
                               "lean/Tests/WireHeaderCoupled.lean", "lean/Tests/WireV1BlockCoupled.lean",
                               "lean/Tests/WireSproutCoupled.lean", "lean/Tests/WireEffectiveV2Coupled.lean",
                               "lean/Tests/WireV3Coupled.lean", "lean/Tests/WireV4Coupled.lean",
                               "lean/Tests/WirePreV5IdentityCoupled.lean", "lean/Tests/WireTransactionMerkleCoupled.lean",
                               "lean/Tests/V3SignatureDigestCoupled.lean", "lean/Tests/V4SignatureDigestCoupled.lean",
                               "tools/historical_evidence_controls.py", "requirements/model.json"),
}


def load_json(path: Path) -> dict:
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise InvalidObservation(f"duplicate JSON key {key!r}: {path}")
            result[key] = value
        return result
    data = json.loads(path.read_bytes(), object_pairs_hook=unique)
    if not isinstance(data, dict):
        raise InvalidObservation(f"expected a JSON object: {path}")
    return data


def profiles(root: Path) -> dict:
    table = load_json(root / "profiles/execution.json")
    if table.get("schemaVersion") != 1 or not isinstance(table.get("profiles"), dict):
        raise ValueError("invalid execution profile inventory")
    return table["profiles"]


def require(condition: bool, detail: str) -> None:
    if not condition:
        raise InvalidObservation(detail)


def native_counts(path: Path, mode: str) -> tuple[int, dict]:
    row = load_json(path)
    if mode == "offline":
        data = row.get("counts", {})
        completed = data.get("executed")
        require(row.get("check") == "offline_checks" and row.get("outcome") == "passed"
                and data.get("failed") == 0 and data.get("passed") == completed,
                "configured offline peer comparison or a required negative failed")
    else:
        completed = row.get("executions")
        require(row.get("check") == mode and row.get("status") == "passed" and row.get("failures") == 0,
                f"{mode}: runtime check did not issue a complete zero-failure receipt")
    require(type(completed) is int and completed > 0, f"{mode}: no applicable native check executed")
    return completed, row


def invocation_executable(path: str, executables: dict[str, dict]) -> dict:
    resolved = str(Path(path).resolve(strict=True))
    require(resolved in executables and os.access(resolved, os.X_OK),
            f"missing bound invocation executable: {resolved}")
    return executables[resolved]


def runner_workers(receipt: dict, executables: dict[str, dict] | None = None) -> dict[str, dict]:
    """Collect actual launches; if reading back, require them in the verified outer roster."""
    invoked = {}
    for worker in receipt["artifacts"]["worker_process_counts"].values():
        launches = worker["invocations"]
        require(type(launches) is int and launches >= 0, "invalid worker invocation count")
        if launches == 0:
            continue
        path, digest = worker["executable"], worker["executable_sha256"]
        require(worker["changed_identity"] is False and digest, f"missing or changing executable identity: {path}")
        actual = (identity(Path(path), executable=True) if executables is None
                  else invocation_executable(path, executables))
        require(actual["sha256"] == digest, f"runtime artifact differs from its observation: {actual['path']}")
        invoked[actual["path"]] = actual
    require(len(invoked) >= 2, "runner did not record both actual candidate and provider launches")
    return invoked


def check_offline_workers(receipt: dict, worker: dict, probe: dict) -> None:
    for role, bound in (("offline_worker", worker), ("offline_context_probe", probe)):
        observed = receipt["workers"][role]
        require(observed["path"] == bound["path"] and observed["sha256"] == bound["sha256"],
                f"offline runtime used a different {role}")


HISTORICAL_IDENTITY_FILES = ("identities.json", "identities-after.json")


def check_historical_workers(runtime: Path, receipt: dict, argv: list[str], executables: dict[str, dict],
                             *, command: str, canopy: bool, history_backend: str | None) -> None:
    observed = receipt["identities"]
    require(all(load_json(runtime / name) == observed for name in HISTORICAL_IDENTITY_FILES)
            and all(observed[key] == receipt[key] for key in ("profileId", "profileSha256")),
            "historical executable or deployment identity changed during execution")
    position = argv.index(command)
    require(position > 0, "missing historical runner in invocation")
    arguments = argv[position + 1:]
    paths = {"runner": argv[position - 1]}
    roles = {"worker": "--worker", "era": "--adapter", "legacy": "--legacy-adapter"}
    if canopy:
        roles["canopy"] = "--canopy-adapter"
    paths.update((role, arguments[arguments.index(flag) + 1]) for role, flag in roles.items())
    if history_backend is not None:
        paths["historyBlake2b"] = history_backend
    binaries = observed["binaries"]
    require(binaries.keys() == paths.keys(), "historical receipt omitted or introduced an executable role")
    for role, path in paths.items():
        bound = invocation_executable(path, executables)
        require(binaries[role] == {key: bound[key] for key in ("sha256", "bytes")},
                f"historical receipt used a different {role}")


def bound_profile(root: Path, path: Path) -> list[dict]:
    document = load_json(path)
    inputs = [identity(path)]
    for pin in document.get("dependency_locks", ()):
        locked = (root / pin["path"]).resolve(strict=True)
        require(locked.is_relative_to(root), f"lock path escapes checkout: {pin['path']}")
        info = identity(locked)
        require(info["sha256"] == pin["sha256"], f"stale profile lock {path.name}: {pin['path']}")
        inputs.append(info)
    return inputs


@dataclass(frozen=True)
class Replay:
    corpus: Path
    end: int
    retention: str
    seconds: int
    disk: int
    reserve: int
    memory: int

    def __post_init__(self) -> None:
        if self.end < 0 or self.seconds < 60 or min(self.disk, self.reserve, self.memory) <= 0:
            raise ValueError("replay requires a nonnegative endpoint, at least 60 seconds and positive budgets")


NU5_CONTROLS = {
    "nu5-wrong-branch-id",
    "nu5-forward-transparent-spend",
    "nu5-parent-root-without-auth",
    "orchard-coinbase-zero-ovk",
    "orchard-spend-proof",
    "orchard-spend-auth",
    "orchard-binding-signature",
    "orchard-unknown-anchor",
    "duplicate-orchard-nullifier",
}


def _nu5_continuity(work: Path, activation: int, end: int,
                   blocks: dict, states: dict, handoff: dict, controls: set[str]) -> dict:
    """Qualify the same original blocks, actual worker frames and compared state.

    Corpus coverage declarations and successful tips alone are not observations.
    This lane requires full raw protocol evidence.
    """
    require(end >= activation + 3, "NU5 fixture lacks three post-activation transitions")
    require(NU5_CONTROLS <= controls, "required NU5 consensus controls are missing")
    require(handoff.get("height") == activation and handoff.get("parentHash") == blocks[activation - 1]["blockHash"],
            "NU5 did not retain the compared Canopy parent at the native handoff")
    originals = {block["blockHash"]: block for height, block in blocks.items() if height >= activation}
    require(all(block["canopyFullCommitPresent"] and len(block["references"]) == 1 for block in originals.values()),
            "NU5 original blocks lack the independent continuous Zebra commit")
    projected, orchard_work, sapling_work = {}, set(), set()
    with (work / "logs/primary-modern-primitives.stdout.raw").open("rb") as frames:
        for line in frames:
            frame = json.loads(line)
            block = frame.get("block")
            if block and block["hash"] in originals:
                original = originals[block["hash"]]
                require(block["rawSha256"] == original["rawSha256"], "NU5 projection changed original raw bytes")
                projected[original["height"]] = block["transactions"]
            for receipt in frame.get("receipts", ()):
                job = receipt["job"]
                if job["kind"] in (6, 11) and receipt["ok"] and job["blockHash"] in originals:
                    original = originals[job["blockHash"]]
                    require(job["height"] == original["height"] and job["rawSha256"] == original["rawSha256"],
                            "shielded receipt is for a foreign NU5 block")
                    work_set = orchard_work if job["kind"] == 11 else sapling_work
                    work_set.add((job["height"], job["txIndex"]))
    require(set(projected) == set(range(activation, end + 1)), "original NU5 projections are incomplete")
    mixed, spends, same_block = 0, 0, 0
    sapling_formats = set()
    for height, transactions in projected.items():
        earlier = set()
        mixed += {4, 5} <= {transaction["version"] for transaction in transactions[1:]}
        for index, transaction in enumerate(transactions):
            same_block += any(item["prevHash"] in earlier for item in transaction["inputs"])
            earlier.add(transaction["hash"])
            if transaction["saplingSpends"] or transaction["saplingCommitments"]:
                require((height, index) in sapling_work, "accepted Sapling bundle lacks a bound NU5 receipt")
                sapling_formats.add(transaction["version"])
            if bundle := transaction.get("orchard"):
                require((height, index) in orchard_work, "accepted Orchard bundle lacks a bound historic verification receipt")
                spends += index != 0 and bundle["enableSpends"] and bundle["valueBalance"] > 0
    require(mixed > 0 and spends > 0, "no accepted ordinary V4/V5 mix or positive-valued Orchard spend")
    require(same_block > 0, "no accepted ordered same-block transparent spend")
    require(sapling_formats == {4, 5}, "missing V4 or V5 continuing Sapling verification")
    parent, first, final = (states[height] for height in (activation - 1, activation, end))
    require(parent["era"] == "canopy" and parent["history"]["branchId"] == 0xe9ff75a6
            and first["era"] == final["era"] == "nu5" and first["history"]["branchId"] == 0xc2d6d0b4
            and first["history"]["leafCount"] == 1 and final["history"]["leafCount"] == end - activation + 1,
            "compared snapshots lack the Canopy-to-NU5 history epoch transition")
    require(first["orchardLeafCount"] > 0 and final["orchardLeafCount"] > first["orchardLeafCount"]
            and first["orchardValueBalance"] > 0 and final["orchardValueBalance"] != first["orchardValueBalance"],
            "compared snapshots lack growing and spent Orchard state")
    final_snapshot = work / "snapshots/primary" / f"{end:010d}-accepted" / "candidate"
    for name in ("orchardAnchors", "orchardNullifiers"):
        require((final_snapshot / f"{name}.jsonl").stat().st_size > 0, f"missing compared {name} entries")
    return {"nu5-genesis-handoff": 1, "nu5-mixed-formats": mixed, "nu5-orchard-spend": spends,
            "nu5-orchard-state": final["orchardLeafCount"], "nu5-negative-controls": len(NU5_CONTROLS)}


def _history_exchanges(work: Path) -> dict[int, tuple[dict, list[dict]]]:
    capture = SessionCapture.at(work, "primary-lean")
    accepted = {}
    for sequence in capture.select_requests(lambda row: row.get("command") == "finalize"):
        request, response, _ = capture.exchange(sequence)
        frame, = records(response)
        if frame.get("outcome") == "accepted":
            height = frame["height"]
            require(height not in accepted, "duplicate accepted historical finalize frame")
            finalize, = records(request)
            accepted[height] = (frame, [receipt for receipt in finalize["receipts"] if receipt["job"]["kind"] == 9])
    return accepted


def _history_schedule(height: int, epochs: list[tuple[int, int, int]], *, append: bool) -> list[tuple]:
    epoch = next((epoch for epoch in reversed(epochs) if epoch[0] <= height), None)
    if epoch is None:
        return []
    start, version, branch = epoch
    leaves = height - start + 1
    steps = []
    if append:
        size = 1
        while (leaves - 1) & size:
            size *= 2
            steps.append(("historyCarry", (leaves - size) * 2**32 + size))
    prefix = 0
    for bit in reversed(range(leaves.bit_length())):
        size = 1 << bit
        if leaves & size:
            if prefix:
                steps.append(("historyBag", prefix + size))
            prefix += size
    steps.append(("historyRoot", leaves))
    return [(int(append), version, branch, stage, index) for stage, index in steps]


def _history_stage(event: dict, exchange: tuple[dict, list[dict]], profile_hash: str, backend: dict,
                   epochs: list[tuple[int, int, int]], previous_job: int, previous_root: str | None) -> tuple:
    response, native = exchange
    require(event["candidate"]["response"] == response,
            "staged history event does not match the retained worker finalize frame")
    stage = response.get("historyStage")
    require(isinstance(stage, dict), f"accepted finalize lacks checked history evidence at {event['height']}")
    job = stage["job"]
    height = event["height"]
    context = {key: event[key] for key in ("height", "blockHash", "parentHash", "rawSha256")}
    require(all(stage[key] == value for key, value in context.items())
            and stage["profileSha256"] == profile_hash
            and stage["mode"] == HISTORY_STAGE_MODE and stage["backend"] == backend["path"]
            and type(job) is int and previous_job < job < 2**64,
            f"missing or foreign staged history context at {height}")
    expected = _history_schedule(height - 1, epochs, append=False) + _history_schedule(height, epochs, append=True)
    rounds = stage.get("rounds")
    require(isinstance(rounds, list) and len(rounds) == len(expected),
            f"omitted, extra, or reordered history primitive work at {height}")
    parent_root, next_root = None, None
    for (phase, version, branch, role, index), round_ in zip(expected, rounds, strict=True):
        request = round_["request"]
        person = b"ZcashHistory" + branch.to_bytes(4, "little")
        message = bytes.fromhex(request["input"])
        width = 1 if role == "historyRoot" else 2
        minimum, maximum = ((147, 171), (212, 244), (277, 317))[version - 1]
        require(round_["format"] == version and round_["branchId"] == branch
                and request == {"job": job, "occurrence": phase, "stage": role, "index": index,
                                "input": message.hex(), "personalization": person.hex()}
                and minimum * width <= len(message) <= maximum * width,
                f"staged history request lost its phase, range, role, epoch, or bytes at {height}")
        digest = blake2b(message, digest_size=32, person=person).digest()
        require(round_["replies"] == [{**request, "digest": digest.hex()}],
                f"unassociated or incorrect staged history primitive reply at {height}")
        if role == "historyRoot":
            if phase == 0:
                parent_root = digest[::-1].hex()
            else:
                next_root = digest[::-1].hex()
    require(parent_root == previous_root, f"staged history reconstructed a different parent root at {height}")
    require(all(receipt["ok"] and all(receipt["job"][key] == value for key, value in context.items())
                and receipt["job"]["profileSha256"] == profile_hash for receipt in native),
            f"history receipt lost its prepared context at {height}")
    if next_root is None:
        require(not native, f"premature history construction at {height}")
    else:
        require(len(native) == 1 and native[0]["history"]["root"] == next_root
                and native[0]["history"]["branchId"] == expected[-1][2]
                and native[0]["history"]["leafCount"] == expected[-1][4],
                f"staged root differs from the native history receipt at {height}")
    return job, next_root, len(expected)


def historical_counts(work: Path, corpus: Path, profile: dict, *, full: bool, end: int,
                      compact: bool = False, nu6_policy: dict | None = None, nu61_policy: dict | None = None,
                      nu61_accounting: dict | None = None, nu62_policy: dict | None = None,
                      nu62_inherited_profile: dict | None = None,
                      nu63_policy: dict | None = None, nu7_profile: Path | None = None,
                      nu7_public: dict | None = None, history_backend: dict | None = None,
                      history_activations: dict | None = None,
                      history_document: dict | None = None) -> tuple[int, dict]:
    row = load_json(work / "qualification.json")
    corpus_manifest = load_json(corpus / "manifest.json")
    with (corpus / "prefix.index.jsonl").open("rb") as index:
        endpoint = next((entry for entry in map(json.loads, index) if entry["height"] == end), None)
    require(endpoint is not None, "historical endpoint is missing from the bound index")
    require(row.get("status") == "completed_not_promoted" and row.get("validatedThrough") == end,
            "historical report did not validate the requested endpoint")
    require(row.get("profileId") == corpus_manifest["profileId"] and row.get("profileSha256") == corpus_manifest["profileSha256"],
            "historical receipt is for a different profile")
    require((row.get("protocolRetention") == "digestOnly") == compact, "historical retention mode differs from the requested one")
    primary = -1
    last_hash = None
    compact_end = None
    comparisons: dict[int, set[str]] = {}
    controls = set()
    failure_controls = set()
    fuzz = set()
    campaigns = set()
    completed = False
    handoff_blocks = 0
    nu5_lane = profile.get("corpus") in ("nu5", "nu5-sprout") and full and not compact
    nu6_lane = profile.get("corpus") == "nu6" and full and not compact
    nu61_lane = profile.get("corpus") == "nu61" and full and not compact
    nu62_lane = profile.get("corpus") == "nu62" and full and not compact
    nu63_lane = profile.get("corpus") == "nu63" and full and not compact
    nu7_lane = profile.get("corpus") in ("nu7", "nu7-funding") and full and not compact
    modern_lane = nu5_lane or nu6_lane or nu61_lane or nu62_lane or nu63_lane or nu7_lane
    nu5_blocks, nu5_states, nu5_handoff, nu5_comparisons, nu5_controls_seen = {}, {}, {}, {}, {}
    nu6_handoff = {}
    capability_controls, nu62_receipt_poisons, nu62_receipt_context = set(), {}, None
    nu63_pool_binding, nu63_activation_binding, nu63_v5_binding = None, None, None
    envelope_only = history_backend is not None and history_document is None
    if envelope_only:
        require(not compact and history_activations is not None, "checked history requires a bound protocol capture")
        from historical_history_evidence import check_history_backend
        check_history_backend(work, history_backend)
        staged_frames = _history_exchanges(work)
        epochs = [(start, version, branch) for era, version, branch in HISTORY_EPOCHS
                  if (start := history_activations.get(era)) is not None]
        job, root, rounds, active = 0, None, 0, 0
    with (work / "events.jsonl").open("rb") as events:
        for archive_order, line in enumerate(events):
            event = json.loads(line)
            event["_archiveOrder"] = archive_order
            kind = event.get("kind")
            if event.get("lane") == "primary":
                if kind in ("genesis", "block"):
                    require(event["height"] == primary + 1, "original replay ledger is non-contiguous")
                    primary = event["height"]
                    last_hash = event["blockHash"]
                    if kind == "block":
                        require(event["candidate"]["outcome"] == "accepted" and event["references"]
                                and all(peer["outcome"] == "accepted" for peer in event["references"]),
                                "a original block failed candidate or source validation")
                        if envelope_only:
                            require(primary in staged_frames, f"missing staged history finalize at {primary}")
                            job, root, count = _history_stage(event, staged_frames.pop(primary),
                                                              corpus_manifest["profileSha256"], history_backend,
                                                              epochs, job, root)
                            rounds += count
                            active += root is not None
                        if primary == profile["canopyHeight"] and event["canopyFullCommitPresent"]:
                            handoff_blocks += 1
                        if modern_lane or history_document is not None:
                            nu5_blocks[primary] = event
                if kind == "complete_state_equal":
                    comparisons.setdefault(event["height"], set()).add(event["label"])
                    if nu5_lane and event["label"] == "accepted":
                        nu5_states[event["height"]] = event["state"]
                if kind == "complete_state_equal" and (modern_lane or history_document is not None):
                    nu5_comparisons[event["height"], event["label"]] = event
                if kind == "modern_provider_handoff" and nu5_lane:
                    require(not nu5_handoff, "duplicate NU5 provider handoff")
                    nu5_handoff = event
                if kind == "nu6_continuous_provider" and (nu6_lane or nu61_lane or nu62_lane):
                    require(not nu6_handoff, "duplicate NU6 provider transition")
                    nu6_handoff = event
                if kind in ("consensus_control", "control"):
                    require(event["observedConsensusNegative"], "non-consensus failure in a negative fixture")
                    controls.add(event["control"]["name"])
                if kind in ("consensus_control", "control", "capability_control") and modern_lane:
                    name = event["control"]["name"]
                    require(name not in nu5_controls_seen, f"repeated primary NU5 control {name}")
                    nu5_controls_seen[name] = event
                    if kind == "capability_control":
                        capability_controls.add(name)
                if kind == "randomized_consensus_fuzz":
                    require(event["observedConsensusNegative"], "re-mined control did not reject at both boundaries")
                    fuzz.add(event["name"])
                if kind == "era_fuzz_campaign" and event["iterations"] > 0:
                    campaigns.add(event["era"])
            if kind in ("historical_worker_transport_rejection", "receipt_protocol_poison",
                        "receipt_protocol_foreign_receipt", "receipt_protocol_profile_provenance"):
                failure_controls.add(event["name"])
            if kind == "receipt_protocol_poison" and event.get("name", "").startswith("nu62_orchard_receipt_"):
                nu62_receipt_poisons[event["name"]] = event
            if kind == "receipt_protocol_orchard_context":
                require(nu62_receipt_context is None, "duplicate NU6.2 Orchard receipt-context observation")
                nu62_receipt_context = event
            if kind == "receipt_protocol_nu63_pool_binding":
                require(nu63_pool_binding is None, "duplicate NU6.3 receipt/frontier observation")
                nu63_pool_binding = event
            if kind == "receipt_protocol_nu63_activation":
                require(nu63_activation_binding is None, "duplicate NU6.3 activation receipt observation")
                nu63_activation_binding = event
                failure_controls.update(row["name"] for row in event["controls"])
            if kind == "receipt_protocol_nu63_v5_restrictions":
                require(nu63_v5_binding is None, "duplicate NU6.3 V5 supplied-projection worker observation")
                nu63_v5_binding = event
                failure_controls.update(row["name"] for row in event["controls"])
            if kind == "io_progress" and event["height"] == end:
                compact_end = event["blockHash"]
            if kind == "complete":
                completed = event.get("validatedThrough") == end and event.get("status") == "completed_not_promoted"
    require(completed, "completion receipt is missing")
    if compact:
        require(compact_end == endpoint["blockHash"], "compact protocol digest ledger has the wrong endpoint")
    else:
        require(primary == end and last_hash == endpoint["blockHash"], "original validation ledger has the wrong endpoint")
    needed = {0, end} | {h for h in corpus_manifest["selectedSnapshots"] if h <= end}
    require(all("accepted" in comparisons.get(height, set()) for height in needed),
            "selected accepted-state comparisons are incomplete")
    handoff = "handoff_parent" in comparisons.get(profile["canopyHeight"] - 1, set())
    if profile.get("canopyOracle") and end >= profile["canopyHeight"]:
        require(handoff and (compact or handoff_blocks == 1), "Canopy parent comparison or first full commit absent")
    with (corpus / "controls.index.jsonl").open("rb") as expected_controls:
        expected = [case for case in map(json.loads, expected_controls) if case["parentHeight"] <= end]
    boundary_controls = [case for case in expected if case["target"].endswith("_boundary")]
    if nu63_lane:
        require({case["target"] for case in boundary_controls} == {"nu7_boundary"}
                and {case["name"] for case in boundary_controls} == CAPABILITY_CONTROLS,
                "NU6.3 corpus omits or changes the actual NU7 capability controls")
    else:
        require(not boundary_controls, "obsolete or foreign capability boundary remains declared in this corpus")
    required_capability = {case["name"] for case in boundary_controls}
    required_controls = {case["name"] for case in expected} - required_capability
    require(controls == required_controls and capability_controls == required_capability,
            f"not all selected controls executed: {sorted((required_controls | required_capability) - (controls | capability_controls))}")
    if full:
        require(controls and failure_controls, "all-era qualification did not execute required negative checks and receipt controls")
        if profile.get("fuzzRequired"):
            require(campaigns == {"sprout", "overwinter", "sapling", "blossom", "heartwood", "canopy"},
                    "full qualification did not run re-mined controls in every supported era")
    if nu62_lane:
        expected_poisons = {
            "nu62_orchard_receipt_wrong_height",
            "nu62_orchard_receipt_wrong_profileSha256",
            "nu62_orchard_receipt_wrong_parentHash",
            "nu62_orchard_receipt_wrong_rawSha256",
            "nu62_orchard_receipt_reused_pre_nu62",
        }
        require(set(nu62_receipt_poisons) == expected_poisons and isinstance(nu62_receipt_context, dict),
                "NU6.2 receipt-binding poison inventory is incomplete")
        require(all(event.get("expectedOutcome") == "operational"
                    and event.get("expectedReason") == "receipt coverage failed"
                    and event.get("rejectionStage") == "finalize_receipt_coverage"
                    and event.get("acceptedStateUnchanged") is True
                    for event in nu62_receipt_poisons.values()),
                "NU6.2 stale Orchard receipt controls did not reach receipt coverage")
        context = nu62_receipt_context.get("evidence", {})
        expected_fields = {"height", "profileSha256", "parentHash", "rawSha256"}
        response = {"schemaVersion": 2, "outcome": "operational", "reason": "receipt coverage failed"}
        field_rejections = context.get("fieldRejections")
        source, target, repair = context.get("source"), context.get("target"), context.get("repairResponse")
        require(nu62_receipt_context.get("name") == "nu62_orchard_receipt_bound_context"
                and isinstance(source, dict) and isinstance(target, dict)
                and source.get("height", NU62_ACTIVATION) < NU62_ACTIVATION
                and target.get("height", 0) >= NU62_ACTIVATION
                and source.get("kind") == target.get("kind") == 11
                and source.get("profileSha256") == target.get("profileSha256")
                and context.get("targetedNativeKind") == 11 and context.get("sourcePreNu62") is True
                and context.get("targetAtOrAfterNu62") is True
                and context.get("actualOriginalReceipts") is True
                and context.get("acceptedStateUnchangedDuringPoisons") is True
                and context.get("rejectionStage") == "finalize_receipt_coverage"
                and isinstance(field_rejections, dict) and set(field_rejections) == expected_fields
                and all(isinstance(value, dict) and all(value.get(key) == expected for key, expected in response.items())
                        for value in field_rejections.values())
                and isinstance(context.get("reuseRejection"), dict)
                and all(context["reuseRejection"].get(key) == expected for key, expected in response.items())
                and isinstance(repair, dict) and repair.get("schemaVersion") == 2
                and repair.get("outcome") == "accepted" and repair.get("height") == target["height"],
                "NU6.2 receipt-context evidence does not bind the pre-upgrade Orchard proof to its new context")
    details = {"originals": end + 1, "lastHeight": end, "lastBlockHash": endpoint["blockHash"],
               "state-comparisons": len(needed), "consensus-controls": len(controls),
               "receipt-controls": len(failure_controls), "remined-controls": len(fuzz),
               "sprout-original-104": end + 1 if profile.get("qualification") == "sprout-prefix" and end == 103 else 0,
               "sprout-negative-controls": len(controls) if len(controls) == 10 else 0,
               "selected-state-comparisons": len(needed), "canopy-parent-history": int(handoff),
               "candidate-commit-before-reset": handoff_blocks, "mainnet-genesis-only": int(end == 0),
               "exactReport": row}
    if nu62_lane:
        details["nu62-receipt-bindings"] = len(nu62_receipt_poisons) + 1
    if nu5_lane:
        details.update(_nu5_continuity(work, profile["nu5Height"], end, nu5_blocks, nu5_states, nu5_handoff, controls))
        if profile["corpus"] == "nu5":
            zip212_coinbase(work, nu5_blocks[profile["nu5Height"]], profile["canopyHeight"],
                            nu5_controls_seen["wrong-coinbase-plaintext-version"])
            details["nu5-zip212-active"] = 1
        else:
            observed = nu5_controls(work, nu5_blocks, nu5_comparisons, nu5_controls_seen,
                                    profile["nu5Height"])
            details["nu5-accepted-height"] = len(NU5_WRONG_HEIGHT)
            details["fundedSprout"], details["fundedSproutEvidence"] = funded_sprout(
                work, profile, nu5_blocks, nu5_comparisons, expected, observed)
            details["nu5-funded-sprout"] = 1
    if nu6_lane:
        require(nu6_policy is not None, "NU6 history lacks independent configured policy observations")
        families, ledger, bound = qualify_ledger(work, nu5_blocks, nu5_comparisons, nu5_controls_seen,
                                                nu6_handoff, nu6_policy, corpus_manifest["profileSha256"])
        details.update(families)
        details["nu6Ledger"], details["nu6BoundEvidence"] = ledger, bound
    if nu61_lane:
        require(nu61_policy is not None and nu61_accounting is not None,
                "NU6.1 history lacks independent policy or accounting observations")
        families, ledger, bound = qualify_nu61_ledger(work, nu5_blocks, nu5_comparisons, nu5_controls_seen,
                                                       nu6_handoff, nu61_policy, corpus_manifest["profileSha256"],
                                                       nu61_accounting)
        details.update(families)
        details["nu61Ledger"], details["nu61BoundEvidence"] = ledger, bound
    if nu62_lane:
        require(nu62_policy is not None and nu62_inherited_profile is not None,
                "NU6.2 history lacks independent policy or retained-prefix provenance")
        families, ledger, bound = qualify_nu62_ledger(
            work, nu5_blocks, nu5_comparisons, nu5_controls_seen, nu6_handoff, nu62_policy,
            corpus_manifest["profileSha256"], nu62_inherited_profile, corpus.with_name("nu61"),
        )
        details.update(families)
        details["nu62Ledger"], details["nu62BoundEvidence"] = ledger, bound
    if nu63_lane:
        require(nu63_policy is not None, "NU6.3 history lacks bound deployment observations")
        families, ledger, bound, omissions = qualify_nu63_ledger(
            work, nu5_blocks, nu5_comparisons, nu5_controls_seen, nu63_policy,
            corpus_manifest["profileSha256"], nu63_pool_binding, nu63_activation_binding, nu63_v5_binding)
        details.update(families)
        details["nu63Ledger"], details["nu63BoundEvidence"] = ledger, bound
        details["nu63ActivationReceiptControls"] = nu63_activation_binding
        details["nu63V5WorkerProbes"] = nu63_v5_binding
        details["nu63ReviewOmissionRejections"] = omissions
    if nu7_lane:
        require(nu7_profile is not None, "NU7 history lacks the exact selected deployment profile")
        families, ledger, bound, omissions = qualify_nu7_ledger(work, nu7_profile, nu7_public)
        details.update(families)
        key = "nu7Funding" if profile["corpus"] == "nu7-funding" else "nu7"
        details[key + "Ledger"], details[key + "BoundEvidence"] = ledger, bound
        details[key + "ReviewOmissionRejections"] = omissions
    if envelope_only:
        require(not staged_frames, "staged history has unexplained accepted finalize frames")
        details["historyStage"] = {"mode": HISTORY_STAGE_MODE, "backend": history_backend,
                                   "finalizations": end, "activeFinalizations": active, "rounds": rounds}
    elif history_document is not None:
        from historical_history_evidence import qualify_history
        independent, bound = qualify_history(
            work, corpus, history_document, nu5_blocks, nu5_comparisons, backend=history_backend, end=end)
        details["historyStage"] = {key: independent[key] for key in
                                   ("mode", "backend", "finalizations", "activeFinalizations", "rounds")}
        details["historySourceEpochs"] = independent
        details["historySourceEvidence"] = bound
        details["history-source-bound-epochs"] = len(independent["cases"])
        details.update({name: 1 for name in independent["receiptPoisons"]})
    return end + 1 + len(controls) + len(capability_controls) + len(fuzz) + len(failure_controls), details



def build_command(root: Path, args: list[str], work: Path, name: str) -> None:
    log = work / (name + ".build.log")
    with log.open("xb") as stream:
        status = subprocess.run(args, cwd=root, stdin=subprocess.DEVNULL, stdout=stream, stderr=subprocess.STDOUT, check=False)
    if status.returncode:
        raise ValueError(f"build of {name} failed ({status.returncode}); see {log}")


def target_dir(package: Path) -> Path:
    override = os.environ.get("CARGO_TARGET_DIR")
    return Path(override).resolve() if override else package / "target"


class BuildBlocked(ValueError):
    pass


def observed_families(mode: str, receipt: dict) -> dict:
    if mode == "historical":
        return receipt
    if mode == "offline":
        return {"configured-nu7-full-block": receipt["counts"]["by_category"]["fixtures"]["passed"],
                "configuration-agreement": receipt["counts"]["by_category"]["configuration"]["passed"],
                "receipt-coverage": sum(case.get("checks", {}).get("native_prepared_receipts_complete") is True
                                        and case.get("passed") is True for case in receipt["cases"])}
    return receipt["metadata"]["families"]


def scenario_receipts(required: list[dict], observed: dict) -> dict:
    rows = {}
    for case in required:
        counts = {family: observed.get(family, 0) for family in case["required_families"]}
        require(all(type(n) is int and n > 0 for n in counts.values()),
                f"{case['id']} did not execute required families: {[key for key, n in counts.items() if not n]}")
        rows[case["id"]] = counts
    return rows


def offline_configuration_receipt(profile: Path, runtime: Path, details: dict, context_probe: dict) -> list[dict]:
    """Bind the selected JSON, constructed Zebra network, and actual Lean export."""
    agreement = details["configuration"]
    require(isinstance(agreement, dict), "offline runtime configuration agreement is absent")
    selected = agreement["selected_profile"]
    native = agreement["native_configuration"]
    lean = agreement["lean_configuration"]
    require(isinstance(selected, dict) and isinstance(native, dict) and isinstance(lean, dict),
            "offline runtime configuration agreement is malformed")
    document = load_json(profile)
    bound_profile = identity(profile)
    require(selected == {"path": bound_profile["path"], "sha256": bound_profile["sha256"],
                         "profile_id": document["profile_id"]},
            "offline runtime selected a different configured profile")
    require(agreement["effective_agreement"] is True and native == lean,
            "offline runtime did not bind the constructed Zebra and Lean configurations")
    offline_exchange.verify_observation(document, native)
    offline_exchange.verify_observation(document, lean)
    controls = details["configuration_controls"]
    require(isinstance(controls, list) and all(isinstance(item, dict) for item in controls)
            and {item.get("name") for item in controls} == {"altered_configured_nu7_activation", "misnamed_configured_worker"}
            and all(item.get("executed") is True and item.get("passed") is True and isinstance(item.get("diagnostic"), str)
                    and item["diagnostic"] for item in controls),
            "offline runtime did not execute every configuration-agreement negative control")
    counts = details["counts"]["by_category"]["configuration"]
    require(counts == {"observed": 2, "executed": 2, "passed": 2, "failed": 0},
            "offline runtime configuration controls lack a complete positive count receipt")
    probe = details["configuration_probe"]
    require(isinstance(probe, dict) and probe.get("executed") is True and probe.get("passed") is True
            and probe.get("request") == offline_exchange.REQUEST,
            "offline runtime did not issue a successful Lean configuration probe receipt")
    configuration = runtime.resolve() / "configuration"
    require(load_json(configuration / "request.json") == offline_exchange.REQUEST,
            "offline runtime used a different configuration request")
    response = load_json(configuration / "response.json")
    process = load_json(configuration / "process.json")
    observed = offline_exchange.validate_response(response)
    require(load_json(configuration / "stdout.bin") == response
            and probe.get("response") == response and observed == lean and process.get("exit_code") == 0
            and process.get("executable") == context_probe["path"]
            and process.get("executable_sha256") == context_probe["sha256"],
            "offline runtime configuration export did not use the selected context probe")
    names = {"request": "request.json", "stdout": "stdout.bin", "stderr": "stderr.bin",
             "process": "process.json", "response": "response.json"}
    files = probe.get("files")
    require(isinstance(files, dict) and set(files) == set(names),
            "offline runtime configuration probe omitted a bound evidence file")
    evidence = []
    for label, name in names.items():
        observed = files[label]
        actual = identity(configuration / name)
        require(observed == {"path": f"configuration/{name}", "sha256": actual["sha256"], "bytes": actual["bytes"]},
                f"offline runtime configuration probe file changed: {label}")
        evidence.append(actual)
    return evidence


def unit_build_command(args: list[str]) -> list[str]:
    return [os.environ.get("ZPOON_CARGO", "cargo"), "test", "--offline", "--locked", "--release",
            *args, "--no-run", "--message-format=json"]


def _unit_command(executable: dict, name: str) -> list[str]:
    command = [executable["path"], "--exact", name, "--test-threads=1", "--show-output"]
    if name == sapling.components.KEY_TEST:
        command.append("--ignored")
    return command


def unit_result_counts(tests: dict[str, str], results: list[dict], executable: dict, *,
                       parameters: Path | None = None) -> dict[str, int]:
    """The selected target, not a receipt's labels, owns the ordered test-to-family mapping."""
    require(isinstance(results, list) and [result["test"] for result in results] == list(tests),
            "unit results differ from the selected test roster")
    inventory = None
    for result in results:
        name = result["test"]
        require(result["command"] == _unit_command(executable, name)
                and type(result["exitCode"]) is int and result["exitCode"] == 0,
                f"wrong invocation or exit status for {name}")
        if name == sapling.components.KEY_TEST:
            require(parameters is not None and result["parametersDirectory"] == str(parameters),
                    "Sapling key witness used different parameters")
        lines = result["stdout"].splitlines()
        # A compact success transcript must still identify the one passing test.
        if lines != [f"test {name} ... ok", "1 passed; 0 failed; 0 ignored"] or name == sapling.components.KEY_TEST:
            inventory = sapling.components.check_result(result, executable, name,
                                                        selected=len(tests), inventory=inventory)
    return dict(Counter(tests.values()))


def rust_tests(root: Path, work: Path, args: list[str], test_target: str, tests: dict[str, str], *,
               parameters: Path | None = None) -> tuple[dict, dict, dict]:
    cmd = unit_build_command(args)
    log = work / (test_target + ".build.jsonl")
    with log.open("xb") as messages, (work / (test_target + ".build.log")).open("xb") as stderr:
        status = subprocess.run(cmd, cwd=root, stdout=messages, stderr=stderr, check=False)
    require(status.returncode == 0, f"building {test_target} regressions failed: {log}")
    with log.open("rb") as messages:
        executables = [Path(row["executable"]) for row in map(json.loads, messages) if row.get("reason") == "compiler-artifact"
                       and row.get("profile", {}).get("test") and row.get("target", {}).get("name") == test_target
                       and row.get("executable")]
    require(len(executables) == 1, f"missing unique {test_target} regression executable")
    test_binary = identity(executables[0], executable=True)
    results = []
    receipt = work / (test_target + ".tested.json")
    for name in tests:
        command = _unit_command(test_binary, name)
        env = None
        if name == sapling.components.KEY_TEST:
            require(parameters is not None, "Sapling key witness requires the selected parameters")
            env = {**os.environ, "ZPOON_SAPLING_PARAMS_DIR": str(parameters)}
        outcome = subprocess.run(command, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, check=False, env=env)
        results.append({"test": name, "command": command, "exitCode": outcome.returncode, "stdout": outcome.stdout})
        if name == sapling.components.KEY_TEST:
            results[-1]["parametersDirectory"] = str(parameters)
        require(outcome.returncode == 0, f"required regression failed: {name}\n{outcome.stdout}")
    statuses = unit_result_counts(tests, results, test_binary, parameters=parameters)
    require(identity(executables[0], executable=True) == test_binary, f"test executable changed during {test_target}")
    with receipt.open("x") as out:
        json.dump({"executedTests": list(tests), "executionsByFamily": statuses, "executable": test_binary,
                   "buildCommand": cmd, "results": results}, out, indent=2)
    return statuses, test_binary, identity(receipt)


def unit_specifications(root: Path, mode: str, selector: str) -> list[tuple[list[str], str, dict[str, str]]]:
    pkg = root / "crates/offline-native/Cargo.toml"
    if mode == "layout":
        specifications = [(["-p", "validation-core", "--lib"], "validation_core", {
            "tests::malformed_envelopes_and_responses_are_rejected_without_reinterpretation": "malformed-protocol",
            "tests::request_ids_are_unique_without_reordering_or_monotonicity_requirements": "duplicate-record-id",
        })]
    elif mode == "seeded":
        specifications = [(["--manifest-path", str(pkg), "--test", "script_boundary_regressions"], "script_boundary_regressions", {
            "unknown_ffi_failure_is_a_typed_backend_error": "backend-error-separation",
        })]
    elif mode == "offline":
        specifications = [(["--manifest-path", str(pkg), "--test", "history_boundary_regressions"], "history_boundary_regressions", {
            "malformed_rebound_history_entry_is_a_typed_input_boundary_error": "malformed-history-cache",
            "layout_valid_parent_inconsistent_history_cache_is_a_typed_input_boundary_error": "malformed-history-cache",
            "maximum_size_rebound_history_cache_is_a_typed_input_boundary_error": "history-cache-capacity",
        })]
        specifications.append((["--manifest-path", str(pkg), "--lib"], "offline_native", {
            "profile::tests::actual_native_deployment_drift_is_rejected": "native-configuration-drift",
            "profile::tests::offline_exchange_rejects_invalid_records_before_agreement": "configuration-exchange-strictness",
        }))
    elif selector == "configured-regtest-nu5":
        specifications = [(["--manifest-path", str(pkg), "--test", "historical_nu5_circuit"], "historical_nu5_circuit", {
            "original_mainnet_nu5_proof_rejects_the_later_circuit": "nu5-orchard-circuit",
        }), (["--manifest-path", str(pkg), "--test", "historical_sapling_encoding"], "historical_sapling_encoding", {
            "zip216_rejects_noncanonical_signature_points_and_recovered_recipients": "nu5-zip216-canonical",
        })]
    elif selector == "configured-regtest-nu61":
        specifications = [(["--manifest-path", str(pkg), "--test", "historical_nu5_circuit"], "historical_nu5_circuit", {
            "padded_historical_orchard_proof_is_a_pre_nu6_2_component_characterization": "nu61-orchard-proof-padding",
        }), (["--manifest-path", str(pkg), "--test", "historical_transaction_decoder"], "historical_transaction_decoder", {
            "zip256_orchard_identity_rk_reaches_production_parse_guard": "zip256-production-decoder",
            "zip256_orchard_ephemeral_keys_reach_production_parse_guard": "zip256-production-decoder",
            "zip256_v4_empty_sapling_nonzero_balance_reaches_production_parse_guard": "zip256-production-decoder",
        })]
    elif selector == "configured-regtest-nu62":
        specifications = [(["--manifest-path", str(pkg), "--test", "historical_nu5_circuit"], "historical_nu5_circuit", {
            "genuine_fixed_nu6_2_proof_rejects_the_historical_circuit": "nu62-orchard-key-separation",
            "fixed_nu6_2_provider_selects_fixed_key_and_length_guard": "nu62-orchard-length-guard",
        })]
    elif selector == "configured-regtest-nu63":
        specifications = [
            (["--manifest-path", str(pkg), "--test", "history_reference_operations"], "history_reference_operations", {
                "native_versioned_append_root_and_cache": "history-pinned-native-formats",
                "native_compact_bounds_and_work_overflow_discrepancy": "history-pinned-native-numerics",
            }),
            (["--manifest-path", str(pkg), "--test", "nu63_digest_vectors"], "nu63_digest_vectors", {
                "nu63_digest_001_v6_sapling_output_only_omits_anchor": "nu63-v6-digest-vectors",
                "nu63_digest_002_v6_sapling_anchor_is_authorizing_only": "nu63-v6-digest-vectors",
                "nu63_digest_003_v6_orchard_and_ironwood_domains_are_separate": "nu63-v6-digest-vectors",
                "nu63_digest_004_v5_anchors_remain_effecting": "nu63-v6-digest-vectors",
            }),
            (["--manifest-path", str(pkg), "--bin", "historical-canopy-reference"], "historical-canopy-reference", {
                "profile::tests::mainnet_funding_rejects_shortened_supported_epochs": "nu63-mainnet-funding-profile",
                "profile::tests::mainnet_funding_rejects_each_post_nu7_recipient": "nu63-mainnet-funding-profile",
                "profile::tests::configured_profiles_preserve_scheduled_and_unscheduled_nu7_boundaries": "nu63-mainnet-funding-profile",
                "profile::tests::mainnet_rejects_an_unscheduled_nu7_boundary": "nu63-mainnet-funding-profile",
                "profile::tests::historical_capability_is_profile_controlled_at_nu7": "nu63-mainnet-funding-profile",
                **sapling.components.NATIVE_TESTS,
            }),
        ]
    elif selector == PRIMARY_PROFILE:
        specifications = [(["--manifest-path", str(pkg), "--bin", "historical-canopy-reference"], "historical-canopy-reference", {
            "profile::tests::public_nu7_parameters_match_zebra_and_independent_integer_crossovers": "nu7-public-and-extreme-parameters",
            "profile::tests::mainnet_nu7_funding_rotation_uses_actual_direct_p2pkh_recipients": "nu7-public-and-extreme-parameters",
            "profile::tests::configured_nu7_is_testnet_not_regtest_and_rejects_invalid_nsm_inputs": "nu7-public-and-extreme-parameters",
        })]
    else:
        specifications = []
    return specifications


def unit_families(target: str, counts: dict) -> dict:
    if target == "validation_core":
        # The selected malformed-protocol test also checks trailing request bytes.
        return {**counts, "trailing-bytes": counts["malformed-protocol"]}
    return counts


def bound_unit_counts(unit: dict, args: list[str], target: str, tests: dict[str, str],
                      executables: dict[str, dict], *, parameters: Path | None = None) -> dict:
    binary = unit["executable"]
    path = binary["path"]
    require(re.fullmatch(re.escape(target.replace("-", "_")) + r"(?:-[0-9a-f]+)?", Path(path).name)
            and invocation_executable(path, executables) == binary
            and unit["buildCommand"] == unit_build_command(args) and unit["executedTests"] == list(tests),
            f"unit receipt does not match the selected {target} build, binary and roster")
    counts = unit_result_counts(tests, unit["results"], binary, parameters=parameters)
    require(unit["executionsByFamily"] == counts
            and all(type(value) is int for value in unit["executionsByFamily"].values()),
            f"unit family counts differ from the selected {target} results")
    return unit_families(target, counts)


def unit_gates(root: Path, work: Path, mode: str, selector: str, *,
               parameters: Path | None = None) -> tuple[dict, list[dict], list[dict]]:
    counts, executables, receipts = {}, [], []
    for args, target, tests in unit_specifications(root, mode, selector):
        seen, program, receipt = rust_tests(root, work, args, target, tests, parameters=parameters)
        families = unit_families(target, seen)
        require(counts.keys().isdisjoint(families), f"multiple unit targets own families for {target}")
        counts.update(families)
        executables.append(program)
        receipts.append(receipt)
    return counts, executables, receipts


def build_native(root: Path, work: Path, selected: dict, replay: Replay | None,
                 control_scenarios: dict[str, list[dict]] | None) -> tuple[Path, Path, dict]:
    cargo = os.environ.get("ZPOON_CARGO", "cargo")
    lake = os.environ.get("ZPOON_LAKE", "lake")
    modes = {spec["mode"] for spec in selected.values()}
    nu6_probes = replay is None and any(spec.get("corpus") == "nu6" for spec in selected.values())
    nu61_probes = replay is None and any(spec.get("corpus") == "nu61" for spec in selected.values())
    policy_probes = replay is None and any(spec.get("corpus") in ("nu6", "nu61", "nu62", "nu63", "nu7") for spec in selected.values())
    difficulty_vectors = replay is None and any(spec.get("corpus") == "nu7" and spec.get("qualification") == "full"
                                                for spec in selected.values())
    if control_scenarios is not None and "historical-retention" in control_scenarios:
        modes.add("historical")
    boundary = nu8.GATE in (control_scenarios or {})
    package = root / "crates/offline-native"
    runner = target_dir(root) / "release/xtask"
    offline = target_dir(package) / "release/examples/offline_checks"
    bad = {}
    gates = []
    if work_modes := (modes - {"unsupported", "offline"}) | ({nu8.GATE} if boundary else set()):
        gates.append((work_modes, root, [cargo, "build", "--offline", "--locked", "--release", "-p", "xtask"], "harness"))
    if "historical" in modes:
        targets = ["historical_worker"]
        if policy_probes:
            targets.append("historical_policy_observer")
        if difficulty_vectors:
            targets.append(DIFFICULTY_DRIVER)
        if nu6_probes:
            targets.append(POOL_FOLD_LEAN)
        gates.append(({"historical"}, root / "lean", [lake, "build", *targets], "history-worker"))
        if replay is None and any(spec["mode"] == "historical" for spec in selected.values()):
            gates.append(({"historical"}, root, [cargo, "build", "--offline", "--locked", "--release",
                                                "-p", "zebra-oracle", "--bin", HISTORY_BACKEND], "history-blake2b"))
    if boundary:
        targets = [nu8.TARGET, *([] if "historical" in modes else ["historical_worker"])]
        gates.append(({nu8.GATE}, root / "lean", [lake, "build", *targets], nu8.TARGET))
        if "historical" not in modes:
            gates.append(({nu8.GATE}, root, [cargo, "build", "--offline", "--locked", "--release",
                                           "-p", "zebra-oracle", "--bin", HISTORY_BACKEND], "nu8-history-blake2b"))
    if control_scenarios is not None:
        # The recovery gate owns one receipt-bearing build for both standalone
        # and suite invocation. Shared historical builds below remain independent.
        if branch.GATE in control_scenarios:
            gates.append(({branch.GATE}, root / "lean", [lake, "build", branch.sessions.TARGET,
                          "+Tests.BranchMutationWitness"], branch.sessions.TARGET))
            gates.append(({branch.GATE}, root, [cargo, "build", "--locked", "--offline", "--release",
                          "-p", "zebra-oracle", "--bin", "sha256-batch", "--bin", "blake2b256-batch"],
                          "branch-backends"))
        if seed.GATE in control_scenarios:
            gates.append(({seed.GATE}, root / "lean", [lake, "build", seed.sessions.TARGET,
                          "+Tests.SeedMutationWitness", "+Tests.SeedDependencies", "+Zcash.Chain.Historical.SeedTraceProofs",
                          "+Zcash.Chain.Historical.SeedProofs", "+Zcash.Chain.Historical.SeedBranchProofs"],
                          "seed-backing"))
            gates.append(({seed.GATE}, root, [cargo, "build", "--locked", "--offline", "--release",
                          "-p", "zebra-oracle", "--bin", "sha256-batch", "--bin", "blake2b256-batch"],
                          "seed-backends"))
        if work_selection.GATE in control_scenarios:
            gates.append(({work_selection.GATE}, root / "lean", [lake, "build", "historical_branch_probe",
                          "+Tests.SelectionDependencies", "+Tests.Preference", "+Tests.SelectionTiming",
                          "+Zcash.Chain.Historical.SelectionProofs"], "historical-work"))
            gates.append(({work_selection.GATE}, root, [cargo, "build", "--locked", "--offline", "--release",
                          "-p", "zebra-oracle", "--bin", "sha256-batch", "--bin", "blake2b256-batch",
                          "--bin", "work-zebra-observe"], "work-backends"))
        if sapling_tree.GATE in control_scenarios:
            gates.append(({sapling_tree.GATE}, root / "lean", [lake, "build", sapling_tree.TARGET, MIXED_PROBE,
                          "+Tests.SaplingTreeDependencies", "+Tests.SaplingTreeFinisherMutationGuard",
                          "+Tests.SaplingTreeCodecMutationGuard"], sapling_tree.TARGET))
        if script_vm.GATE in control_scenarios:
            gates.append(({script_vm.GATE}, root / "lean", [lake, "build", script_vm.TARGET, MIXED_PROBE,
                          "historical_worker", "+Tests.ScriptVMDependencies"], script_vm.TARGET))
        if sigops.GATE in control_scenarios:
            gates.append(({sigops.GATE}, root / "lean", [lake, "build", sigops.TARGET, MIXED_PROBE,
                          "historical_worker", "+Tests.ScriptSigopsDependencies"], sigops.TARGET))
        if HISTORY_GATE in control_scenarios:
            gates.append(({HISTORY_GATE}, root / "lean", [lake, "build", HISTORY_COMPONENT], HISTORY_COMPONENT))
            if "historical" not in modes:
                gates.append(({HISTORY_GATE}, root, [cargo, "build", "--offline", "--locked", "--release",
                                                   "-p", "zebra-oracle", "--bin", HISTORY_BACKEND], "history-blake2b"))
        if NOTE_TREE_GATE in control_scenarios:
            gates.append(({NOTE_TREE_GATE}, root / "lean",
                          [lake, "build", NOTE_TREE_COMPONENT, "+Tests.NoteTreeDependencies"], NOTE_TREE_COMPONENT))
        if UTXO_GATE in control_scenarios:
            gates.append(({UTXO_GATE}, root / "lean", [lake, "build", UTXO_COMPONENT], UTXO_COMPONENT))
        if utxo_history.GATE in control_scenarios:
            gates.append(({utxo_history.GATE}, root / "lean", [lake, "build", utxo_history.TARGET], utxo_history.TARGET))
        forks = {sapling.GATE, recovery.GATE} & control_scenarios.keys()
        if forks:
            targets = [MIXED_PROBE]
            if sapling.GATE in forks:
                targets += [sapling.boundary.TARGET, "+Tests.SaplingBalancePremises"]
            if recovery.GATE in forks:
                targets.append("+Tests.IronwoodRecovery")
            gates.append((forks, root / "lean", [lake, "build", *targets], "checked-shielded-forks"))
            if MIXED_GATE not in control_scenarios:
                gates.append((forks, root, [cargo, "build", "--offline", "--locked", "--release",
                              "--manifest-path", str(package / "Cargo.toml"), "--bin", ACTION_CONTEXT_GENERATOR],
                              "shielded-context-generator"))
        probe_groups = {}
        for gate, (probe, _) in BYTE_COMPONENTS.items():
            if gate in control_scenarios:
                probe_groups.setdefault(probe, set()).add(gate)
        for probe, group in probe_groups.items():
            targets = [probe]
            if group & {V3_GATE, V4_GATE}:
                targets.append(ENVELOPE_PROBE)
            if V5_GATE in group:
                targets.append(IDENTITY_PROBE)
            if ZIP244_GATE in group:
                targets.append("Zcash.Validation.Historical.V5PreparedEndpointProofs")
            if MIXED_GATE in group:
                targets.extend((POOL_ACCOUNTING_SOURCE, POOL_ACCOUNTING_PROBE, "Tests.OrchardActionConsumers",
                                "Tests.OrchardActionReplay", "Tests.OrchardActionBalanceCorrections"))
            if ZIP229_GATE in group:
                targets.extend((ZIP244_PROBE, "Zcash.Validation.Historical.V6SignatureDigestProofs",
                                "Zcash.Validation.Historical.V6PreparedSigningStagedProofs",
                                "Zcash.Transaction.Digest.V6.Properties", "Zcash.Transaction.Digest.V6.StagedProofs"))
            gates.append((group, root / "lean", [lake, "build", *targets], probe))
        for gate, backends in COMPONENT_BACKENDS.items():
            if gate in control_scenarios:
                targets = [arg for binary in backends.values() for arg in ("--bin", binary)]
                gates.append(({gate}, root,
                              [cargo, "build", "--offline", "--locked", "--release", "-p", "zebra-oracle", *targets],
                              f"{gate}-backends"))
        for gate, target in OFFLINE_NATIVE_COMPONENTS.items():
            if gate in control_scenarios:
                gates.append(({gate}, root,
                              [cargo, "build", "--offline", "--locked", "--release", "--manifest-path",
                               str(package / "Cargo.toml"), "--bin", target], f"{gate}-zebra"))
        if MIXED_GATE in control_scenarios:
            gates.append(({MIXED_GATE}, root,
                          [cargo, "build", "--offline", "--locked", "--release", "--manifest-path",
                           str(package / "Cargo.toml"), "--example", ACTION_WITNESS, "--example", ACTION_PRIMITIVES,
                           "--bin", ACTION_CONTEXT_GENERATOR], "orchard-action-qualification"))
    if "offline" in modes:
        gates += [({"offline"}, root / "lean", [lake, "build", offline_exchange.WORKER, offline_exchange.CONTEXT_PROBE], "offline-workers"),
                  ({"offline"}, root, [cargo, "build", "--offline", "--locked", "--release", "--manifest-path",
                                       str(package / "Cargo.toml"), "--example", "offline_checks"], "offline-provider")]
    canopy_consumers = {branch.GATE, seed.GATE, work_selection.GATE, MIXED_GATE, utxo_history.GATE, NOTE_TREE_GATE, nu8.GATE, sapling.GATE, recovery.GATE,
                        sigops.GATE, script_vm.GATE, sapling_tree.GATE} & (control_scenarios or {}).keys()
    historical_canopy = (any(spec.get("canopyOracle") for spec in selected.values())
                         or "historical-retention" in (control_scenarios or {}))
    if replay is None and (historical_canopy or canopy_consumers):
        targets = ["--bin", "historical-canopy-reference"]
        if nu6_probes or nu61_probes:
            targets += ["--bin", POOL_FOLD_ZEBRA]
        gates.append((canopy_consumers | ({"historical"} if historical_canopy else set()), root,
                      [cargo, "build", "--offline", "--locked", "--release", "--manifest-path",
                       str(package / "Cargo.toml"), *targets], "canopy-reference"))
    for observed_modes, cwd, cmd, name in gates:
        if observed_modes <= set(bad):
            continue
        try:
            build_command(cwd, cmd, work, name)
        except (OSError, ValueError) as error:
            bad.update({mode: str(error) for mode in observed_modes if mode not in bad})
    return runner, offline, bad


def supervised_status(argv: list[str], cwd: Path, out, err) -> int:
    """Forward cancellation to the owner, never kill its supervision loop."""
    with subprocess.Popen(argv, cwd=cwd, stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                          start_new_session=True) as managed:
        def cancel(signum, _frame):
            try:
                managed.send_signal(signal.SIGTERM if signum == signal.SIGHUP else signum)
            except ProcessLookupError:
                pass
        saved = {sig: signal.signal(sig, cancel) for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)}
        try:
            return managed.wait()
        finally:
            for sig, handler in saved.items():
                signal.signal(sig, handler)


def stage(root: Path, work: Path, name: str, spec: dict, *, runner: Path, offline: Path,
          assets: Path | None, archives: Path | None, replay: Replay | None, required: list[dict], prerequisite: str | None,
          contract: str, source: str, toolchains: dict) -> dict:
    module = spec["mode"]
    binaries, inputs, argv, evidence = [], [], [], []
    receipt = None
    executed = 0
    elapsed = 0.0
    history_backend = None
    exit_code = None
    failure = None
    details = {}
    scenario_counts = {}
    nu6_policy = None
    nu61_policy = None
    nu61_accounting = None
    nu62_policy = None
    nu62_inherited_profile = None
    nu63_policy = None
    nu63_policy_counts = {}
    public_counts = {}
    nu61_policy_counts = {}
    nu62_policy_counts = {}
    nu61_profile_controls = 0
    mainnet_funding_initializations = 0
    pool_families = {}
    nu7_public = None
    nu7_public_ledger = None
    nu7_difficulty_report = None
    try:
        if prerequisite is not None:
            raise BuildBlocked(prerequisite)
        if module == "unsupported":
            raise FileNotFoundError(spec["reason"])
        profile = root / spec["document"]
        inputs = [identity(root / "profiles/execution.json"), *bound_profile(root, profile)]
        if module == "seeded":
            inputs.extend(bound_profile(root, root / "profiles/test-maturity101-at-200.json"))
        worker_dir = root / "lean/.lake/build/bin"
        if module == "historical":
            if assets is None or archives is None:
                raise FileNotFoundError("historical lane requires --inputs and original --source-archives (default INPUTS/sources)")
            corpus = (replay.corpus if replay is not None else root / spec["repoCorpus"] if "repoCorpus" in spec
                      else assets / "corpora" / spec["corpus"])
            before = load_json(corpus / "manifest.json")
            inputs += [identity(corpus / path) for path in ("manifest.json", "prefix.index.jsonl", "controls.index.jsonl")]
            profile_data = load_json(profile)
            activations = profile_data["consensus"]["activations"]
            nu8_cutoff = activations.get("nu8")
            require(nu8_cutoff is None or before["lastHeight"] < nu8_cutoff,
                    "historical corpus extends into unsupported NU8")
            params = assets / "parameters"
            for entry in profile_data["parameters"]:
                bound = identity(params / entry["name"])
                require(bound["sha256"] == entry["sha256"] and bound["bytes"] == entry["bytes"], "parameter pin mismatch")
                inputs.append(bound)
            for entry in profile_data["sources"]:
                upstream = "zebra" if entry["role"] == "canopy" else "zcash"
                bound = identity(archives / f"{upstream}-{entry['revision']}.tar.gz")
                require(bound["sha256"] == entry["archiveSha256"], "historical source archive pin mismatch")
                inputs.append(bound)
            adapter = assets / "bin/historical-era-modern"
            legacy = assets / "bin/historical-era-legacy"
            canopy = (assets / "bin/historical-canopy-reference" if replay is not None else
                      target_dir(root / "crates/offline-native") / "release/historical-canopy-reference")
            worker = worker_dir / "historical_worker"
            full = replay is None and spec.get("qualification") == "full"
            all_paths = [runner, adapter, legacy, worker]
            if spec["canopyOracle"]:
                all_paths.append(canopy)
            if spec.get("corpus") == "nu7" and full:
                all_paths.append(worker_dir / DIFFICULTY_DRIVER)
            binaries = [identity(item, executable=True) for item in all_paths]
            if replay is None:
                history_backend = identity(target_dir(root) / "release" / HISTORY_BACKEND, executable=True)
                binaries.append(history_backend)
            end = (replay.end if replay is not None else 0 if spec.get("qualification") == "genesis-only"
                   else before["lastHeight"])
            cutoff = activations.get("nu7")
            nu7_historical = spec.get("corpus") in ("nu7", "nu7-funding") and full
            if nu7_historical:
                expected = (480, 507 if spec["corpus"] == "nu7-funding" else 780)
                require(spec["canopyOracle"] and (cutoff, end) == expected,
                        "configured NU7 qualification does not select its exact bounded activation lane")
            elif profile_data["consensus"].get("nu7") is None:
                require(cutoff is None or end < cutoff, "historical replay extends into unsupported NU7")
            if spec.get("corpus") == "nu61" and full:
                nu61, nu62 = activations.get("nu6_1"), activations.get("nu6_2")
                require(spec["canopyOracle"] and type(nu61) is int and type(nu62) is int
                        and nu61 <= end == nu62 - 1,
                        "NU6.1 qualification requires continuous history through the last pre-NU6.2 block")
            if spec.get("corpus") == "nu62" and full:
                nu62, nu63 = activations.get("nu6_2"), activations.get("nu6_3")
                require(spec["canopyOracle"] and type(nu62) is int and type(nu63) is int
                        and nu62 <= end == nu63 - 1,
                        "NU6.2 qualification requires every supported block through its explicit NU6.3 boundary")
            if spec.get("corpus") == "nu63" and full:
                require(spec["canopyOracle"] and (activations.get("nu6_3"), cutoff, end) == (420, 480, 479),
                        "configured NU6.3 qualification requires the complete H420–479 interval")
            require(end <= before["lastHeight"], "requested endpoint exceeds the supplied corpus")
            fuzz = 60 if full and not spec["canopyOracle"] else 0
            spec = {**spec, "fuzzRequired": fuzz > 0, "canopyHeight": activations["canopy"], "nu5Height": activations["nu5"]}
            if spec.get("corpus") == "nu5-sprout":
                spec.update({"coinbaseMaturity": profile_data["consensus"]["subsidy"]["coinbaseMaturity"],
                             "activations": activations})
            if spec.get("corpus") == "nu6" and full:
                observer = worker_dir / "historical_policy_observer"
                binaries.append(identity(observer, executable=True))
                nu6_policy, public_counts, policy_files, policy_inputs = qualify_policy(
                    root, work / "policy", observer, canopy, profile, corpus / "prefix.index.jsonl")
                evidence.extend(policy_files)
                inputs.extend(policy_inputs)
                pool_families, pool_evidence, pool_binaries, pool_input = qualify_pool_fold(
                    root, work / "accounting", worker_dir / POOL_FOLD_LEAN, canopy.with_name(POOL_FOLD_ZEBRA))
                binaries.extend(pool_binaries)
                evidence.extend(pool_evidence)
                inputs.append(pool_input)
            if spec.get("corpus") == "nu61" and full:
                observer = worker_dir / "historical_policy_observer"
                accounting_probe = canopy.with_name(POOL_FOLD_ZEBRA)
                binaries.extend((identity(observer, executable=True), identity(accounting_probe, executable=True)))
                nu61_policy, nu61_policy_counts, policy_files, policy_inputs = qualify_nu61_policy(
                    root, work / "policy", observer, canopy, profile, corpus / "prefix.index.jsonl")
                mainnet_profile = root / "profiles/zcash-historical-mainnet-v2.json"
                nu61_profile_controls, profile_evidence = qualify_nu61_profiles(
                    work / "profile-controls", canopy, profile, mainnet_profile, corpus / "prefix.index.jsonl")
                inputs.append(identity(mainnet_profile))
                nu61_accounting, component_evidence = observe_nu61_accounting_component(
                    work / "accounting", accounting_probe)
                evidence.extend([*policy_files, *profile_evidence, *component_evidence])
                inputs.extend(policy_inputs)
            if spec.get("corpus") == "nu62" and full:
                observer = worker_dir / "historical_policy_observer"
                inherited = root / "profiles/configured-regtest-nu61.json"
                inherited_inputs = bound_profile(root, inherited)
                nu62_inherited_profile = inherited_inputs[0]
                inputs.extend(inherited_inputs)
                inputs.extend(identity(corpus.with_name("nu61") / path)
                              for path in ("manifest.json", "prefix.index.jsonl", "controls.index.jsonl"))
                binaries.append(identity(observer, executable=True))
                nu62_policy, nu62_policy_counts, policy_files, policy_inputs = qualify_nu62_policy(
                    root, work / "policy", observer, canopy, profile, corpus / "prefix.index.jsonl")
                evidence.extend(policy_files)
                inputs.extend(policy_inputs)
            if spec.get("corpus") == "nu63" and full:
                observer = worker_dir / "historical_policy_observer"
                binaries.append(identity(observer, executable=True))
                nu63_policy, nu63_policy_counts, policy_files, policy_inputs = qualify_nu63_policy(
                    root, work / "policy", observer, canopy, profile, corpus / "prefix.index.jsonl")
                evidence.extend(policy_files)
                inputs.extend(policy_inputs)
                inputs.append(identity(root / MAINNET_PROFILE))
                mainnet_funding_initializations, profile_evidence = qualify_mainnet_funding_profiles(
                    work / "mainnet-profile-controls", canopy, root / MAINNET_PROFILE)
                evidence.extend(profile_evidence)
            if spec.get("corpus") == "nu7" and full:
                observer = worker_dir / "historical_policy_observer"
                binaries.append(identity(observer, executable=True))
            history_command = "history-verify" if full else "history-replay"
            argv = [str(runner), history_command, "--root", str(root), "--profile", str(profile),
                    "--corpus", str(corpus), "--adapter", str(adapter), "--legacy-adapter", str(legacy), "--worker", str(worker),
                    "--params", str(params), "--source-archives", str(archives), "--output", str(work / "runtime"),
                    "--deadline-secs", str(replay.seconds if replay else 3600),
                    "--fuzz-seconds", str(fuzz), "--stop-height", str(end)]
            if spec["canopyOracle"]:
                argv += ["--canopy-adapter", str(canopy)]
            if replay is not None:
                if sys.platform != "linux":
                    raise FileNotFoundError("operational replay requires the Linux whole-job supervisor")
                if replay.retention == "compact":
                    argv += ["--measure-io"]
                supervisor = root / "scripts/measure_mainnet_stage.py"
                inputs.append(identity(supervisor))
                argv = [sys.executable, "-I", "-B", str(supervisor), "--work-root", str(work / "runtime"),
                        "--corpus-root", str(corpus), "--memory-limit-gib", str(replay.memory),
                        str(work), "replay", str(replay.disk), str(replay.reserve), str(replay.seconds + 60), *argv]
        elif module == "offline":
            worker = worker_dir / offline_exchange.WORKER
            probe = worker_dir / offline_exchange.CONTEXT_PROBE
            binaries = [identity(p, executable=True) for p in (offline, worker, probe)]
            argv = [str(offline), str(profile), str(worker), str(probe), str(work / "runtime")]
        else:
            binaries = [identity(runner, executable=True)]
            argv = [str(runner), module + "-check", "--output", str(work / "runtime")]
        invocation = work / "invocation.json"
        history_env = {} if history_backend is None else {HISTORY_BACKEND_ENV: history_backend["path"]}
        with invocation.open("x") as stream:
            json.dump({"argv": argv, "inputs": inputs, "executables": binaries, "sourceSha256": source,
                       "contractSha256": contract, "toolchains": toolchains,
                       **({"environment": history_env} if history_env else {})}, stream, indent=2)
        evidence.append(identity(invocation))
        started = time.monotonic()
        with (work / "stdout.log").open("xb") as out, (work / "stderr.log").open("xb") as err:
            if replay is not None:
                exit_code = supervised_status(argv, root, out, err)
            else:
                env = {**os.environ, **history_env} if history_env else None
                exit_code = subprocess.run(argv, cwd=root, stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                                           env=env, check=False).returncode
        elapsed = round(time.monotonic() - started, 6)
        summary = work / "measurements/replay.json"
        if replay and summary.is_file():
            evidence.append(identity(summary))
            metrics = load_json(summary)
            require(metrics["stop"] is None, f"operational stop: {metrics['stop']}; {summary}")
        require(exit_code == 0, f"process exited {exit_code}: {work / 'stderr.log'}")
        runtime = work / "runtime"
        if module == "historical":
            if spec.get("corpus") == "nu7" and full:
                nu7_public, nu7_public_ledger, public_evidence = qualify_nu7_public_parameters(
                    root, work / "nu7-public-policy", worker_dir / "historical_policy_observer", canopy,
                    profile, corpus / "prefix.index.jsonl")
                evidence.extend(public_evidence)
                difficulty_families, nu7_difficulty_report, difficulty_evidence, difficulty_inputs, difficulty_binaries = (
                    qualify_difficulty_vectors(
                        work / "nu7-difficulty-vectors", worker_dir / DIFFICULTY_DRIVER, canopy))
                require(all(bound in binaries for bound in difficulty_binaries),
                        "NU7 difficulty observers differ from the bounded executable identities")
                inventories = [row["difficulty_vectors_sha256"] for row in required
                               if DIFFICULTY_FAMILY in row["required_families"]]
                require(len(inventories) == 1 and nu7_difficulty_report.get("inventorySha256") == inventories[0],
                        "exact difficulty fixture inventory differs from the selected contract")
                nu7_public.update(difficulty_families)
                inputs.extend(difficulty_inputs)
                evidence.extend(difficulty_evidence)
            executed, details = historical_counts(
                runtime, corpus, spec, full=full, end=end, compact=bool(replay and replay.retention == "compact"),
                nu6_policy=nu6_policy, nu61_policy=nu61_policy, nu61_accounting=nu61_accounting,
                nu62_policy=nu62_policy, nu62_inherited_profile=nu62_inherited_profile, nu63_policy=nu63_policy,
                nu7_profile=profile if spec.get("corpus") in ("nu7", "nu7-funding") and full else None,
                nu7_public=nu7_public,
                history_backend=history_backend,
                history_activations=activations if history_backend is not None else None,
                history_document=profile_data if history_backend is not None and full else None,
            )
            check_historical_workers(runtime, details["exactReport"], argv, {item["path"]: item for item in binaries},
                                     command=history_command, canopy=spec["canopyOracle"],
                                     history_backend=history_env.get(HISTORY_BACKEND_ENV))
            receipt = identity(runtime / "qualification.json")
            evidence.extend(identity(runtime / path) for path in
                            ("events.jsonl", "input-files.jsonl", "retained-case.json", *HISTORICAL_IDENTITY_FILES))
            if full and name in utxo_history.PROFILES:
                evidence.extend(item for item in utxo_history.capture_inputs(runtime, name) if item not in evidence)
            if spec.get("corpus") in ("nu6", "nu62", "nu63", "nu7", "nu7-funding") and full:
                evidence.extend(identity(runtime / path) for path in (
                    "logs/primary-modern-primitives.stdin.raw", "frames/primary-modern-primitives.jsonl"))
            if history_backend is not None:
                if full:
                    evidence.extend(details.pop("historySourceEvidence"))
                else:
                    evidence.extend(identity(runtime / path) for path in (
                        "logs/primary-lean.stdin.raw", "logs/primary-lean.stdout.raw", "frames/primary-lean.jsonl"))
            if spec.get("corpus") in ("nu63", "nu7", "nu7-funding") and full:
                evidence.append(identity(runtime / "inputs/corpus/controls.index.jsonl"))
            if nu7_historical:
                evidence.extend(identity(runtime / path) for path in (
                    "logs/primary-canopy.stdin.raw", "logs/primary-canopy.stdout.raw", "frames/primary-canopy.jsonl"))
            if spec.get("corpus") in ("nu5", "nu5-sprout") and full:
                evidence.append(identity(runtime / "logs/primary-modern-primitives.stdout.raw"))
                for component in ("orchardAnchors", "orchardNullifiers"):
                    evidence.append(identity(runtime / "snapshots/primary" / f"{end:010d}-accepted" / "candidate" / f"{component}.jsonl"))
            if spec.get("corpus") == "nu5" and full:
                evidence.append(identity(runtime / "logs/primary-primitives.stdout.raw"))
                # Attest the real checked worker against an executable faulting
                # provider, replaying only the accepted native receipts from this run.
                from qualification import run_process
                recovery_script = root / "tools/history_worker_recovery.py"
                inputs.append(identity(recovery_script))
                recovery = []
                _, log, _ = run_process(root, work, HISTORY_WORKER_RECOVERY, [
                    sys.executable, "-B", str(recovery_script), "exercise",
                    str(worker), str(runtime), str(work / "worker-recovery"),
                ], recovery, timeout=30)
                recovered = load_json(Path(log))
                cases = recovered["cases"]
                require(recovered["worker"] in binaries and
                        [row["id"] for row in cases] == [HISTORY_WORKER_RECOVERY + "-" + case
                                                        for case in HISTORY_WORKER_FAILURES],
                        "checked history recovery omitted, substituted, or ran a different worker")
                details[HISTORY_WORKER_RECOVERY] = len(cases)
                details["historyWorkerRecovery"] = recovered
                executed += len(cases)
                evidence.extend([recovery[0]["stdout"], recovery[0]["stderr"], *recovered["original"]])
                for case in cases:
                    binaries.append(case["provider"])
                    evidence.extend(case[key] for key in ("transcript", "sessions"))
            if spec.get("corpus") == "nu5-sprout" and full:
                focus = proof_provider_regression(canopy, profile, work, details["fundedSprout"])
                evidence.extend(details.pop("fundedSproutEvidence"))
                evidence.append(identity(focus))
                details["nu5-groth16-classification"] = 1
            if nu6_policy is not None:
                details["nu6-public-parameters"] = public_counts["mainnet"] + public_counts["testnet"]
                details["nu6PolicyObservedHeights"] = public_counts
                evidence.extend(details.pop("nu6BoundEvidence"))
                details.update(pool_families)
            if nu61_policy is not None:
                require(set(nu61_policy_counts) == {"configured-nu61"}
                        and type(nu61_policy_counts["configured-nu61"]) is int
                        and nu61_policy_counts["configured-nu61"] > 0,
                        "NU6.1 policy qualification lacks its configured observation inventory")
                details["nu61-policy-selection"] = nu61_policy_counts["configured-nu61"]
                details["nu61-profile-validation"] = nu61_profile_controls
                details["nu61PolicyObservedHeights"] = nu61_policy_counts
                evidence.extend(details.pop("nu61BoundEvidence"))
            if nu62_policy is not None:
                require(set(nu62_policy_counts) == {"mainnet-nu62", "testnet-nu62", "configured-nu62"}
                        and all(type(count) is int and count > 0 for count in nu62_policy_counts.values()),
                        "NU6.2 policy qualification lacks configured and public parameter observations")
                details["nu62-policy-selection"] = nu62_policy_counts["configured-nu62"]
                details["nu62-public-parameters"] = (
                    nu62_policy_counts["mainnet-nu62"] + nu62_policy_counts["testnet-nu62"]
                )
                details["nu62PolicyObservedHeights"] = nu62_policy_counts
                evidence.extend(details.pop("nu62BoundEvidence"))
            if nu63_policy is not None:
                details["nu63-deployment-boundaries"] = nu63_policy_counts["configured-nu63"]
                details["nu63-mainnet-funding-initialization"] = mainnet_funding_initializations
                evidence.extend(details.pop("nu63BoundEvidence"))
            if spec.get("corpus") in ("nu7", "nu7-funding") and full:
                key = "nu7Funding" if spec["corpus"] == "nu7-funding" else "nu7"
                evidence.extend(details.pop(key + "BoundEvidence"))
            if nu7_public_ledger is not None:
                details["nu7PublicParameterLedger"] = nu7_public_ledger
            if nu7_difficulty_report is not None:
                details["nu7DifficultyVectors"] = nu7_difficulty_report
        elif module == "offline":
            executed, details = native_counts(runtime / "runtime.json", module)
            receipt = identity(runtime / "runtime.json")
            check_offline_workers(details, binaries[1], binaries[2])
            evidence.extend(offline_configuration_receipt(profile, runtime, details, binaries[2]))
        else:
            executed, details = native_counts(runtime / "result.json", module)
            receipt = identity(runtime / "result.json")
            binaries.extend(runner_workers(details).values())
            if module == "context":
                for gate in details["metadata"]["gates"]:
                    bound = identity(Path(gate["evidence_path"]))
                    require(bound["sha256"] == gate["sha256"], f"context gate changed: {gate['name']}")
                    evidence.append(bound)
            if module == "seeded":
                campaign = details["metadata"]["fuzz"]
                bound = identity(Path(campaign["path"]))
                require(bound["sha256"] == campaign["sha256"], "seeded fuzz report changed")
                evidence.append(bound)
                fuzzers = [lane for lane in campaign["report"]["lanes"] if lane.get("instrumentation") == "rust-libfuzzer"]
                require(len(fuzzers) == 2, "both instrumented seeded codec executions are required")
                for lane in fuzzers:
                    actual = identity(Path(lane["fuzzer_binary_path"]), executable=True)
                    require(actual["sha256"] == lane["fuzzer_binary_sha256"], f"fuzzer changed: {lane['lane']}")
                    binaries.append(actual)
        if replay is None:
            extra, test_executables, test_receipts = unit_gates(
                root, work, module, name, parameters=assets / "parameters" if assets is not None else None)
            binaries.extend(test_executables)
            evidence.extend(test_receipts)
            observed = observed_families(module, details)
            # Historical qualification selects its unit witnesses alongside the derived ledger.
            if module != "historical":
                require(observed.keys().isdisjoint(extra), "native receipt claims a selected unit family")
            scenario_counts = scenario_receipts(required, {**observed, **extra})
        for info in [*inputs, *binaries]:
            require(identity(Path(info["path"])) == info, f"input changed during execution: {info['path']}")
    except (FileNotFoundError, BuildBlocked) as error:
        failure = str(error)
    except (ValueError, KeyError, TypeError, OSError, IndexError, AttributeError) as error:
        failure = str(error)
        if exit_code is None and argv:
            exit_code = 126
    row = seal_row(name, contract=contract, source=source, toolchains=toolchains, inputs=inputs,
                   executables=binaries, command=argv, receipt=receipt, executions=executed, exit_code=exit_code, failure=failure)
    row["elapsedSeconds"] = elapsed
    row["workload"] = "historical-replay" if replay is not None else "bounded-verification"
    row["evidence"] = evidence
    row["scenarios"] = scenario_counts
    if receipt is not None:
        row["detail"] = ({key: value for key, value in details.items() if key != "exactReport"}
                         if module == "historical" else {"counts": details.get("counts", details.get("metadata", {}).get("families"))})
    return row

def required_control_rows(gate: str, control_scenarios: dict[str, list[dict]]) -> list[dict]:
    rows = control_scenarios.get(gate)
    require(isinstance(rows, list) and rows, f"{gate}: required control scenario is absent")
    identifiers = set()
    for row in rows:
        require(isinstance(row, dict) and row.get("mode") == "control" and row.get("gate") == gate,
                f"{gate}: scenario does not declare this mandatory control")
        identifier = row.get("id")
        families = row.get("required_families")
        require(isinstance(identifier, str) and identifier and identifier not in identifiers,
                f"{gate}: control scenario IDs must be present and unique")
        require(isinstance(families, list) and families and all(isinstance(family, str) and family for family in families),
                f"{identifier}: control scenario has no required result families")
        identifiers.add(identifier)
    return rows


def historical_control_inputs(root: Path, assets: Path | None, archives: Path | None) -> list[dict]:
    if assets is None or archives is None:
        raise FileNotFoundError("historical retention requires --inputs and original --source-archives (default INPUTS/sources)")
    inputs = []
    for profile_name, corpus_name in (("zcash-historical-eras-regtest-v3.json", "fast"),
                                      ("zcash-historical-canopy-pow-regtest-v4.json", "canopy"),
                                      ("configured-regtest-nu6.json", "nu6"),
                                      ("configured-regtest-nu63.json", "nu63")):
        profile = root / "profiles" / profile_name
        profile_data = load_json(profile)
        inputs.extend(bound_profile(root, profile))
        corpus = assets / "corpora" / corpus_name
        inputs.extend(identity(corpus / item) for item in ("manifest.json", "prefix.index.jsonl", "controls.index.jsonl"))
        for parameter in profile_data["parameters"]:
            pinned = identity(assets / "parameters" / parameter["name"])
            require(pinned["sha256"] == parameter["sha256"] and pinned["bytes"] == parameter["bytes"],
                    f"historical retention parameter pin mismatch: {parameter['name']}")
            inputs.append(pinned)
        for source in profile_data["sources"]:
            upstream = "zebra" if source["role"] == "canopy" else "zcash"
            pinned = identity(archives / f"{upstream}-{source['revision']}.tar.gz")
            require(pinned["sha256"] == source["archiveSha256"],
                    f"historical retention source archive pin mismatch: {source['revision']}")
            inputs.append(pinned)
    inputs.extend(identity(assets / item) for item in ("bin/historical-era-modern", "bin/historical-era-legacy"))
    return inputs


def control_inputs(root: Path, gate: str, assets: Path | None, archives: Path | None) -> list[dict]:
    inputs = [identity(root / "tools/qualification.py")]
    inputs.extend(identity(root / path) for path in CONTROL_SCRIPTS[gate] if path != "tools/qualification.py")
    if gate in {branch.GATE, seed.GATE, work_selection.GATE, SAPLING_RECOVERY_GATE}:
        if assets is None:
            raise FileNotFoundError(f"{gate} requires the configured NU7 corpus and Script authority")
        inputs.append(identity(assets / "branch/script-vm-capsule.json"))
        if gate == SAPLING_RECOVERY_GATE:
            from sapling_recovery_sessions import FIXTURES
            inputs.extend(identity(assets / "sapling-recovery-fixtures" / name)
                          for name in ("fixture.json", *FIXTURES.values()))
    if gate in {script_vm.GATE, sapling_tree.GATE, branch.GATE, SAPLING_RECOVERY_GATE}:
        if assets is None:
            raise FileNotFoundError(f"{gate} requires --inputs with the configured NU7 corpus")
        inputs.extend(identity(assets / "corpora/nu7" / name) for name in
                      ("manifest.json", "prefix.index.jsonl", "controls.index.jsonl"))
    if gate == sigops.GATE:
        if assets is None or archives is None:
            raise FileNotFoundError("script-sigops requires --inputs and original --source-archives")
        inputs.extend(identity(sigops.cpp.archive(archives, rev)) for rev in sigops.cpp.ARCHIVES)
        inputs.append(identity(sigops.cpp.support_archive()))
        for profile in sorted({profile for profile, _ in sigops.ROUTES.values()}):
            inputs.append(identity(root / "profiles" / f"configured-regtest-{profile}.json"))
            inputs.extend(identity(assets / "corpora" / profile / part) for part in ("manifest.json", "prefix.index.jsonl"))
        inputs.append(identity(assets / "corpora/nu61/controls.index.jsonl"))
    if gate == "historical-retention":
        inputs.extend(historical_control_inputs(root, assets, archives))
    if gate == nu8.GATE and assets is not None:
        inputs.extend(identity(assets / path) for path in ("corpora/nu7/manifest.json", "corpora/nu7/prefix.index.jsonl"))
    if gate in BYTE_COMPONENTS:
        inputs.extend(BYTE_COMPONENTS[gate][1](root, assets, archives))
    return inputs


def control_command(root: Path, work: Path, gate: str, *, runner: Path, assets: Path | None,
                    archives: Path | None, canopy: Path, worker: Path, nu6_evidence: Path | None,
                    nu62_evidence: Path | None, nu63_evidence: Path | None, nu7_evidence: Path | None,
                    nu5_evidence: Path | None, utxo_authorities: tuple[Path, ...] = (),
                    toolchains: dict | None = None) -> list[str]:
    runtime = work / "runtime"
    command = [sys.executable, "-B", str(root / "tools/qualification.py"), "--root", str(root),
               "--output", str(runtime), gate]
    if gate == sigops.GATE:
        command += ["--inputs", str(assets), "--source-archives", str(archives), "--native-dir", str(canopy.parent)]
    if gate == script_vm.GATE:
        command += ["--inputs", str(assets), "--native-dir", str(canopy.parent)]
    if gate in {branch.GATE, seed.GATE, work_selection.GATE, SAPLING_RECOVERY_GATE}:
        if assets is None:
            raise FileNotFoundError(f"{gate} requires --inputs")
        command += ["--authority", str(assets / "branch")]
        if gate not in {seed.GATE, work_selection.GATE}:
            command += ["--corpus", str(assets / "corpora/nu7")]
        if gate == SAPLING_RECOVERY_GATE:
            command += ["--sapling-recovery-fixtures", str(assets / "sapling-recovery-fixtures")]
    if gate == HISTORY_GATE:
        command += ["--history-component", str(root / "lean/.lake/build/bin" / HISTORY_COMPONENT),
                    "--blake-backend", str(target_dir(root) / "release" / HISTORY_BACKEND),
                    "--lake", os.environ.get("ZPOON_LAKE", "lake")]
    if gate == sapling_tree.GATE:
        if assets is None or nu7_evidence is None:
            raise FileNotFoundError(f"{gate} requires current NU7 observation and --inputs")
        command += ["--mixed-probe", str(root / "lean/.lake/build/bin" / MIXED_PROBE),
                    "--sapling-tree-component", str(root / "lean/.lake/build/bin" / sapling_tree.TARGET),
                    "--note-tree-backend", str(canopy), "--inputs", str(assets), "--nu7-observation", str(nu7_evidence)]
    if gate == NOTE_TREE_GATE:
        command += ["--note-tree-component", str(root / "lean/.lake/build/bin" / NOTE_TREE_COMPONENT),
                    "--note-tree-backend", str(canopy)]
    if gate == UTXO_GATE:
        command += ["--utxo-component", str(root / "lean/.lake/build/bin" / UTXO_COMPONENT)]
    if gate == utxo_history.GATE:
        command += ["--utxo-mixed-probe", str(root / "lean/.lake/build/bin" / utxo_history.TARGET),
                    "--note-tree-backend", str(canopy),
                    "--toolchains", json.dumps(toolchains, sort_keys=True)]
        for path in utxo_authorities:
            command += ["--native-observation", str(path)]
    if gate == "historical-retention":
        if assets is None or archives is None:
            raise FileNotFoundError("historical retention requires --inputs and original --source-archives (default INPUTS/sources)")
        command += ["--runner", str(runner), "--worker", str(worker), "--inputs", str(assets),
                    "--source-archives", str(archives), "--canopy-adapter", str(canopy)]
    if gate == nu8.GATE:
        if assets is None or archives is None:
            raise FileNotFoundError(f"{gate} requires --inputs and original --source-archives (default INPUTS/sources)")
        command += ["--runner", str(runner), "--worker", str(worker), "--canopy-adapter", str(canopy),
                    "--raw-probe", str(root / "lean/.lake/build/bin" / nu8.TARGET),
                    "--history-blake2b", str(target_dir(root) / "release" / HISTORY_BACKEND),
                    "--inputs", str(assets), "--source-archives", str(archives),
                    "--toolchains", json.dumps(toolchains, sort_keys=True)]
    if gate in BYTE_COMPONENTS and gate not in {V5_GATE, ZIP244_GATE, *OFFLINE_NATIVE_COMPONENTS}:
        if assets is None or archives is None:
            raise FileNotFoundError(f"{gate} requires --inputs and --source-archives")
        command += ["--worker", str(root / "lean/.lake/build/bin" / BYTE_COMPONENTS[gate][0]), "--inputs", str(assets),
                    "--source-archives", str(archives)]
    for flag, binary in COMPONENT_BACKENDS.get(gate, {}).items():
        command.extend(("--" + flag, str(target_dir(root) / "release" / binary)))
    if gate in {sapling.GATE, recovery.GATE}:
        if assets is None or nu63_evidence is None:
            raise FileNotFoundError(f"{gate} requires current NU6.3 observation and --inputs")
        command += ["--mixed-probe", str(root / "lean/.lake/build/bin" / MIXED_PROBE),
                    *(["--sapling-boundary", str(root / "lean/.lake/build/bin" / sapling.boundary.TARGET)]
                      if gate == sapling.GATE else []),
                    "--note-tree-backend", str(canopy),
                    "--action-context-generator", str(target_dir(root / "crates/offline-native") / "release" / ACTION_CONTEXT_GENERATOR),
                    "--inputs", str(assets), "--nu63-observation", str(nu63_evidence),
                    "--toolchains", json.dumps(toolchains, sort_keys=True)]
    if gate == recovery.GATE:
        if nu7_evidence is None:
            raise FileNotFoundError(f"{gate} requires current NU7 observation")
        command += ["--nu7-observation", str(nu7_evidence)]
    if gate == MIXED_GATE:
        if assets is None or any(path is None for path in (nu5_evidence, nu6_evidence, nu63_evidence, nu7_evidence)):
            raise FileNotFoundError(f"{MIXED_GATE} requires current NU5, NU6, NU6.3 and NU7 observations and --inputs")
        command += ["--mixed-probe", str(root / "lean/.lake/build/bin" / MIXED_PROBE),
                    "--mixed-native", str(target_dir(root / "crates/offline-native") / "release" / MIXED_ZEBRA),
                    "--note-tree-backend", str(canopy),
                    "--pool-accounting-source", str(root / "lean/.lake/build/bin" / POOL_ACCOUNTING_SOURCE),
                    "--pool-accounting-probe", str(root / "lean/.lake/build/bin" / POOL_ACCOUNTING_PROBE),
                    "--action-witness", str(target_dir(root / "crates/offline-native") / "release" / "examples" / ACTION_WITNESS),
                    "--action-primitives", str(target_dir(root / "crates/offline-native") / "release" / "examples" / ACTION_PRIMITIVES),
                    "--action-context-generator", str(target_dir(root / "crates/offline-native") / "release" / ACTION_CONTEXT_GENERATOR),
                    "--inputs", str(assets), "--nu5-observation", str(nu5_evidence), "--nu6-observation", str(nu6_evidence),
                    "--nu63-observation", str(nu63_evidence), "--nu7-observation", str(nu7_evidence)]
    if gate == V6_GATE:
        if assets is None:
            raise FileNotFoundError(f"{V6_GATE} requires the original configured NU6.3 corpus (--inputs)")
        command += ["--v6-probe", str(root / "lean/.lake/build/bin" / V6_PROBE),
                    "--v6-native", str(target_dir(root / "crates/offline-native") / "release" / V6_ZEBRA),
                    "--inputs", str(assets)]
    if gate == ZIP229_GATE:
        if assets is None:
            raise FileNotFoundError(f"{ZIP229_GATE} requires the original configured NU6.3 corpus (--inputs)")
        command += ["--zip229-genuine", str(target_dir(root / "crates/offline-native") / "release" / ZIP229_GENUINE),
                    "--inputs", str(assets)]
    if gate == "historical-adversarial":
        if nu6_evidence is None or nu62_evidence is None or nu63_evidence is None or nu7_evidence is None:
            raise FileNotFoundError("historical adversarial qualification requires current NU6, NU6.2, NU6.3 and NU7 runs")
        pool = target_dir(root / "crates/offline-native") / f"release/{POOL_FOLD_ZEBRA}"
        command += ["--pool-reference", str(pool), "--canopy-adapter", str(canopy),
                    "--nu6-observation", str(nu6_evidence), "--nu62-observation", str(nu62_evidence),
                    "--nu63-observation", str(nu63_evidence), "--nu7-observation", str(nu7_evidence)]
    return command


def control_stage(root: Path, work: Path, gate: str, *, control_scenarios: dict[str, list[dict]], runner: Path,
                  assets: Path | None, archives: Path | None, prerequisite: str | None, contract: str,
                  source: str, toolchains: dict, nu6_evidence: Path | None = None,
                  nu62_evidence: Path | None = None, nu63_evidence: Path | None = None,
                  nu7_evidence: Path | None = None, nu5_evidence: Path | None = None,
                  utxo_native: dict[str, Path] | None = None) -> dict:
    inputs, binaries, argv, evidence = [], [], [], []
    receipt = None
    executed = 0
    elapsed = 0.0
    exit_code = None
    failure = None
    scenario_counts = {}
    details = {}
    try:
        required = required_control_rows(gate, control_scenarios)
        if prerequisite is not None:
            raise BuildBlocked(prerequisite)
        worker = root / "lean/.lake/build/bin/historical_worker"
        canopy = target_dir(root / "crates/offline-native") / "release/historical-canopy-reference"
        inputs = control_inputs(root, gate, assets, archives)
        binaries = [identity(Path(sys.executable), executable=True)]
        if gate in {branch.GATE, seed.GATE}:
            binaries.extend(identity(path, executable=True) for path in branch.sessions.executables(root))
        if gate == work_selection.GATE:
            binaries.extend(identity(path, executable=True) for path in work_selection.executables(root))
        if gate in {MIXED_GATE, utxo_history.GATE, NOTE_TREE_GATE, sapling.GATE, recovery.GATE,
                    sigops.GATE, script_vm.GATE, sapling_tree.GATE}:
            binaries.append(identity(canopy, executable=True))
        if gate == sapling_tree.GATE:
            if nu7_evidence is None:
                raise FileNotFoundError(f"{gate} lacks a current NU7 observation")
            inputs.append(identity(nu7_evidence))
            binaries.extend(identity(path, executable=True) for path in (
                root / "lean/.lake/build/bin" / sapling_tree.TARGET, root / "lean/.lake/build/bin" / MIXED_PROBE,
                *(target_dir(root) / "release" / binary for binary in COMPONENT_BACKENDS[gate].values())))
        if gate in {sigops.GATE, script_vm.GATE}:
            target = sigops.TARGET if gate == sigops.GATE else script_vm.TARGET
            binaries.extend(identity(path, executable=True) for path in (
                worker, root / "lean/.lake/build/bin" / target, root / "lean/.lake/build/bin" / MIXED_PROBE,
                *(target_dir(root) / "release" / binary for binary in COMPONENT_BACKENDS[gate].values())))
        if gate == HISTORY_GATE:
            binaries.extend(identity(path, executable=True) for path in (
                root / "lean/.lake/build/bin" / HISTORY_COMPONENT, target_dir(root) / "release" / HISTORY_BACKEND))
        if gate == NOTE_TREE_GATE:
            binaries.append(identity(root / "lean/.lake/build/bin" / NOTE_TREE_COMPONENT, executable=True))
        if gate == UTXO_GATE:
            binaries.append(identity(root / "lean/.lake/build/bin" / UTXO_COMPONENT, executable=True))
        utxo_authorities = ()
        if gate == utxo_history.GATE:
            if utxo_native is None or any(name not in utxo_native for name in utxo_history.PROFILES):
                raise FileNotFoundError(f"{gate} requires passing current bounded observations for {', '.join(utxo_history.PROFILES)}")
            utxo_authorities = tuple(utxo_native[name] for name in utxo_history.PROFILES)
            inputs.extend(identity(path) for path in utxo_authorities)
            binaries.append(identity(root / "lean/.lake/build/bin" / utxo_history.TARGET, executable=True))
        if gate == "historical-retention":
            binaries.extend(identity(path, executable=True) for path in (runner, worker, canopy))
        if gate == nu8.GATE:
            binaries.extend(identity(path, executable=True) for path in (
                runner, worker, canopy, root / "lean/.lake/build/bin" / nu8.TARGET,
                target_dir(root) / "release" / HISTORY_BACKEND))
        if gate in BYTE_COMPONENTS:
            lean_bin = root / "lean/.lake/build/bin"
            binaries.append(identity(lean_bin / BYTE_COMPONENTS[gate][0], executable=True))
            if gate == V5_GATE:
                binaries.append(identity(lean_bin / IDENTITY_PROBE, executable=True))
            elif gate == ZIP229_GATE:
                binaries.append(identity(lean_bin / ZIP244_PROBE, executable=True))
            elif gate not in {ZIP244_GATE, *OFFLINE_NATIVE_COMPONENTS}:
                if assets is None:
                    raise FileNotFoundError(f"{gate} requires --inputs")
                binaries.append(identity(assets / "bin/historical-era-legacy", executable=True))
            if gate in (V3_GATE, V4_GATE):
                binaries.append(identity(root / "lean/.lake/build/bin" / ENVELOPE_PROBE, executable=True))
            binaries.extend(identity(target_dir(root) / "release" / binary, executable=True)
                            for binary in COMPONENT_BACKENDS.get(gate, {}).values())
        if gate in {sapling.GATE, recovery.GATE}:
            if nu63_evidence is None:
                raise FileNotFoundError(f"{gate} lacks a current NU6.3 observation")
            inputs.append(identity(nu63_evidence))
            binaries.extend(identity(path, executable=True) for path in (
                root / "lean/.lake/build/bin" / MIXED_PROBE,
                root / "lean/.lake/build/bin" / sapling.boundary.TARGET if gate == sapling.GATE else worker,
                target_dir(root / "crates/offline-native") / "release" / ACTION_CONTEXT_GENERATOR,
                *(target_dir(root) / "release" / binary for binary in COMPONENT_BACKENDS[gate].values())))
        if gate == recovery.GATE:
            if nu7_evidence is None:
                raise FileNotFoundError(f"{gate} lacks a current NU7 observation")
            inputs.append(identity(nu7_evidence))
        if gate == MIXED_GATE:
            reports = (nu5_evidence, nu6_evidence, nu63_evidence, nu7_evidence)
            if any(path is None for path in reports):
                raise FileNotFoundError(f"{MIXED_GATE} lacks a current NU5, NU6, NU6.3 or NU7 observation")
            inputs.extend(identity(path) for path in reports)
            binaries.extend(identity(root / "lean/.lake/build/bin" / target, executable=True)
                            for target in (POOL_ACCOUNTING_SOURCE, POOL_ACCOUNTING_PROBE))
            release = target_dir(root / "crates/offline-native") / "release"
            binaries.extend(identity(path, executable=True) for path in
                            (release / "examples" / ACTION_WITNESS, release / "examples" / ACTION_PRIMITIVES,
                             release / ACTION_CONTEXT_GENERATOR))
        if gate in OFFLINE_NATIVE_COMPONENTS:
            binaries.append(identity(target_dir(root / "crates/offline-native") / "release" /
                                     OFFLINE_NATIVE_COMPONENTS[gate], executable=True))
        if gate == "historical-adversarial":
            if nu6_evidence is None or nu62_evidence is None or nu63_evidence is None or nu7_evidence is None:
                raise FileNotFoundError("historical adversarial qualification requires current NU6, NU6.2, NU6.3 and NU7 runs")
            inputs.extend(identity(path) for path in (nu6_evidence, nu62_evidence, nu63_evidence, nu7_evidence))
            binaries.append(identity(target_dir(root / "crates/offline-native") / f"release/{POOL_FOLD_ZEBRA}", executable=True))
            binaries.append(identity(canopy, executable=True))
        argv = control_command(root, work, gate, runner=runner, assets=assets, archives=archives, canopy=canopy,
                               worker=worker, nu6_evidence=nu6_evidence,
                               nu62_evidence=nu62_evidence, nu63_evidence=nu63_evidence, nu7_evidence=nu7_evidence,
                               nu5_evidence=nu5_evidence, utxo_authorities=utxo_authorities, toolchains=toolchains)
        if gate in {branch.GATE, seed.GATE, work_selection.GATE, SAPLING_RECOVERY_GATE}:
            argv += ["--expected-contract-digest", contract]
        invocation = work / "invocation.json"
        with invocation.open("x") as stream:
            json.dump({"argv": argv, "inputs": inputs, "executables": binaries, "sourceSha256": source,
                       "contractSha256": contract, "toolchains": toolchains}, stream, indent=2)
        started = time.monotonic()
        with (work / "stdout.log").open("xb") as out, (work / "stderr.log").open("xb") as err:
            exit_code = subprocess.run(argv, cwd=root, stdin=subprocess.DEVNULL, stdout=out, stderr=err, check=False).returncode
        elapsed = round(time.monotonic() - started, 6)
        evidence.extend(identity(work / path) for path in ("stdout.log", "stderr.log", "invocation.json"))
        runtime = (work / "runtime").resolve(strict=True)
        receipt = identity(runtime / "receipt.json")
        details = load_json(runtime / "receipt.json")
        artifacts = details.get("artifacts")
        require(isinstance(artifacts, list), f"{gate}: structured receipt lacks retained control logs")
        for artifact in artifacts:
            artifact_path = Path(artifact["path"]).resolve(strict=True)
            require(artifact_path.is_relative_to(runtime) and identity(artifact_path) == artifact,
                    f"{gate}: structured receipt artifact changed or escaped its control output")
            evidence.append(artifact)
        families = details.get("families")
        expected_families = CONTROL_GATES[gate]["families"]
        require(exit_code == 0 and details.get("status") == "passed" and details.get("gate") == gate,
                f"{gate}: control process did not issue a passing current receipt")
        require(isinstance(families, dict) and set(families) == expected_families
                and all(type(count) is int and count > 0 for count in families.values()),
                f"{gate}: receipt does not contain every positive mandatory result family")
        require(details.get("executions") == sum(families.values()) and isinstance(details.get("cases"), list)
                and details["cases"] and all(type(case.get("executions")) is int and case["executions"] > 0
                                             for case in details["cases"]),
                f"{gate}: receipt lacks a positive executed-control inventory")
        if gate == SAPLING_RECOVERY_GATE:
            import sapling_recovery_qualification
            sapling_recovery_qualification.check_evidence(runtime, details["cases"], families)
            deps = load_json(runtime / "dependencies.json")
            binaries.extend(identity(path, executable=True) for path in sapling_recovery_qualification.build.programs(root))
            binaries.append(identity(Path(deps["nativeTest"]["executable"]["path"]), executable=True))
            require(deps["sourceSha256"] == source and deps["contractDigest"] == contract and
                    deps["toolchains"] == toolchains and
                    [deps["python"], *deps["programs"], deps["nativeTest"]["executable"]] == binaries,
                    "foreign Sapling recovery qualification")
        if gate == branch.GATE:
            branch.check_evidence(runtime, details["cases"], families)
            deps = load_json(runtime / "dependencies.json")
            require(deps["sourceSha256"] == source and deps["contractDigest"] == contract and
                    deps["toolchains"] == toolchains and [deps["python"], *deps["programs"]] == binaries,
                    "foreign historical branch qualification")
        if gate == seed.GATE:
            seed.check_evidence(runtime, details["cases"], families)
            deps = load_json(runtime / "dependencies.json")
            require(deps["sourceSha256"] == source and deps["contractDigest"] == contract and
                    deps["toolchains"] == toolchains and [deps["python"], *deps["programs"]] == binaries,
                    "foreign historical seed qualification")
        if gate == work_selection.GATE:
            work_selection.check_evidence(runtime, details["cases"], families)
            deps = load_json(runtime / "dependencies.json")
            require(deps["sourceSha256"] == source and deps["contractDigest"] == contract and
                    deps["toolchains"] == toolchains and [deps["python"], *deps["programs"]] == binaries,
                    "foreign historical work qualification")
        if gate == sapling_tree.GATE:
            sapling_tree.check_evidence(runtime, details["cases"], families, current=(assets, nu7_evidence))
            deps = load_json(runtime / "dependencies.json")
            require(deps["sourceSha256"] == source and deps["contractDigest"] == contract and
                    deps["toolchains"] == toolchains and deps["origin"] == "current-nu7" and
                    all(binary in deps["files"] for binary in binaries), "foreign Sapling qualification")
        if gate == script_vm.GATE:
            script_vm.check_evidence(runtime, details["cases"], families)
            require(all(case["evidence"] in artifacts for case in details["cases"]), "Script VM evidence not retained")
            deps = load_json(runtime / "dependencies.json")
            require(deps["sourceSha256"] == source and deps["contractDigest"] == contract and
                    deps["toolchains"] == toolchains, "Script VM campaign source, contract or toolchain mismatch")
            require(all(binary in deps["files"] for binary in binaries), "Script VM binaries not bound to retained execution")
        if gate == sigops.GATE:
            sigops.check_evidence(runtime, details["cases"], families)
            require(all(case["evidence"] in artifacts for case in details["cases"]), "Script evidence not retained")
            for name in sigops.ROUTES:
                inputs.extend(load_json(runtime / name / "report.json")["inputs"])
        if gate == nu8.GATE:
            nu8.require_inventory(details["cases"], families)
            require(all(case.get("evidence") in artifacts for case in details["cases"]),
                    f"{gate}: executed cases lack retained endpoint evidence")
        if gate in {sapling.GATE, recovery.GATE}:
            consumer = sapling if gate == sapling.GATE else recovery
            consumer_controls = consumer.require_inventory(
                details["cases"], families, artifacts, source, contract, nu63_evidence,
                programs=binaries, command=argv, runtime=runtime, root=root, toolchains=toolchains)
            if gate == recovery.GATE:
                consumer_controls.append(recovery.challenge_publication(runtime, details, source, contract, nu63_evidence))
        if gate == MIXED_GATE:
            accounting = details.get("executionAccounting")
            require(isinstance(accounting, dict) and accounting.get("unit") == "semantic-family hits"
                    and accounting.get("semanticFamilyHits") == details["executions"]
                    and accounting.get("logicalCaseRows") == len(details["cases"])
                    and accounting.get("directCommands", {}).get("total", 0) > 0
                    and accounting.get("mixedSessionRequests", {}).get("submitted", 0) > 0,
                    f"{gate}: missing or inconsistent mixed execution accounting")
        if gate == "historical-retention":
            scope = details["cases"][0].get("scope")
            require(scope == "configured Regtest only; no Mainnet validation claim",
                    "historical-retention: receipt overstates or omits its reproduction scope")
        executed = details["executions"]
        scenario_counts = scenario_receipts(required, families)
        for info in inputs:
            require(identity(Path(info["path"])) == info, f"control input changed during execution: {info['path']}")
        for info in binaries:
            require(identity(Path(info["path"]), executable=True) == info,
                    f"control executable changed during execution: {info['path']}")
    except (FileNotFoundError, BuildBlocked) as error:
        failure = str(error)
    except (ValueError, KeyError, TypeError, OSError, AssertionError, IndexError) as error:
        failure = str(error)
        if exit_code is None and argv:
            exit_code = 126
    row = seal_row(gate, contract=contract, source=source, toolchains=toolchains, inputs=inputs,
                   executables=binaries, command=argv, receipt=receipt, executions=executed, exit_code=exit_code, failure=failure)
    row["elapsedSeconds"] = elapsed
    row["workload"] = "bounded-control"
    row["evidence"] = evidence
    row["scenarios"] = scenario_counts
    if receipt is not None:
        detail = {"families": details.get("families"), "receiptStatus": details.get("status")}
        if gate in {sapling.GATE, recovery.GATE} and failure is None:
            detail["consumerControls"] = consumer_controls
        if gate == MIXED_GATE and details.get("executionAccounting") is not None:
            detail["executionAccounting"] = details["executionAccounting"]
        if gate in {ZIP244_GATE, ZIP229_GATE} and details.get("progress") is not None:
            progress = details["progress"]
            detail["progress"] = {**{key: progress[key] for key in ("phase", "lastEstablished", "generatedCount")},
                                  "lanes": {label: lane["counts"] for label, lane in progress["lanes"].items()}}
        if gate == "historical-retention":
            detail["scope"] = next((case.get("scope") for case in details.get("cases") or [] if "scope" in case), None)
        row["detail"] = detail
    return row


def run_suite(root: Path, work: Path, selected: dict, *, scenarios: dict,
              control_scenarios: dict[str, list[dict]] | None, native_inputs: Path | None,
              archives: Path | None, replay: Replay | None, contract: str, source: str, toolchains: dict) -> dict:
    if control_scenarios is not None:
        require(replay is None and isinstance(control_scenarios, dict),
                "mandatory control gates are only valid for bounded verification")
        require(set(control_scenarios) <= set(CONTROL_GATES),
                f"unknown mandatory control gates: {sorted(set(control_scenarios) - set(CONTROL_GATES))}")
        require(not set(selected) & set(CONTROL_GATES), "execution profile collides with mandatory control gate")
    work.mkdir()
    runner, offline, failures = build_native(root, work, selected, replay, control_scenarios)
    rows = []
    native_observations = {}
    for name, spec in selected.items():
        directory = work / name
        directory.mkdir()
        row = stage(root, directory, name, spec, runner=runner, offline=offline, assets=native_inputs, archives=archives,
                    replay=replay, prerequisite=failures.get(spec["mode"]), required=scenarios.get(name, []),
                    contract=contract, source=source, toolchains=toolchains)
        rows.append(row)
        if replay is None and row["status"] == "passed" and name in {
                *utxo_history.PROFILES, "configured-regtest-nu6", PRIMARY_PROFILE, FUNDING_PROFILE}:
            observed = directory / "stage-observation.json"
            with observed.open("x", encoding="utf-8") as stream:
                json.dump(row, stream, sort_keys=True)
            native_observations[name] = observed
        diagnostic = f" — {row['failure']}" if row["failure"] else ""
        print(f"{name}: {row['status']}, {row['executions']} executions{diagnostic}", flush=True)
    if control_scenarios is not None:
        for gate in CONTROL_GATES:
            directory = work / gate
            directory.mkdir()
            row = control_stage(root, directory, gate, control_scenarios=control_scenarios, runner=runner,
                                assets=native_inputs, archives=archives,
                                prerequisite=failures.get("historical" if gate == "historical-retention" else gate),
                                contract=contract, source=source, toolchains=toolchains,
                                nu6_evidence=native_observations.get("configured-regtest-nu6"),
                                nu62_evidence=native_observations.get("configured-regtest-nu62"),
                                nu63_evidence=native_observations.get("configured-regtest-nu63"),
                                nu7_evidence=native_observations.get(PRIMARY_PROFILE),
                                nu5_evidence=native_observations.get("configured-regtest-nu5"), utxo_native=native_observations)
            rows.append(row)
            diagnostic = f" — {row['failure']}" if row["failure"] else ""
            accounting = (row.get("detail") or {}).get("executionAccounting")
            unit = accounting["unit"] if accounting is not None else "executions"
            print(f"{gate}: {row['status']}, {row['executions']} {unit}{diagnostic}", flush=True)
    if source_closure(root) != source:
        raise ValueError("verification sources changed during execution; no current result promoted")
    required_lanes = [*selected, *CONTROL_GATES] if control_scenarios is not None else selected
    return write_report(work / "observations.json", required_lanes, rows)
