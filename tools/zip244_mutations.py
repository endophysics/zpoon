"""Compile frozen ZIP 244 semantic mutants against independent Lean literals."""
from __future__ import annotations

import os
from collections.abc import Callable
from pathlib import Path
import subprocess

from observations import identity
from qualification import require, run_process
from v5_wire_mutations import check_experiment, substitute
from lean_artifacts import search_path


EFFECTS_SPEC = Path("Zcash/Transaction/Digest/V5/EffectsSpec.lean")
EFFECTS_EXEC = Path("Zcash/Transaction/Digest/V5/EffectsExec.lean")
EFFECTS_TRANSPARENT_PROOFS = Path("Zcash/Transaction/Digest/V5/EffectsTransparentProofs.lean")
EFFECTS_ORCHARD_PROOFS = Path("Zcash/Transaction/Digest/V5/EffectsOrchardProofs.lean")
EFFECTS_PROOFS = Path("Zcash/Transaction/Digest/V5/EffectsProofs.lean")
IDENTITY_EXEC = Path("Zcash/Transaction/Identity/V5/Exec.lean")
AUTH_FIELDS = Path("Zcash/Transaction/AuthorizationCommitment/V5/Exec.lean")
AUTH_SPEC = Path("Zcash/Transaction/AuthorizationCommitment/V5/Spec.lean")
AUTH_EXEC = Path("Zcash/Transaction/AuthorizationCommitment/V5/Exec.lean")
AUTH_PROOFS = Path("Zcash/Transaction/AuthorizationCommitment/V5/Proofs.lean")
SIGNING_SPEC = Path("Zcash/Transaction/SignatureDigest/V5/Spec.lean")
SIGNING_EXEC = Path("Zcash/Transaction/SignatureDigest/V5/Exec.lean")
SIGNING_PROOFS = Path("Zcash/Transaction/SignatureDigest/V5/Proofs.lean")
HISTORICAL_SPEC = Path("Zcash/Validation/Historical/V5SignatureDigestSpec.lean")
HISTORICAL_EXEC = Path("Zcash/Validation/Historical/V5SignatureDigestExec.lean")
HISTORICAL_PROOFS = Path("Zcash/Validation/Historical/V5SignatureDigestProofs.lean")
WITNESS = Path("Tests/Zip244Coupled.lean")

# The order is part of the receipt: it makes every reported row and retained
# transcript correspond to one independently named control.
COUPLED_IDS = (
    "effect-ciphertext-offset-coupled",
    "authorization-root-order-coupled",
    "signing-context-omitted-coupled",
    "historical-branch-hardcoded-coupled",
)
IMPLEMENTATION_IDS = (
    "effect-empty-message-zero-byte",
    "sapling-shared-anchor-omitted",
    "effect-ciphertext-offset",
    "authorization-sapling-arrays-swapped",
    "authorization-orchard-proof-length-prefixed",
    "signing-outer-script-erased",
    "signing-v4-sequence-suppression",
    "signing-unknown-hash-type-normalized",
    "signing-single-fallback-accepted",
    "historical-request-occurrence-zeroed",
    "effect-transparent-child-zero-digest",
    "authorization-sapling-per-spend-interleaved",
    "signing-previous-output-range",
    "signing-previous-output-twos-complement",
)

NORMAL_MODULES = (
    "Zcash.Transaction.Digest.V5.EffectsTransparentProofs",
    "Zcash.Transaction.Digest.V5.EffectsOrchardProofs",
    "Zcash.Transaction.Digest.V5.EffectsProofs",
    "Zcash.Transaction.Identity.V5.Proofs",
    "Zcash.Transaction.AuthorizationCommitment.V5.Proofs",
    "Zcash.Transaction.SignatureDigest.V5.Proofs",
    "Zcash.Validation.Historical.V5SignatureDigestProofs",
    "Tests.Zip244Coupled",
)

# Each target is the first proof module that reconnects the altered independent
# relation and executable constructor. The fixed literal is an independent
# observation; this is intentionally a selected proof closure, not a library rebuild.
COUPLED_PROOF_TARGETS = {
    COUPLED_IDS[0]: (EFFECTS_PROOFS,),
    COUPLED_IDS[1]: (AUTH_PROOFS,),
    COUPLED_IDS[2]: (SIGNING_PROOFS,),
    COUPLED_IDS[3]: (HISTORICAL_PROOFS,),
}

Mutation = dict[Path, Callable[[str], str]]


def substitutions(*edits: tuple[Path, str, str]) -> Mutation:
    """Compose exact source edits while retaining unique mutation anchors."""
    mutations: Mutation = {}
    for path, old, new in edits:
        previous = mutations.get(path, lambda text: text)

        def mutate(text: str, previous: Callable[[str], str] = previous,
                   old: str = old, new: str = new) -> str:
            return substitute(previous(text), old, new)

        mutations[path] = mutate
    return mutations


def record_rebuild(row: dict, rebuild: set[Path], checks: tuple[str, ...],
                   proof_targets: tuple[Path, ...] = ()) -> None:
    """Record the selected proof closure separately from its independent kill."""
    require({path.as_posix() for path in rebuild} <= set(row["rebuildModules"]),
            "ZIP 244 experiment omitted a selected rebuild")
    row["proofTargets"] = [path.as_posix() for path in proof_targets]
    row["independentWitnesses"] = list(checks)


def auth_spec_root_order(text: str) -> str:
    """Keep the independent A.1/A.2/A.3 relation in the wrong root order."""
    specified = """[ Node.leaf .v5AuthTransparent transparentPersonalization transparent
            , Node.leaf .v5AuthSapling saplingPersonalization sapling
            , Node.leaf .v5AuthOrchard orchardPersonalization orchard ]"""
    specified_wrong = """[ Node.leaf .v5AuthSapling saplingPersonalization sapling
            , Node.leaf .v5AuthTransparent transparentPersonalization transparent
            , Node.leaf .v5AuthOrchard orchardPersonalization orchard ]"""
    return substitute(text, specified, specified_wrong)


def auth_exec_root_order(text: str) -> str:
    """Keep the separately owned executable root aligned with the wrong relation."""
    executable = """[ Node.leaf .v5AuthTransparent transparentPersonalization
        (Fields.transparentScriptsMessage view)
    , Node.leaf .v5AuthSapling saplingPersonalization
        (Fields.saplingAuthorizationMessage view)
    , Node.leaf .v5AuthOrchard orchardPersonalization
        (Fields.orchardAuthorizationMessage view) ]"""
    executable_wrong = """[ Node.leaf .v5AuthSapling saplingPersonalization
        (Fields.saplingAuthorizationMessage view)
    , Node.leaf .v5AuthTransparent transparentPersonalization
        (Fields.transparentScriptsMessage view)
    , Node.leaf .v5AuthOrchard orchardPersonalization
        (Fields.orchardAuthorizationMessage view) ]"""
    return substitute(text, executable, executable_wrong)


def coupled_experiments() -> tuple[tuple[str, Mutation, set[Path], tuple[str, ...]], ...]:
    return (
        (
            COUPLED_IDS[0],
            substitutions(
                (EFFECTS_SPEC,
                 "compact = bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52) ∧",
                 "compact = bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 51) ∧"),
                (EFFECTS_EXEC,
                 "out.fastAppend (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52)))",
                 "out.fastAppend (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 51)))"),
                (EFFECTS_PROOFS,
                 "private def saplingOutputCompactFieldBytes (bytes : ByteArray)\n    (output : Sapling.WireV5.Output.View) : ByteArray :=\n  let out := appendHash (appendHash ByteArray.empty output.cmu) output.ephemeralKey\n  out.fastAppend (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52))",
                 "private def saplingOutputCompactFieldBytes (bytes : ByteArray)\n    (output : Sapling.WireV5.Output.View) : ByteArray :=\n  let out := appendHash (appendHash ByteArray.empty output.cmu) output.ephemeralKey\n  out.fastAppend (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 51))"),
                (EFFECTS_PROOFS,
                 "    refine ⟨output.cmu.toWireBytes, output.ephemeralKey.toWireBytes,\n      bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52),\n      rfl, rfl, rfl, ?_⟩\n    simpa [saplingOutputCompactFieldBytes, appendHash, ByteArray.fastAppend_eq,\n      ByteArray.append_assoc] using orderedJoin3 output.cmu.toWireBytes output.ephemeralKey.toWireBytes\n        (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52))",
                 "    refine ⟨output.cmu.toWireBytes, output.ephemeralKey.toWireBytes,\n      bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 51),\n      rfl, rfl, rfl, ?_⟩\n    simpa [saplingOutputCompactFieldBytes, appendHash, ByteArray.fastAppend_eq,\n      ByteArray.append_assoc] using orderedJoin3 output.cmu.toWireBytes output.ephemeralKey.toWireBytes\n        (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 51))"),
                (EFFECTS_PROOFS,
                 "  let write : ByteArray → Sapling.WireV5.Output.View → ByteArray := fun out output =>\n    let out := appendHash (appendHash out output.cmu) output.ephemeralKey\n    out.fastAppend (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52))",
                 "  let write : ByteArray → Sapling.WireV5.Output.View → ByteArray := fun out output =>\n    let out := appendHash (appendHash out output.cmu) output.ephemeralKey\n    out.fastAppend (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 51))"),
            ),
            {EFFECTS_SPEC, EFFECTS_EXEC, EFFECTS_TRANSPARENT_PROOFS, EFFECTS_ORCHARD_PROOFS, EFFECTS_PROOFS},
            ("saplingEffectLiteral",),
        ),
        (
            COUPLED_IDS[1],
            {AUTH_SPEC: auth_spec_root_order, AUTH_EXEC: auth_exec_root_order},
            {AUTH_SPEC, AUTH_EXEC, AUTH_PROOFS},
            ("authorizationTreeShape",),
        ),
        (
            COUPLED_IDS[2],
            substitutions(
                (SIGNING_SPEC,
                 "if AnyoneCanPay hashType then message = ByteArray.empty\n      else AmountsMessage context.previousOutputs message",
                 "if AnyoneCanPay hashType ∨ NoneMode hashType then message = ByteArray.empty\n      else AmountsMessage context.previousOutputs message"),
                (SIGNING_SPEC,
                 "if AnyoneCanPay hashType then message = ByteArray.empty\n      else ScriptPubKeysMessage context.previousOutputs message",
                 "if AnyoneCanPay hashType ∨ NoneMode hashType then message = ByteArray.empty\n      else ScriptPubKeysMessage context.previousOutputs message"),
                (SIGNING_EXEC,
                 "if AnyoneCanPay hashType then ByteArray.empty else amountsMessage context.previousOutputs",
                 "if AnyoneCanPay hashType || noneMode hashType then ByteArray.empty else amountsMessage context.previousOutputs"),
                (SIGNING_EXEC,
                 "if AnyoneCanPay hashType then ByteArray.empty else scriptPubKeysMessage context.previousOutputs",
                 "if AnyoneCanPay hashType || noneMode hashType then ByteArray.empty else scriptPubKeysMessage context.previousOutputs"),
            ),
            {SIGNING_SPEC, SIGNING_EXEC, SIGNING_PROOFS},
            ("signatureNoneLiteral",),
        ),
        (
            COUPLED_IDS[3],
            substitutions(
                (HISTORICAL_SPEC, "view.branchId.toNat = branchId prepared.era",
                 "view.branchId.toNat = branchId .nu5"),
                (HISTORICAL_EXEC, "view.branchId.toNat == branchId prepared.era",
                 "view.branchId.toNat == branchId .nu5"),
            ),
            {HISTORICAL_SPEC, HISTORICAL_EXEC, HISTORICAL_PROOFS},
            ("historicalBranchLiteral",),
        ),
    )


def implementation_experiments() -> tuple[tuple[str, Mutation, set[Path], tuple[str, ...]], ...]:
    return (
        (
            IMPLEMENTATION_IDS[0],
            substitutions((EFFECTS_EXEC,
                "Node.leaf .v5Transparent (domain \"ZTxIdTranspaHash\") ByteArray.empty",
                "Node.leaf .v5Transparent (domain \"ZTxIdTranspaHash\") (ByteArray.empty.push 0)")),
            {EFFECTS_EXEC},
            ("emptyEffectLiteral",),
        ),
        (
            IMPLEMENTATION_IDS[1],
            substitutions((EFFECTS_EXEC,
                "appendHash (appendHash (appendHash out spend.cv) anchor) spend.rk",
                "appendHash (appendHash out spend.cv) spend.rk")),
            {EFFECTS_EXEC},
            ("saplingEffectLiteral",),
        ),
        (
            IMPLEMENTATION_IDS[2],
            substitutions((EFFECTS_EXEC,
                "out.fastAppend (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52)))",
                "out.fastAppend (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 51)))")),
            {EFFECTS_EXEC},
            ("saplingEffectLiteral",),
        ),
        (
            IMPLEMENTATION_IDS[3],
            substitutions((AUTH_FIELDS,
                "sapling.spendProofs.map (·.extract view.bytes) ++\n    sapling.spendAuthSigs.map (·.extract view.bytes) ++",
                "sapling.spendAuthSigs.map (·.extract view.bytes) ++\n    sapling.spendProofs.map (·.extract view.bytes) ++")),
            {AUTH_EXEC},
            ("authorizationFieldsLiteral", "saplingAuthorizationGroupingLiteral"),
        ),
        (
            IMPLEMENTATION_IDS[4],
            substitutions((AUTH_FIELDS,
                "tail.proof.extract view.bytes ::\n        tail.actionSigs.map (·.extract view.bytes) ++ [tail.bindingSig.extract view.bytes]",
                "tail.proofLengthSpan.extract view.bytes :: tail.proof.extract view.bytes ::\n        tail.actionSigs.map (·.extract view.bytes) ++ [tail.bindingSig.extract view.bytes]")),
            {AUTH_EXEC},
            ("authorizationFieldsLiteral",),
        ),
        (
            IMPLEMENTATION_IDS[5],
            substitutions((SIGNING_EXEC,
                "outputs.foldl (fun out output => appendVarBytes out output.scriptPubKey) ByteArray.empty",
                "outputs.foldl (fun out _ => appendVarBytes out ByteArray.empty) ByteArray.empty")),
            {SIGNING_EXEC},
            ("signatureNoneLiteral", "signatureSingleLiteral"),
        ),
        (
            IMPLEMENTATION_IDS[6],
            substitutions((SIGNING_EXEC,
                "def sequencesSignatureNode (view : Zcash.Transaction.V5.View) (hashType : Int) : Node :=\n  if anyoneCanPay hashType then\n    emptyNode .v5Sequence (domain \"ZTxIdSequencHash\")\n  else\n    sequenceNode view.inputs",
                "def sequencesSignatureNode (view : Zcash.Transaction.V5.View) (hashType : Int) : Node :=\n  if anyoneCanPay hashType || noneMode hashType || singleMode hashType then\n    emptyNode .v5Sequence (domain \"ZTxIdSequencHash\")\n  else\n    sequenceNode view.inputs")),
            {SIGNING_EXEC},
            ("signatureNoneLiteral", "signatureSingleLiteral"),
        ),
        (
            IMPLEMENTATION_IDS[7],
            substitutions((SIGNING_EXEC,
                "if _ : LegalHashType hashType then .ok () else .error .hashType",
                ".ok ()")),
            {SIGNING_EXEC},
            ("checkedHashTypeLiteral",),
        ),
        (
            IMPLEMENTATION_IDS[8],
            substitutions((SIGNING_EXEC,
                "if SingleMode hashType then\n            if index < view.outputs.length then .ok () else .error .singleOutput\n          else\n            .ok ()",
                ".ok ()")),
            {SIGNING_EXEC},
            ("missingSingleLiteral",),
        ),
        (
            IMPLEMENTATION_IDS[9],
            substitutions((HISTORICAL_SPEC,
                ".transparent request.inputIndex request.hashType",
                ".transparent 0 request.hashType")),
            {HISTORICAL_SPEC, HISTORICAL_EXEC},
            ("requestOccurrenceLiteral",),
        ),
        (
            IMPLEMENTATION_IDS[10],
            substitutions((IDENTITY_EXEC,
                "def digest (hash : Interpretation) (view : Zcash.Transaction.V5.View) : TxId :=\n  ⟨Node.eval hash (tree view)⟩",
                "def digest (hash : Interpretation) (view : Zcash.Transaction.V5.View) : TxId :=\n  let transparent :=\n    if view.inputs = [] ∧ view.outputs = [] then zero else Node.eval hash (transparentNode view)\n  ⟨hash (branchDomain \"ZcashTxHash_\" view.branchId)\n    (message ByteArray.empty\n      [Node.eval hash (headerNode view), transparent, Node.eval hash (saplingNode view),\n        Node.eval hash (orchardNode view)]\n      ByteArray.empty)⟩")),
            {IDENTITY_EXEC},
            ("transparentZeroDigestChildLiteral",),
        ),
        (
            IMPLEMENTATION_IDS[11],
            substitutions((AUTH_FIELDS,
                "sapling.spendProofs.map (·.extract view.bytes) ++\n    sapling.spendAuthSigs.map (·.extract view.bytes) ++\n      sapling.outputProofs.map (·.extract view.bytes) ++\n        sapling.bindingSig.toList.map (·.extract view.bytes)",
                "(sapling.spendProofs.zip sapling.spendAuthSigs).flatMap\n      (fun pair => [pair.1.extract view.bytes, pair.2.extract view.bytes]) ++\n    sapling.outputProofs.map (·.extract view.bytes) ++\n      sapling.bindingSig.toList.map (·.extract view.bytes)")),
            {AUTH_EXEC},
            ("authorizationFieldsLiteral", "saplingAuthorizationGroupingLiteral"),
        ),
        (
            IMPLEMENTATION_IDS[12],
            substitutions((SIGNING_EXEC,
                "if _ : I64InRange output.value then",
                "if 0 ≤ output.value then")),
            {SIGNING_EXEC},
            ("signedPreviousOutputRangeLiteral",),
        ),
        (
            IMPLEMENTATION_IDS[13],
            substitutions(
                (SIGNING_EXEC,
                 "outputs.foldl (fun out output => appendI64 out output.value) ByteArray.empty",
                 "outputs.foldl (fun out output => appendLE out 8 output.value.toNat) ByteArray.empty"),
                (SIGNING_EXEC,
                 "let out := appendI64 out output.value",
                 "let out := appendLE out 8 output.value.toNat"),
            ),
            {SIGNING_EXEC},
            ("signedPreviousOutputEncodingLiteral",),
        ),
    )


def run(root: Path, output: Path) -> tuple[list[dict], list[dict]]:
    """Elaborate normal sources first, then accept only fixed-literal semantic kills."""
    root = root.resolve()
    output = output.resolve()
    lean = root / "lean"
    baseline = output / "baseline"
    baseline.mkdir(parents=True)
    lake = os.environ.get("ZPOON_LAKE", "lake")
    prefix = subprocess.check_output([lake, "env", "lean", "--print-prefix"], cwd=lean, text=True).strip()
    compiler = identity(Path(prefix) / "bin/lean", executable=True)
    witness = identity(lean / WITNESS)
    commands: list[dict] = []
    run_process(lean, baseline, "normal-sources", [lake, "build", *NORMAL_MODULES], commands, timeout=120)
    build = lean / ".lake/build/lib/lean"
    run_process(lean, baseline, "fixed-literals", [compiler["path"], "--json", str(WITNESS)], commands,
                timeout=30, env=os.environ | {"LEAN_PATH": search_path(lean, build)})

    rows: list[dict] = []
    artifacts: list[dict] = [step[stream] for step in commands for stream in ("stdout", "stderr")]
    for identifier, mutations, rebuild, checks in coupled_experiments():
        row, evidence = check_experiment(lean, output / identifier, compiler, build, WITNESS, mutations,
                                         rebuild, checks, "coupled-source-execution")
        record_rebuild(row, rebuild, checks, COUPLED_PROOF_TARGETS[identifier])
        rows.append(row)
        artifacts.extend(evidence)
    for identifier, mutations, rebuild, checks in implementation_experiments():
        row, evidence = check_experiment(lean, output / identifier, compiler, build, WITNESS, mutations,
                                         rebuild, checks, "implementation-only")
        record_rebuild(row, rebuild, checks)
        rows.append(row)
        artifacts.extend(evidence)

    require(tuple(row["id"] for row in rows) == COUPLED_IDS + IMPLEMENTATION_IDS,
            "ZIP 244 mutation campaign did not execute every named control")
    require(identity(Path(compiler["path"]), executable=True) == compiler and identity(lean / WITNESS) == witness,
            "ZIP 244 mutation compiler or frozen witness changed during execution")
    return rows, artifacts
