"""Frozen-source Lean mutation campaign for the transaction-level ZIP 229 gate."""
from __future__ import annotations

import os
from pathlib import Path

from observations import identity
from qualification import require, run_process
from v5_wire_mutations import check_experiment, compilation_order, substitute
from lean_artifacts import search_path
from v6_mutation_evidence import _successful_lake_build, _successful_lean_build, select_tools
from v6_wire_mutations import _omit_late_v6_from_plan

WITNESS = Path("Tests/Zip229Mutations.lean")
PREPARED = Path("Tests/Zip229Prepared.lean")
EFFECT = Path("Zcash/Transaction/Digest/V6/Exec.lean")
EFFECT_SPEC = EFFECT.with_name("Spec.lean")
EFFECT_PROOFS = EFFECT.with_name("Proofs.lean")
EFFECT_PROPERTIES = EFFECT.with_name("EffectProperties.lean")
IDENTITY = Path("Zcash/Transaction/Identity/V6/Exec.lean")
AUTH = Path("Zcash/Transaction/AuthorizationCommitment/V6/Exec.lean")
SIGN = Path("Zcash/Transaction/SignatureDigest/V6/Exec.lean")
MIXED_PROJECTION = Path("Zcash/Validation/Historical/MixedBlockProjectionExec.lean")
MIXED_COMMITMENTS = MIXED_PROJECTION.with_name("MixedBlockCommitmentsExec.lean")
MIXED_STAGED = MIXED_PROJECTION.with_name("MixedBlockCommitmentsStaged.lean")
PREFIX = MIXED_PROJECTION.with_name("V6PrefixExec.lean")
CONTEXT = PREFIX.with_name("V6PreparedContextExec.lean")
USE = PREFIX.with_name("V6SignatureDigestExec.lean")
PREPARED_STAGED = PREFIX.with_name("V6PreparedSigningStaged.lean")
USE_SPEC = USE.with_name("V6SignatureDigestSpec.lean")
USE_PROOFS = USE.with_name("V6SignatureDigestProofs.lean")
COUPLED = {EFFECT_SPEC, EFFECT, EFFECT_PROOFS, EFFECT_PROPERTIES, IDENTITY, IDENTITY.with_name("Spec.lean"),
           IDENTITY.with_name("Proofs.lean"), SIGN, SIGN.with_name("Spec.lean"), SIGN.with_name("Proofs.lean")}

MUTATION_INVENTORY = (
    ("zip229-ironwood-domain-coupled", "coupled-source-executable"),
    ("zip229-ironwood-signature-ordinal-zero-coupled", "coupled-source-executable"),
    ("zip229-identity-omit-ironwood", "executable"),
    ("zip229-authorization-omit-ironwood", "executable"),
    ("zip229-signature-omit-ironwood", "executable"),
    ("zip229-spend-transposition", "executable"),
    ("zip229-anchor-in-sapling-effect", "executable"),
    ("zip229-sapling-anchor-before-binding", "executable"),
    ("zip229-output-only-synthetic-anchor", "executable"),
    ("zip229-action-anchor-before-binding", "executable"),
    ("zip229-action-proof-length-in-auth", "executable"),
    ("zip229-mask-action-flags", "executable"),
    ("zip229-none-single-drop-sequences", "executable"),
    ("zip229-selected-script-from-input", "executable"),
    ("zip229-truncate-hash-type", "executable"),
    ("zip229-single-output-guard-removed", "executable"),
    ("zip229-omit-late-v6", "executable"),
    ("zip229-trust-v6-predecessor-dto", "consumer"),
    ("zip229-copy-orchard-action-signature-to-ironwood", "consumer"),
    ("zip229-collapse-script-request-identity", "consumer"),
    ("zip229-sapling-signature-ordinal-zero", "consumer"),
    ("zip229-orchard-signature-ordinal-zero", "consumer"),
    ("zip229-ironwood-signature-ordinal-zero", "consumer"),
)


def _swap(old, new):
    return lambda text: substitute(text, old, new)


def _coupled_domain(text, occurrences):
    original = '(Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActCH_v6")'
    require(text.count(original) == occurrences, "ZIP229 coupled domain change has an unreviewed source footprint")
    return text.replace(original, '(Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActCHash")')

def _replace_once(text, old, new, name):
    require(text.count(old) == 1, f"{name} has an unreviewed source footprint")
    return text.replace(old, new, 1)


def _ironwood_signature_ordinal_zero_spec(text):
    text = _replace_once(text,
        "  | .ironwoodAction index =>\n"
        "      ∃ action tail signature, view.ironwood.actions[index]? = some action ∧\n"
        "        view.ironwood.tail = some tail ∧ tail.actionSigs[index]? = some signature",
        "  | .ironwoodAction index =>\n"
        "      ∃ action tail signature, view.ironwood.actions[index]? = some action ∧\n"
        "        view.ironwood.tail = some tail ∧ tail.actionSigs[0]? = some signature",
        "ZIP229 Ironwood zero-signature relation")
    return _replace_once(text,
        "  | .ironwoodAction index =>\n"
        "      ∃ action tail, view.ironwood.actions[index]? = some action ∧\n"
        "        view.ironwood.tail = some tail ∧ tail.actionSigs[index]? = some span",
        "  | .ironwoodAction index =>\n"
        "      ∃ action tail, view.ironwood.actions[index]? = some action ∧\n"
        "        view.ironwood.tail = some tail ∧ tail.actionSigs[0]? = some span",
        "ZIP229 Ironwood zero-signature locator")


def _ironwood_signature_ordinal_zero_exec(text):
    return _replace_once(text,
        "  | .ironwoodAction index =>\n"
        "      match view.ironwood.actions[index]?, view.ironwood.tail with\n"
        "      | some _, some tail =>\n"
        "          match tail.actionSigs[index]? with",
        "  | .ironwoodAction index =>\n"
        "      match view.ironwood.actions[index]?, view.ironwood.tail with\n"
        "      | some _, some tail =>\n"
        "          match tail.actionSigs[0]? with",
        "ZIP229 Ironwood zero-signature executable")


def _ironwood_signature_ordinal_zero_proofs(text):
    text = _replace_once(text,
        "  | ironwoodAction index =>\n"
        "      cases action : view.ironwood.actions[index]? with\n"
        "      | none => simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action]\n"
        "      | some actionView =>\n"
        "          cases tail : view.ironwood.tail with\n"
        "          | none => simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action, tail]\n"
        "          | some tailView =>\n"
        "              cases signature : tailView.actionSigs[index]? <;>\n"
        "                simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action, tail, signature]",
        "  | ironwoodAction index =>\n"
        "      cases action : view.ironwood.actions[index]? with\n"
        "      | none => simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action]\n"
        "      | some actionView =>\n"
        "          cases tail : view.ironwood.tail with\n"
        "          | none => simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action, tail]\n"
        "          | some tailView =>\n"
        "              cases signature : tailView.actionSigs[0]? <;>\n"
        "                simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action, tail, signature]",
        "ZIP229 Ironwood zero-signature equivalence proof")
    return _replace_once(text,
        "  | ironwoodAction index =>\n"
        "      obtain ⟨action, tail, actionAt, tailAt, selectedAt⟩ := selected\n"
        "      obtain ⟨sourceTail, signature, actionFirst, actionLast, afterActions, signatureFirst,\n"
        "        signatureLast, sourceTailAt, signatureAt, actionWire, tailWire, signatureWire, actionBytes,\n"
        "        signatureBytes, actionLimit, signatureLimit, actionLower, actionBeforeSignature,\n"
        "        signatureUpper⟩ :=\n"
        "        fields_ironwood_action_signature_association occurrence.computed.exact\n"
        "          (by change view.ironwood.actions[index]? = some action; exact actionAt)\n"
        "      have tailEq : sourceTail = tail := Option.some.inj (sourceTailAt.symm.trans tailAt)\n"
        "      subst sourceTail\n"
        "      have selectedEq : signature = span := Option.some.inj (signatureAt.symm.trans selectedAt)\n"
        "      subst signature\n"
        "      exact ⟨signatureFirst, signatureLast,\n"
        "        by simpa [Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes] using signatureWire,\n"
        "        signatureBytes.trans sourceBytes, signatureLimit⟩",
        "  | ironwoodAction index =>\n"
        "      obtain ⟨action, tail, actionAt, tailAt, selectedAt⟩ := selected\n"
        "      have firstAction : ∃ action, view.ironwood.actions[0]? = some action := by\n"
        "        cases actions : view.ironwood.actions with\n"
        "        | nil => simp [actions] at actionAt\n"
        "        | cons action rest => exact ⟨action, by simp [actions]⟩\n"
        "      obtain ⟨first, firstAt⟩ := firstAction\n"
        "      obtain ⟨sourceTail, signature, actionFirst, actionLast, afterActions, signatureFirst,\n"
        "        signatureLast, sourceTailAt, signatureAt, actionWire, tailWire, signatureWire, actionBytes,\n"
        "        signatureBytes, actionLimit, signatureLimit, actionLower, actionBeforeSignature,\n"
        "        signatureUpper⟩ :=\n"
        "        fields_ironwood_action_signature_association occurrence.computed.exact\n"
        "          (by change view.ironwood.actions[0]? = some first; exact firstAt)\n"
        "      have tailEq : sourceTail = tail := Option.some.inj (sourceTailAt.symm.trans tailAt)\n"
        "      subst sourceTail\n"
        "      have selectedEq : signature = span := Option.some.inj (signatureAt.symm.trans selectedAt)\n"
        "      subst signature\n"
        "      exact ⟨signatureFirst, signatureLast,\n"
        "        by simpa [Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes] using signatureWire,\n"
        "        signatureBytes.trans sourceBytes, signatureLimit⟩",
        "ZIP229 Ironwood zero-signature source proof")


def experiments():
    # The coupled mutant rebuilds the actual source and executable proof roots;
    # the independent literal, not a syntax/proof break, detects the change.
    yield ("zip229-ironwood-domain-coupled", "coupled-source-executable", {
        EFFECT_SPEC: lambda text: _coupled_domain(text, 1),
        EFFECT: lambda text: _coupled_domain(text, 1),
        EFFECT_PROOFS: lambda text: _coupled_domain(text, 2),
        EFFECT_PROPERTIES: lambda text: _coupled_domain(text, 2),
    }, COUPLED, WITNESS, ("zip229IronwoodCompactDomain",))
    yield ("zip229-ironwood-signature-ordinal-zero-coupled", "coupled-source-executable", {
        USE_SPEC: _ironwood_signature_ordinal_zero_spec,
        USE: _ironwood_signature_ordinal_zero_exec,
        USE_PROOFS: _ironwood_signature_ordinal_zero_proofs,
    }, {USE_SPEC, USE, USE_PROOFS, PREPARED_STAGED}, PREPARED, ("ironwoodOrdinalOne",))
    cases = (
        ("identity-omit-ironwood", IDENTITY, ", ironwoodNode view]", "]", "zip229IdentityIronwood"),
        ("authorization-omit-ironwood", AUTH,
         "    , Node.leaf .v6AuthIronwood ironwoodPersonalization (ironwoodAuthorizationMessage view) ]", "    ]",
         "zip229AuthIronwood"),
        ("signature-omit-ironwood", SIGN,
         ",\n      Zcash.Transaction.Digest.V6.ironwoodNode view]", "]", "zip229SignatureIronwood"),
        ("spend-transposition", EFFECT,
         "  spends.foldl (fun out spend =>\n"
         "    (out.fastAppend spend.cv.toWireBytes).fastAppend spend.rk.toWireBytes) ByteArray.empty\n",
         "  let front := spends.foldl (fun out s => out.fastAppend s.cv.toWireBytes) ByteArray.empty\n"
         "  spends.foldl (fun out s => out.fastAppend s.rk.toWireBytes) front\n", "zip229SpendFieldOrder"),
        ("anchor-in-sapling-effect", EFFECT,
         '(saplingSpendNoncompactMessage spends)',
         '(saplingSpendNoncompactMessage spends ++ (view.sapling.anchor.map (fun a => a.1.toWireBytes)).getD ByteArray.empty)',
         "zip229SpendFieldOrder"),
        ("sapling-anchor-before-binding", AUTH,
         "        view.sapling.bindingSig.toList.map (·.extract view.bytes) ++\n"
         "          (if view.sapling.spends = [] then [] else view.sapling.anchor.toList.map (fun anchor => anchor.1.toWireBytes))",
         "        (if view.sapling.spends = [] then [] else view.sapling.anchor.toList.map (fun anchor => anchor.1.toWireBytes)) ++\n"
         "          view.sapling.bindingSig.toList.map (·.extract view.bytes)", "zip229SaplingAnchorLast"),
        ("output-only-synthetic-anchor", AUTH, "if view.sapling.spends = [] then [] else view.sapling.anchor",
         "if view.sapling.spends = [] then (if view.sapling.outputs = [] then [] else [ByteArray.mk (Array.replicate 32 0)]) else view.sapling.anchor",
         "zip229NoOutputOnlyAnchor"),
        ("action-anchor-before-binding", AUTH, "[tail.bindingSig.extract bytes, tail.anchor.toWireBytes]",
         "[tail.anchor.toWireBytes, tail.bindingSig.extract bytes]", "zip229ActionAuthMessages"),
        ("action-proof-length-in-auth", AUTH, "tail.proof.extract bytes ::",
         "appendVarBytes ByteArray.empty (tail.proof.extract bytes) ::", "zip229ActionAuthMessages"),
        ("mask-action-flags", EFFECT, "let suffix := appendLE ByteArray.empty 1 tail.flags.toNat",
         "let suffix := appendLE ByteArray.empty 1 (tail.flags.toNat % 4)", "zip229ActionFlags"),
        ("none-single-drop-sequences", SIGN,
         "  if anyoneCanPay hashType then\n    emptyNode .v5Sequence",
         "  if anyoneCanPay hashType || noneMode hashType || singleMode hashType then\n    emptyNode .v5Sequence",
         "zip229KeepSequences"),
        ("selected-script-from-input", SIGN,
         "  Zcash.Transaction.SignatureDigest.V5.selectedInputMessage view.common context index",
         "  let changed := context.previousOutputs.modify index fun output =>\n"
         "    { output with scriptPubKey := (view.inputs[index]?.map (·.scriptSig.extract view.bytes)).getD ByteArray.empty }\n"
         "  Zcash.Transaction.SignatureDigest.V5.selectedInputMessage view.common { context with previousOutputs := changed } index",
         "zip229OuterScript"),
        ("truncate-hash-type", SIGN,
         "  if _ : LegalHashType hashType then", "  if _ : LegalHashType (Int.ofNat (hashTypeByte hashType).toNat) then",
         "zip229WideHashType"),
        ("single-output-guard-removed", SIGN, "if index < view.outputs.length then .ok () else .error .singleOutput",
         "pure ()", "zip229RejectSingleWithoutOutput"),
    )
    for name, file, old, new, witness in cases:
        rebuild = {file, IDENTITY, SIGN} if file == EFFECT else {file}
        yield f"zip229-{name}", "executable", {file: _swap(old, new)}, rebuild, WITNESS, (witness,)
    yield ("zip229-omit-late-v6", "executable",
           {MIXED_PROJECTION: _omit_late_v6_from_plan}, {MIXED_PROJECTION, MIXED_COMMITMENTS, MIXED_STAGED},
           WITNESS, ("zip229WholeBlockRetainsFinalV6", "zip229LateV6AdmissionNoExchange"))
    yield ("zip229-trust-v6-predecessor-dto", "consumer",
           {PREFIX: _swap("    if projected ≠ dto then throw (.mismatch ordinal)",
                          "    match view with\n"
                          "    | .v6 _ => pure ()\n"
                          "    | _ => if projected ≠ dto then throw (.mismatch ordinal)")},
           {PREFIX, CONTEXT, USE, PREPARED_STAGED}, PREPARED,
           ("forgedPredecessorIdentityRejected", "forgedPredecessorAmountRejected", "forgedPredecessorScriptRejected"))
    yield ("zip229-copy-orchard-action-signature-to-ironwood", "consumer",
           {USE: _swap("match view.ironwood.actions[index]?, view.ironwood.tail with",
                       "match view.orchard.actions[index]?, view.orchard.tail with")},
           {USE, PREPARED_STAGED}, PREPARED, ("preparedUses", "ironwoodOrdinalOne"))
    yield ("zip229-collapse-script-request-identity", "consumer",
           {PREPARED_STAGED: _swap("(some (2 * request.requestId))", "(some (2 * request.inputIndex))")},
           {PREPARED_STAGED}, PREPARED, ("stagedPlanScopes",))
    yield ("zip229-sapling-signature-ordinal-zero", "consumer",
           {USE: _swap("match view.sapling.spends[index]?, view.sapling.spendAuthSigs[index]? with",
                       "match view.sapling.spends[index]?, view.sapling.spendAuthSigs[0]? with")},
           {USE, PREPARED_STAGED}, PREPARED, ("saplingOrdinalOne",))
    yield ("zip229-orchard-signature-ordinal-zero", "consumer",
           {USE: _swap("  | .orchardAction index =>\n"
                       "      match view.orchard.actions[index]?, view.orchard.tail with\n"
                       "      | some _, some tail =>\n"
                       "          match tail.actionSigs[index]? with",
                       "  | .orchardAction index =>\n"
                       "      match view.orchard.actions[index]?, view.orchard.tail with\n"
                       "      | some _, some tail =>\n"
                       "          match tail.actionSigs[0]? with")},
           {USE, PREPARED_STAGED}, PREPARED, ("orchardOrdinalOne",))
    yield ("zip229-ironwood-signature-ordinal-zero", "consumer",
           {USE: _ironwood_signature_ordinal_zero_exec},
           {USE, PREPARED_STAGED}, PREPARED, ("ironwoodOrdinalOne",))


def run(root, output, commands, artifacts):
    lean = root / "lean"
    work = output / "zip229-mutations"
    baseline = work / "baseline"
    baseline.mkdir(parents=True)
    lake, compiler = select_tools(lean)
    witnesses = {path: identity(lean / path) for path in (WITNESS, PREPARED)}
    baseline_steps = []
    targets = ["Tests.Zip229Mutations", "Tests.Zip229ModeApplications", "Tests.WireV6Mutations", "Tests.WirePreV5IdentityDomain",
               "Zcash.Transaction.Identity.V6.Proofs", "Zcash.Transaction.SignatureDigest.V6.Proofs",
               "Zcash.Validation.Historical.V6SignatureDigestProofs",
               "Zcash.Validation.Historical.V6PreparedSigningStaged"]
    run_process(lean, baseline, "unchanged-literals", [lake, "build", *targets], baseline_steps, timeout=120)
    _successful_lake_build(baseline, "ZIP229 baseline")
    build = lean / ".lake/build/lib/lean"
    env = os.environ | {"LEAN_PATH": search_path(lean, build)}
    for source in (*witnesses, Path("Tests/WireV6Mutations.lean"), Path("Tests/WirePreV5IdentityDomain.lean")):
        name = f"literal-{source.stem}"
        run_process(lean, baseline, name, [compiler["path"], "--json", str(source)], baseline_steps, env=env, timeout=30)
        _successful_lean_build(baseline, name, f"ZIP229 {name}")
    positive = {"id": "zip229-unchanged-compiled-literals", "executions": 1, "outcome": "matched", "compiler": compiler,
                "witnesses": list(witnesses.values()), "commands": baseline_steps}
    commands.append(positive)
    artifacts.extend(step[stream] for step in baseline_steps for stream in ("stdout", "stderr"))
    rows = [positive]
    for identifier, category, changes, rebuild, witness, assertions in experiments():
        case = work / identifier
        row, evidence = check_experiment(lean, case, compiler, build, witness, changes, rebuild, assertions,
                                         category, json_build_diagnostics=True)
        actual_rebuild = {Path(path) for path in row["rebuildModules"]}
        modules = row["modules"]
        for relative, step, module in zip(compilation_order(lean, actual_rebuild), row["commands"][:-1], modules,
                                          strict=True):
            _successful_lean_build(case, step["label"], f"{identifier} {step['label']}")
            require(module["olean"]["bytes"] > 0, f"{identifier}: missing compiled {relative} artifact")
        require(row["commands"][-1]["stderr"]["bytes"] == 0, f"{identifier}: witness stderr contradicts semantic result")
        row.update(executions=1, independentWitnesses=list(assertions), modules=modules)
        artifacts.extend(evidence)
        commands.append(row)
        rows.append(row)
    require(len(rows) == len(MUTATION_INVENTORY) + 1 and
            tuple((row["id"], row["class"]) for row in rows[1:]) == MUTATION_INVENTORY,
            "ZIP229 mutation inventory differs")
    require(all(identity(lean / path) == recorded for path, recorded in witnesses.items())
            and identity(Path(compiler["path"]), executable=True) == compiler,
            "ZIP229 selected mutation source or compiler changed")
    return rows
