"""Frozen-source Lean mutation campaign for the transaction-level ZIP 229 gate."""
from __future__ import annotations

import os
from pathlib import Path

from observations import identity
from qualification import require, run_process
from v5_wire_mutations import check_experiment, compilation_order, substitute
from v6_mutation_evidence import _successful_lake_build, _successful_lean_build, select_tools
from v6_wire_mutations import _omit_late_v6_from_plan

WITNESS = Path("Tests/Zip229Mutations.lean")
PREPARED = Path("Tests/Zip229Prepared.lean")
EFFECT = Path("Zcash/Transaction/Digest/V6/Exec.lean")
EFFECT_SPEC = EFFECT.with_name("Spec.lean")
EFFECT_PROOFS = EFFECT.with_name("Proofs.lean")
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
COUPLED = {EFFECT_SPEC, EFFECT, EFFECT_PROOFS, IDENTITY, IDENTITY.with_name("Spec.lean"),
           IDENTITY.with_name("Proofs.lean"), SIGN, SIGN.with_name("Spec.lean"), SIGN.with_name("Proofs.lean")}


def _swap(old, new):
    return lambda text: substitute(text, old, new)


def _coupled_domain(text, occurrences):
    original = '"ZTxIdIrnActCH_v6"'
    require(text.count(original) == occurrences, "ZIP229 coupled domain change has an unreviewed source footprint")
    return text.replace(original, '"ZTxIdOrcActCHash"')


def experiments():
    # The coupled mutant rebuilds the actual source and executable proof roots;
    # the independent literal, not a syntax/proof break, detects the change.
    yield ("zip229-ironwood-domain-coupled", "coupled-source-executable", {
        EFFECT_SPEC: lambda text: _coupled_domain(text, 1),
        EFFECT: lambda text: _coupled_domain(text, 1),
        EFFECT_PROOFS: lambda text: _coupled_domain(text, 2),
    }, COUPLED, WITNESS, ("zip229IronwoodCompactDomain",))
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
    yield ("zip229-weaken-mixed-v6-capability", "executable",
           {MIXED_PROJECTION: _omit_late_v6_from_plan}, {MIXED_PROJECTION, MIXED_COMMITMENTS, MIXED_STAGED},
           WITNESS, ("zip229WholeBlockStillRefuses",))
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
           {USE, PREPARED_STAGED}, PREPARED, ("preparedUses",))
    yield ("zip229-collapse-script-request-identity", "consumer",
           {PREPARED_STAGED: _swap("(some (2 * request.requestId))", "(some (2 * request.inputIndex))")},
           {PREPARED_STAGED}, PREPARED, ("stagedPlanScopes",))


def run(root, output, commands, artifacts):
    lean = root / "lean"
    work = output / "zip229-mutations"
    baseline = work / "baseline"
    baseline.mkdir(parents=True)
    lake, compiler = select_tools(lean)
    witnesses = {path: identity(lean / path) for path in (WITNESS, PREPARED)}
    baseline_steps = []
    targets = ["Tests.Zip229Mutations", "Tests.WireV6Mutations", "Tests.WirePreV5IdentityDomain",
               "Zcash.Transaction.Identity.V6.Proofs", "Zcash.Transaction.SignatureDigest.V6.Proofs",
               "Zcash.Validation.Historical.V6PreparedSigningStaged"]
    run_process(lean, baseline, "unchanged-literals", [lake, "build", *targets], baseline_steps, timeout=120)
    _successful_lake_build(baseline, "ZIP229 baseline")
    build = lean / ".lake/build/lib/lean"
    env = os.environ | {"LEAN_PATH": str(build)}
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
        modules = []
        for relative, step in zip(compilation_order(lean, rebuild), row["commands"][:-1], strict=True):
            _successful_lean_build(case, step["label"], f"{identifier} {step['label']}")
            olean = identity((case / "oleans" / relative).with_suffix(".olean"))
            require(olean["bytes"] > 0, f"{identifier}: missing compiled {relative} artifact")
            modules.append({"module": str(relative), "source": identity(case / "source" / relative), "olean": olean})
        require(row["commands"][-1]["stderr"]["bytes"] == 0, f"{identifier}: witness stderr contradicts semantic result")
        row.update(executions=1, independentWitnesses=list(assertions), modules=modules)
        artifacts.extend(evidence)
        artifacts.extend(module[key] for module in modules for key in ("source", "olean"))
        commands.append(row)
        rows.append(row)
    require(len(rows) == 20 and len({row["id"] for row in rows}) == len(rows)
            and rows[1]["class"] == "coupled-source-executable", "ZIP229 mutation inventory differs")
    require(all(identity(lean / path) == recorded for path, recorded in witnesses.items())
            and identity(Path(compiler["path"]), executable=True) == compiler,
            "ZIP229 selected mutation source or compiler changed")
    return rows
