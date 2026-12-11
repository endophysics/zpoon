#!/usr/bin/env python3
"""Deterministic source and observation controls, not proof-verification fixtures."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import orchard_action_reference as reference
from v6_reference import source_block

PROFILE = (ROOT / "profiles/configured-regtest-nu63.json").read_bytes()
Q = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
BRANCH = {407: 0x4DEC4DF0, 408: 0x4DEC4DF0, 412: 0x5437F330, 419: 0x5437F330, 420: 0x37A5165B}
ZERO = bytes(32)
G = bytes.fromhex("6743f93a6ebda72a8c7c5a2b7fa304fe32b29b4f706aa8f7420f3d8e7a59702f")
TWO_G = bytes.fromhex("2e531e1c54c621a99f89eacdf16cce625469d4b49e076f92ab82c33801315b25")
THREE_G = bytes.fromhex("655c13b821dc720b919898a79eb7bbeb1687fa32904f5b84a694c695173f77be")
FOUR_G = bytes.fromhex("a2fe51c3853041472a370c4bc609d8cdd949e27058a14672abc5c7ea2866f980")
G_Y = "8ef25aaf7ec413a4dbe3ffa766a79e1d426c6d13637f911eaf19193169510e2d"


def le(value):
    return value.to_bytes(32, "little")


def reverse_y(point):
    return point[:-1] + bytes((point[-1] ^ 128,))


def compact(value):
    return bytes((value,)) if value < 253 else b"\xfd" + value.to_bytes(2, "little")


def action(cv=G, nullifier=le(2), rk=G, cmx=le(Q - 1), epk=TWO_G):
    return cv + nullifier + rk + cmx + epk + bytes(660)


def component(rows, *, flags=3, balance=0, anchor=le(2), proof_length=None, tag=1):
    if not rows:
        return b"\0"
    size = 2720 + 2272 * len(rows) if proof_length is None else proof_length
    return (compact(len(rows)) + b"".join(rows) + bytes((flags,)) + balance.to_bytes(8, "little", signed=True)
            + anchor + compact(size) + bytes((tag + 1,)) * size
            + b"".join(bytes((tag + 10 + i,)) * 64 for i in range(len(rows))) + bytes((tag + 20,)) * 64)


def transaction(version, height, orchard=b"\0", ironwood=b"\0", *, inputs=(), outputs=(), branch=None):
    front = bytes((version, 0, 0, 128)) + bytes.fromhex("0a27a726" if version == 5 else "98b684d8")
    front += (BRANCH[height] if branch is None else branch).to_bytes(4, "little")
    front += bytes(4) + height.to_bytes(4, "little")
    return (front + compact(len(inputs)) + b"".join(inputs) + compact(len(outputs)) + b"".join(outputs)
            + b"\0\0" + orchard + (ironwood if version == 6 else b""))


def coinbase_input(height):
    script = height.to_bytes(2, "little")
    return ZERO + b"\xff" * 4 + b"\x03\x02" + script + b"\xff" * 4


def prev_input(prev_hash, index):
    return prev_hash + index.to_bytes(4, "little") + b"\0" + b"\xff" * 4


def expected(txs, height=420, previous=None):
    return reference.read_block(source_block(txs), profile_bytes=PROFILE, height=height,
                                previous_outputs={} if previous is None else previous)


def receipts(expected_bundles):
    # Model receipt shape for testing the comparator only; native qualification
    # must pass actual receipts from the production verification process.
    return deepcopy([{"job": entry.job, "ok": True, "code": "ok", "proofs": 1,
                      "spendSignatures": len(entry.observation["actions"]), "bindingSignatures": 1,
                      "actionAuthorization": entry.observation} for entry in expected_bundles])


class ActionSourceControls(unittest.TestCase):
    def test_identity_coordinates_and_canonical_noncurve_fields(self):
        wire = transaction(5, 407, component([action(cv=ZERO)], proof_length=7))
        record, = expected([wire], 407)
        row, = record.observation["actions"]
        self.assertEqual(row["instance"], [word.hex() for word in (le(2), ZERO, ZERO, le(2), G)]
                         + [G_Y, le(Q - 1).hex(), le(1).hex(), le(1).hex()])
        self.assertEqual(record.observation["proof"], "02" * 7)
        self.assertEqual(record.padded_instances[0][-2:], [le(1).hex(), ZERO.hex()])
        self.assertEqual(record.observation["bindingKey"], ZERO.hex())

    def test_invalid_point_and_field_encodings_separate_from_framing(self):
        cases = (
            ({"nullifier": le(Q)}, {}, "noncanonical-base", "nullifier"),
            ({"cmx": le(Q + 1)}, {}, "noncanonical-base", "cmx"),
            ({}, {"anchor": le(Q)}, "noncanonical-base", "anchor"),
            ({"cv": le(Q)}, {}, "noncanonical-point", "cv"),
            ({"cv": le(2)}, {}, "off-curve", "cv"),
            ({"rk": ZERO}, {}, "identity", "rk"),
            ({"rk": reverse_y(ZERO)}, {}, "off-curve", "rk"),
            ({"epk": ZERO}, {}, "identity", "ephemeralKey"),
        )
        for fields, bundle, cause, field in cases:
            with self.subTest(field=field, cause=cause), self.assertRaisesRegex(
                    reference.ReferenceError, rf"encoding:{cause}:.*\.{field}$"):
                expected([transaction(6, 420, component([action(**fields)], **bundle))])
        with self.assertRaisesRegex(reference.ReferenceError, "source:block-framing"):
            expected([transaction(6, 420, component([action()]))[:-1]])

    def test_revision_and_temporary_orchard_restriction(self):
        for height, revision, arity in ((407, "insecurePreNu62", 9), (412, "fixedPostNu62", 9),
                                         (419, "fixedPostNu62", 9), (420, "postNu63", 10)):
            with self.subTest(height=height):
                row, = expected([transaction(5, height, component([action()]))], height)
                self.assertEqual((row.observation["revision"], len(row.observation["actions"][0]["instance"])),
                                 (revision, arity))
                self.assertEqual(row.padded_instances[0][-1], le(int(height == 420)).hex())
        cases = (
            (5, 408, component([action()]), {}, "orchard-restricted"),
            (5, 412, component([action()], proof_length=4991), {}, "proof-length"),
            (5, 420, component([action()], balance=-1), {}, "orchard-restricted"),
            (5, 420, component([action()]), {"branch": BRANCH[412]}, "branch"),
            (6, 419, component([action()]), {}, "format"),
        )
        for version, height, orchard, tx_args, cause in cases:
            with self.subTest(cause=cause), self.assertRaisesRegex(reference.ReferenceError, f"policy:{cause}"):
                expected([transaction(version, height, orchard, **tx_args)], height)

    def test_schedule_is_read_from_selected_profile(self):
        mainnet = (ROOT / "profiles/zcash-historical-mainnet-v2.json").read_bytes()
        height = 3_428_143
        raw = source_block([transaction(5, height, component([action()]), branch=BRANCH[420])])
        selected, = reference.read_block(raw, profile_bytes=mainnet, height=height, previous_outputs={})
        self.assertEqual(selected.observation["revision"], "postNu63")
        with self.assertRaisesRegex(reference.ReferenceError, "policy:branch"):
            reference.read_block(raw, profile_bytes=mainnet, height=height - 1, previous_outputs={})
        with self.assertRaisesRegex(reference.ReferenceError, "policy:unsupported-era"):
            reference.read_block(raw, profile_bytes=PROFILE, height=height, previous_outputs={})

    def test_pool_specific_flags_and_coinbase_inventory(self):
        orchard, ironwood = expected([transaction(6, 420, component([action()]), component([action()], flags=6))])
        self.assertEqual(orchard.observation["actions"][0]["instance"][-3:], [le(1).hex()] * 3)
        self.assertEqual(ironwood.observation["actions"][0]["instance"][-3:], [ZERO.hex(), le(1).hex(), ZERO.hex()])
        for version, height, pool in ((5, 412, "orchard"), (6, 420, "ironwood")):
            bundle = component([action(), action(nullifier=le(3))], flags=2, balance=-1)
            wire = transaction(version, height, **{pool: bundle}, inputs=[coinbase_input(height)])
            record, = expected([wire], height)
            self.assertEqual(record.job["previousOutputs"], [])
            self.assertEqual([row["signature"] for row in record.observation["actions"]], ["0b" * 64, "0c" * 64])
            self.assertEqual(record.observation["bindingSignature"], "15" * 64)
            with self.assertRaisesRegex(reference.ReferenceError, "context:previous-output-count"):
                expected([wire], height, {0: [{"value": 10, "scriptPubKey": "51"}]})
        for flags, pool in ((4, "ironwood"), (8 | 2, "ironwood"), (4 | 2, "orchard")):
            with self.subTest(flags=flags, pool=pool), self.assertRaisesRegex(reference.ReferenceError, "policy:flags"):
                expected([transaction(6, 420, **{pool: component([action()], flags=flags)})])

    def test_signed_balance_and_commitment_multiplicity(self):
        orchard, ironwood = expected([transaction(6, 420,
            component([action(), action(cv=TWO_G, nullifier=le(3))], balance=1),
            component([action(cv=TWO_G)], balance=-2, flags=7, tag=9))])
        self.assertEqual(orchard.observation["bindingKey"], TWO_G.hex())
        self.assertEqual(ironwood.observation["bindingKey"], FOUR_G.hex())
        zero, = expected([transaction(6, 420, component([action(), action(cv=TWO_G, nullifier=le(3))]))])
        self.assertEqual(zero.observation["bindingKey"], THREE_G.hex())
        self.assertEqual(zero.observation["balance"], 0)
        self.assertNotEqual(zero.observation["bindingKey"], ZERO.hex())
        inverse, = expected([transaction(6, 420, component([action(rk=reverse_y(G))], balance=2))])
        self.assertEqual(inverse.observation["bindingKey"], reverse_y(G).hex())
        self.assertEqual(inverse.observation["actions"][0]["instance"][5],
                         le(Q - int.from_bytes(bytes.fromhex(G_Y), "little")).hex())
        cancelled, = expected([transaction(6, 420, component([action(), action(cv=reverse_y(G))]))])
        self.assertEqual(cancelled.observation["bindingKey"], ZERO.hex())

    def test_exact_spans_at_distinct_occurrences(self):
        same = transaction(6, 420, component([action(), action(cv=TWO_G)], tag=4), component([action()], tag=7))
        transactions = [transaction(6, 420), same, same]
        block = source_block(transactions)
        rows = expected(transactions)
        self.assertEqual([(row.job["txIndex"], row.observation["pool"]) for row in rows],
                         [(1, "orchard"), (1, "ironwood"), (2, "orchard"), (2, "ironwood")])
        spans = []
        for bundle in rows:
            source, observed = bundle.source_spans, bundle.observation
            self.assertEqual(block[slice(*source["transaction"])], same)
            fields = [(source[role], observed[role]) for role in ("anchor", "proof", "bindingSignature")]
            for spans_row, result_row in zip(source["actions"], observed["actions"], strict=True):
                fields += [(spans_row[role], result_row[role]) for role in
                           ("cv", "nullifier", "rk", "cmx", "ephemeralKey", "signature")]
            for span, wire in fields:
                self.assertEqual(block[slice(*span)].hex(), wire)
                spans.append(tuple(span))
        self.assertEqual(len(set(spans)), len(spans))
        self.assertEqual(rows[1].source_spans["bundle"][0], rows[0].source_spans["bundle"][1])
        self.assertEqual(rows[0].observation, rows[2].observation)
        self.assertNotEqual(rows[0].job, rows[2].job)
        self.assertEqual(expected([transaction(6, 420)]), [])

    def test_anchor_digest_difference_and_resolution_order(self):
        for version in (5, 6):
            with self.subTest(version=version):
                old, = expected([transaction(version, 420, component([action()], anchor=le(2)))])
                new, = expected([transaction(version, 420, component([action()], anchor=le(4)))])
                self.assertEqual(new.observation["actions"][0]["instance"][0], le(4).hex())
                if version == 6:
                    self.assertEqual(old.observation["sighash"], new.observation["sighash"])
                else:
                    self.assertNotEqual(old.observation["sighash"], new.observation["sighash"])
        import zip229_reference
        output = (71).to_bytes(8, "little") + b"\x01\x51"
        origin = transaction(6, 420, outputs=[output])
        origin_txid = bytes.fromhex(zip229_reference.txid_tree(zip229_reference.parse(origin))["digest"])
        def spend(tag):
            return transaction(6, 420, component([action()], tag=tag),
                               inputs=[prev_input(origin_txid, 0), prev_input(b"\x42" * 32, 1)])
        # Index 0 is an earlier transaction in this same block. Caller supplies
        # that original output first, and the previous-block output second.
        previous = [{"value": 71, "scriptPubKey": "51"}, {"value": 92, "scriptPubKey": "5253"}]
        correct, = expected([origin, spend(1)], previous={1: previous})
        reordered, = expected([origin, spend(1)], previous={1: previous[::-1]})
        auth_only, = expected([origin, spend(2)], previous={1: previous})
        self.assertNotEqual(correct.observation["sighash"], reordered.observation["sighash"])
        for field, altered in (("value", 93), ("scriptPubKey", "53")):
            with self.subTest(field=field):
                different, = expected([origin, spend(1)], previous={
                    1: [previous[0], {**previous[1], field: altered}],
                })
                self.assertNotEqual(correct.observation["sighash"], different.observation["sighash"])
        self.assertEqual(correct.observation["sighash"], auth_only.observation["sighash"])
        self.assertNotEqual(correct.observation["proof"], auth_only.observation["proof"])
        with self.assertRaisesRegex(reference.ReferenceError, "context:previous-output-count"):
            expected([origin, spend(1)], previous={1: previous[:1]})


class ObservationControls(unittest.TestCase):
    def setUp(self):
        wire = transaction(6, 420, component([action(), action(cv=TWO_G)], tag=3),
                           component([action()], flags=7, balance=-1, tag=8),
                           inputs=[prev_input(b"\xff" * 32, 1), prev_input(b"\x01" * 32, 2)])
        self.bundles = expected([wire, wire], previous={i: [{"value": 10, "scriptPubKey": "51"},
                                                           {"value": 11, "scriptPubKey": "52"}] for i in (0, 1)})
        self.good = receipts(self.bundles)
        self.good.insert(1, {"job": {"kind": 1}})
        reference.match_receipts(self.bundles, self.good)

    def reject(self, mutate, reason):
        actual = deepcopy(self.good)
        mutate(actual)
        with self.assertRaisesRegex(reference.ReferenceError, reason):
            reference.match_receipts(self.bundles, actual)

    def test_omission_duplicate_and_reordered_pool_jobs(self):
        self.reject(lambda rows: rows.pop(), "bundle-inventory")
        self.reject(lambda rows: rows.append(deepcopy(rows[0])), "duplicate")
        self.reject(lambda rows: rows[0].pop("actionAuthorization"), "omitted:.*actionAuthorization")
        self.reject(lambda rows: rows[1].update(actionAuthorization=rows[0]["actionAuthorization"]), "foreign-pool")
        def swap(rows):
            rows[0], rows[2] = rows[2], rows[0]
        self.reject(swap, "context:.*job.kind")
        self.reject(lambda rows: rows[2].update(actionAuthorization=rows[0]["actionAuthorization"]), "content:.*pool")

    def test_context_remains_exact_with_equal_transaction_bytes(self):
        for field in ("profileSha256", "parentHash", "blockHash", "rawSha256", "height"):
            with self.subTest(field=field):
                self.reject(lambda rows: rows[0]["job"].update({field: "00" * 32 if field != "height" else 421}),
                            rf"context:.*job\.{field}")
        self.reject(lambda rows: rows[0]["job"]["previousOutputs"].reverse(), "context:.*previousOutputs")
        self.reject(lambda rows: rows[0]["job"].update(txIndex=False), "type:.*txIndex")

    def test_selected_negative_requires_same_object_observation(self):
        target = (0, "ironwood")
        failed = deepcopy(self.good)
        failed[2].update(ok=False, code="ironwood", proofs=0, spendSignatures=0, bindingSignatures=0)
        reference.match_receipts(self.bundles, failed, invalid_action=target)
        with self.assertRaisesRegex(reference.ReferenceError, "content:.*ok"):
            reference.match_receipts(self.bundles, failed, invalid_action=(1, "ironwood"))
        with self.assertRaisesRegex(reference.ReferenceError, "missing-invalid-target"):
            reference.match_receipts(self.bundles, failed, invalid_action=(2, "ironwood"))
        failed[2].pop("actionAuthorization")
        with self.assertRaisesRegex(reference.ReferenceError, "omitted:.*actionAuthorization"):
            reference.match_receipts(self.bundles, failed, invalid_action=target)

    def test_row_key_and_shape_substitution(self):
        def foreign_row(rows):
            actions = rows[0]["actionAuthorization"]["actions"]
            actions[0] = {**actions[1], "ordinal": 0}
        self.reject(foreign_row, r"content:.*actions\[0\]\.cv")
        def drop_row_value(rows):
            rows[0]["actionAuthorization"]["actions"][0]["instance"].pop()
        self.reject(drop_row_value, "cardinality:.*instance")
        def transpose(rows):
            vector = rows[0]["actionAuthorization"]["actions"][0]["instance"]
            vector[1], vector[2] = vector[2], vector[1]
        self.reject(transpose, "content:.*instance")
        def foreign_signature(rows):
            actions = rows[0]["actionAuthorization"]["actions"]
            actions[0]["signature"] = actions[1]["signature"]
        self.reject(foreign_signature, "content:.*signature")
        for key in ("sighash", "proof", "bindingSignature"):
            with self.subTest(key=key):
                self.reject(lambda rows: rows[0]["actionAuthorization"].update({key: rows[0]["actionAuthorization"][key].replace(
                    rows[0]["actionAuthorization"][key][:2], "ff", 1)}), f"content:.*{key}")
        self.reject(lambda rows: rows[2]["actionAuthorization"].update(
            bindingKey=rows[0]["actionAuthorization"]["bindingKey"]), "content:.*bindingKey")
        self.reject(lambda rows: rows[0]["actionAuthorization"].update(balance=False), "type:.*balance")
        self.reject(lambda rows: rows[0]["actionAuthorization"].update(privateWitness=""), "shape:.*actionAuthorization")
        self.reject(lambda rows: rows[0].update(proofs=True), "type:.*proofs")
        self.reject(lambda rows: rows[0].update(spendSignatures=1), "content:.*spendSignatures")


class EvidenceInventoryControls(unittest.TestCase):
    def test_approved_protocol_pin_matches_selected_source(self):
        from orchard_action_evidence import _protocol_source

        _protocol_source(ROOT)

    def test_protocol_pin_rejects_source_lock_and_expectation_changes(self):
        import orchard_action_evidence as evidence

        with TemporaryDirectory() as directory:
            root = Path(directory)
            lock = root / "atlas/source/source.lock.json"
            source = root / "atlas/source/zcash-zips-source/protocol/protocol.tex"
            source.parent.mkdir(parents=True)
            content = b"reviewed protocol"
            digest = sha256(content).hexdigest()
            revision = "a" * 40
            source.write_bytes(content)
            lock.write_text(json.dumps({"commit": revision, "protocol_sha256": digest}))
            with patch.object(evidence, "_PROTOCOL", revision), patch.object(evidence, "_PROTOCOL_SHA", digest):
                evidence._protocol_source(root)
                source.write_bytes(content + b" changed")
                with self.assertRaisesRegex(ValueError, "Action protocol source pin or content differs"):
                    evidence._protocol_source(root)
                source.write_bytes(content)
                for changed in ({"commit": "b" * 40, "protocol_sha256": digest},
                                {"commit": revision, "protocol_sha256": "0" * 64}):
                    lock.write_text(json.dumps(changed))
                    with self.assertRaisesRegex(ValueError, "Action protocol source pin or content differs"):
                        evidence._protocol_source(root)
                lock.write_text(json.dumps({"commit": revision, "protocol_sha256": digest}))
                with patch.object(evidence, "_PROTOCOL", "b" * 40):
                    with self.assertRaisesRegex(ValueError, "Action protocol source pin or content differs"):
                        evidence._protocol_source(root)
                with patch.object(evidence, "_PROTOCOL_SHA", "0" * 64):
                    with self.assertRaisesRegex(ValueError, "Action protocol source pin or content differs"):
                        evidence._protocol_source(root)

    def test_evidence_case_omission_substitution_and_relabel(self):
        from orchard_action_evidence import _inventory

        rows = [{"id": f"orchard-action-accepted-h{height}", "receiptLevel": "genuine-native-accepted"}
                for height in (407, 412, 413, 415, 420, 422, 424)]
        rows.extend({"id": f"orchard-action-rejected-{selector}", "receiptLevel": "genuine-native-rejected"}
                    for selector in ("h422-old-circuit", "h424-ironwood-proof"))
        rows.append({"id": "orchard-action-independent-reference-controls", "receiptLevel": "standalone-reference"})
        _inventory(rows)
        refused = (
            rows[1:],
            [rows[1], *rows[1:]],
            [{"id": "orchard-action-accepted-h429", "receiptLevel": rows[0]["receiptLevel"]}, *rows[1:]],
            [*rows[:-1], {**rows[-1], "receiptLevel": "genuine-native-accepted"}],
        )
        for variant in refused:
            with self.assertRaisesRegex(ValueError, "missing, duplicate, substituted or mislabeled"):
                _inventory(variant)

    def test_unconsumed_foreign_action_plan_is_rejected(self):
        from orchard_action_evidence import _check_action_plan

        source = transaction(6, 420, component([action()]), component([action()], flags=7))
        bundles = expected([source])
        orchard, ironwood = (bundle.job for bundle in bundles)
        _check_action_plan([orchard, {"kind": 1}, ironwood], bundles, "prepared")
        # A first invalid primitive stops execution, so receipt-only comparison
        # cannot see an extra foreign verification scheduled after that point.
        with self.assertRaisesRegex(ValueError, "prepared Action job inventory differs"):
            _check_action_plan([orchard, ironwood, {**ironwood, "txIndex": 3}], bundles, "unconsumed-extra")
        with self.assertRaisesRegex(ValueError, r"prepared-Action-job\[1\].txIndex"):
            _check_action_plan([orchard, {**ironwood, "txIndex": 3}], bundles, "unconsumed-substitute")
        with self.assertRaisesRegex(ValueError, "prepared job kinds are not exact integers"):
            _check_action_plan([orchard, ironwood, {**ironwood, "kind": "15"}], bundles, "untyped-extra")


    @staticmethod
    def repair_gap(messages, first=1, stop=None):
        from historical_capture import SessionCapture
        from orchard_action_evidence import _check_repair_gap

        with TemporaryDirectory() as directory:
            root = Path(directory)
            stdin, stdout, ledger = (root / part for part in ("stdin", "stdout", "frames"))
            frames, streams = [], {"request": bytearray(), "response": bytearray()}
            for number, (direction, tag) in enumerate(messages, 1):
                field = "command" if direction == "request" else "outcome"
                raw = json.dumps({"schemaVersion": 2, field: tag}).encode()
                stream = streams[direction]
                row = {"sequence": number, "direction": direction, "offset": len(stream),
                       "bytes": len(raw), "sha256": sha256(raw).hexdigest()}
                frames.append(json.dumps(row) + "\n")
                stream.extend(raw + b"\n")
            stdin.write_bytes(streams["request"])
            stdout.write_bytes(streams["response"])
            ledger.write_text("".join(frames))
            return _check_repair_gap(SessionCapture(stdin, stdout, ledger), first,
                                     len(frames) + 1 if stop is None else stop, "repair")

    def test_repair_gap_with_paged_snapshots(self):
        # A later acceptance belongs to the healthy request, not the gap.
        rows = [("request", "finalize"), ("response", "rejected"), ("request", "snapshot"),
                ("response", "snapshot_begin"), ("response", "snapshot_page"), ("response", "snapshot_page"),
                ("response", "snapshot_end"), ("request", "prepare"), ("response", "prepared"),
                ("request", "finalize"), ("response", "rejected"), ("request", "prepare"),
                ("response", "prepared"), ("request", "finalize"), ("response", "accepted")]
        self.assertEqual(self.repair_gap(rows, first=3, stop=12),
                         {"firstSequence": 3, "nextPrepareSequence": 12, "snapshots": 1,
                          "snapshotPages": 2, "prepares": 1, "finalizes": 1, "rejections": 1})

    def test_repair_gap_refuses_interposed_state_changes(self):
        for rows, diagnostic in (
            ([("request", "init"), ("response", "initialized")], "unexpected intervening worker request"),
            ([("request", "finalize"), ("response", "accepted")], "unexpected intervening worker reply"),
            ([("request", "snapshot"), ("response", "snapshot_begin"), ("response", "accepted")],
             "unexpected intervening worker reply"),
            ([("request", "snapshot"), ("response", "snapshot_begin")], "truncated intervening worker reply"),
        ):
            with self.subTest(rows=rows), self.assertRaisesRegex(ValueError, diagnostic):
                self.repair_gap(rows)

    def test_report_separates_and_rechecks_retained_inputs(self):
        from observations import identity
        from orchard_action_evidence import _publish

        with TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            output = root / "mixed"
            output.mkdir()
            raw, script = root / "historical-input.raw", root / "reference.py"
            stdout, stderr = output / "reference.stdout.log", output / "reference.stderr.log"
            for path, data in ((raw, b"historical bytes"), (script, b"reference source"),
                               (stdout, b"reference controls passed"), (stderr, b"")):
                path.write_bytes(data)
            control = {"script": identity(script), "stdout": identity(stdout), "stderr": identity(stderr)}
            inputs = [identity(raw)]
            artifacts = _publish(output, {"original-authorization": 1}, {}, [], inputs, control)
            self.assertEqual({Path(item["path"]) for item in artifacts},
                             {stdout, stderr, output / "orchard-action-evidence.json"})
            report = json.loads((output / "orchard-action-evidence.json").read_bytes())
            self.assertEqual(report["authorities"]["inputs"], [*inputs, identity(script)])
            for path in (raw, script):
                original = path.read_bytes()
                path.write_bytes(original[:-1] + b"!")
                with self.subTest(path=path.name), self.assertRaisesRegex(ValueError, "changed during qualification"):
                    _publish(output, {"original-authorization": 1}, {}, [], inputs, control)
                path.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
