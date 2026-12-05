"""Qualify ZIP 229 original bytes, not V6 digests or consensus admission."""
from __future__ import annotations

from collections import Counter
from copy import deepcopy
from hashlib import sha256
from pathlib import Path

from historical_v5_bytes import _dump, _load_json, _strict_equal
from integrity import read_contract
from observations import canonical_hash, identity, source_closure
from qualification import QualificationError, require, run_process, run_unittest_controls
from v6_mutation_evidence import consume_mutations, select_tools
import v6_cases
import v6_reference
import v6_writer_cases

GATE = "v6-original-byte-component"
TARGET = "historical_v6_probe"
ZEBRA_TARGET = "v6-zebra-observe"
LEAN_RUN, NATIVE_RUN = "lean-v6-original-bytes", "zebra-v6-original-bytes"
SYNTHETIC_INPUT_SHA256 = "ba7c1e583283b22aa8cf3cc969cad2e44fa8e9033286e9ccb044c5bbf2d06268"
NORMALIZED_INPUT_SHA256 = "07b641e83c4f30f328303746cc35211565e9b2af62e7051db059755167856d6f"
WRITER_MATRIX_SHA256 = "a44de9396b138c0b01ce5d908d4bb06c6cd235f52c7915d88ab673c6e05695be"
NATIVE_INPUT_SHA256 = "9e34205e675bc3226e018c49d558acd8578f4b2363e88b8a4fe6843d958f5577"

# This registry belongs to the consumer. The fixture producer must not choose
# what qualifies as an executed selection, coverage row, or native overlap.
RETAINED = {
    "v6-retained-h420-ironwood-only": (420, 0, (1488, 7576), (0, 0, 0, 1),
        "33b3f6e8ea20de9817c8eb839060be17e2a8d8bd52421e06b4db04dbe631c9ff"),
    "v6-retained-h424-dual": (424, 1, (1592, 16742), (0, 0, 2, 1),
        "2a620505b86d0f805c9a51d3688c31b0fa9b9e6d11b43d7eaf17e1996da957dc"),
    "v6-retained-h425-sapling-output": (425, 1, (1592, 3767), (0, 2, 0, 0),
        "20a2cb4e93f44288ae20867427c820854c4b0bf59aa68556dc01bd3f7b3eee3e"),
    "v6-retained-h429-sapling-spend": (429, 1, (1592, 4004), (1, 2, 0, 0),
        "1630bc2ade481891e8044bf38704d25dc9641853c10de395a131425bccc6fe12"),
}
CASE_FAMILIES = {
    "dispatch": ("dispatch-selected", "dispatch-wrong-group", "dispatch-crossed-v5-group",
                 "dispatch-v5-word-v6-group", "dispatch-unsupported-flagged", "dispatch-unflagged-raw6",
                 "dispatch-truncated-group", "dispatch-missing-group-exact"),
    "presence": ("presence-empty", "presence-orchard-only", "presence-ironwood-only", "presence-dual-components",
                 "sapling-spend-only", "sapling-output-only", "sapling-both", "present-zero-vs-absent"),
    "scalars": ("signed-int64-extrema", "reserved-flags-preserved", "orchard-bit2-preserved",
                "ironwood-cross-address", "disabled-actions-retained"),
    "pool-isolation": ("asymmetric-all-fields", "pool-equal-width-distinct"),
    "proof-length": ("proof-length-zero", "proof-length-short-long", "proof-length-canonical",
                     "proof-length-252-253", "proof-length-65535-65536"),
    "framing": ("nonzero-prefix", "trailing", "missing-ironwood-count", "extra-tail-after-ironwood-zero-count"),
    "truncation": ("truncated-common", "truncated-sapling", "truncated-sapling-output-only-tail",
                   *(f"truncated-{pool}-{field}" for pool in ("orchard", "ironwood")
                     for field in ("count", "action-body", "tail", "proof-length", "proof-payload",
                                   "action-signature", "binding-signature")),
                   *(f"truncated-sapling-{field}" for field in ("spend-effect", "tail-balance", "tail-anchor",
                     "tail-spend-proof", "tail-spend-auth-signature", "tail-output-proof",
                     "tail-binding-signature", "output-only-proof"))),
    "compactsize": ("noncanonical-ironwood-count", "noncanonical-orchard-proof-length", "huge-ironwood-count",
                    "action-count-252-253", "noncanonical-orchard-count-fe", "noncanonical-ironwood-count-ff",
                    "noncanonical-orchard-proof-length-fe", "noncanonical-ironwood-proof-length-ff"),
    "budget": ("budget-fitting", "budget-roomier", "budget-orchard-actions", "budget-ironwood-actions",
               "budget-orchard-proof", "budget-ironwood-proof"),
    "precedence": (
        *(f"precedence-{site}-{state}"
          for site in ("inputs", "outputs", "sapling-spends", "sapling-outputs", "orchard-actions",
                       "ironwood-actions", "orchard-proof", "ironwood-proof")
          for state in ("complete-fitting", "complete-over-budget", "truncated-fitting", "truncated-over-budget")
          if (site, state) != ("ironwood-actions", "truncated-over-budget")),
        "precedence-envelope-flagged-missing-group", "precedence-envelope-flagged-partial-group",
        "precedence-envelope-flagged-complete-group", "precedence-block-count-empty-transactions",
    ),
    "mixed": ("mixed-all-formats-two-v6", "mixed-repeated-identical-v6", "mixed-v5-before-v6", "mixed-v6-before-v5",
              "mixed-late-empty-v6"),
    "native-poison": ("poison-unknown-branch", "poison-money-range", "poison-high-flags",
                      "poison-wrong-proof-length", "poison-coinbase-sapling-spend"),
}
REQUIRED_CASES = {f"v6-{name}": family for family, members in CASE_FAMILIES.items() for name in members}
WRITER_CASES = {
    f"v6-writer-{edit}": family
    for family, members in (
        ("writer-valid", ("unchanged", "output-max", "orchard-balance", "ironwood-min", "ironwood-proof",
                          "sapling-absent")),
        ("writer-domain", ("output-overflow", "ironwood-underflow", "orchard-short-ciphertext",
                           "sapling-short-binding", "orchard-missing-tail", "ironwood-unexpected-tail",
                           "sapling-unexpected-anchor", "ironwood-missing-action-signature",
                           "sapling-missing-output-proof", "wrong-group")),
    )
    for edit in members
}
RETAINED_H420 = "v6-retained-h420-ironwood-only"
NATIVE_ORIGINALS = {identifier.replace("-retained-", "-native-original-"): identifier for identifier in RETAINED}
NATIVE_PREFIX = "v6-native-prefix-original-h420-with-suffix"
NATIVE_TRAILING = "v6-native-exact-trailing-original-h420"
NATIVE_REFUSALS = {f"v6-native-transform-{member}": (code, raw_refusal) for member, code, raw_refusal in (
    ("unknown-branch", "unknown-branch-id", None),
    ("v6-unsupported-branch", "v6-unsupported-branch", None),
    ("money-range", "money-range", None),
    ("orchard-high-flags", "orchard-flags", None),
    ("orchard-proof-short", "orchard-proof-length", None),
    ("field-encoding", "field-encoding", None),
    ("coinbase-sapling-spends", "coinbase-sapling-spends", None),
    ("compact-size-noncanonical", "compact-size-noncanonical", "nonCanonical"),
    ("truncated-tail", "truncated", "truncated"),
)}
POISON_CASE = "v6-mixed-all-formats-two-v6"
POISONS = ("copied-view", "coordinate-corrected-payload", "swapped-views", "missing-index", "duplicate-index",
           "whole-record-substitution")
FAMILIES = {f"v6-{family}" for family in CASE_FAMILIES} | {
    "v6-retained", "v6-native-shared-domain", "v6-native-refusals", "v6-native-source-boundary", "v6-projection",
    "v6-writer-valid", "v6-writer-domain",
    "v6-observation-poisons", "v6-mutations", "v6-mutation-overlay-imports", "v6-omission-controls",
}


def _inventory(label, expected, actual) -> None:
    seen = Counter(actual)
    wanted = set(expected)
    missing, extra = wanted - seen.keys(), seen.keys() - wanted
    duplicates = {identifier for identifier, count in seen.items() if count > 1}
    require(not (missing or extra or duplicates), f"{label} inventory differs: "
            f"missing={sorted(missing)}, duplicate={sorted(duplicates)}, unexpected={sorted(extra)}")


def input_identities(root: Path, assets: Path | None, archives: Path | None) -> list[dict]:
    del archives
    paths = [root / name for name in (
        "atlas/source/source.lock.json", "atlas/source/zcash-zips-source/zips/zip-0229.md",
        "atlas/source/zcash-zips-source/protocol/protocol.tex", "requirements/vendor-zebra.json",
        "requirements/current-contract.json", "toolchains.lock.toml", "crates/offline-native/Cargo.lock",
        "profiles/configured-regtest-nu63.json",
    )]
    if assets is not None:
        corpus = assets / "corpora/nu63"
        paths.extend(corpus / name for name in ("manifest.json", "prefix.index.jsonl"))
        paths.extend(corpus / "blocks" / f"{height:010}.raw" for height, *_ in RETAINED.values())
    return [identity(path) for path in paths]


def bind_inputs(root: Path, assets: Path | None, executables: list[Path], *, source: str) -> dict:
    return {"contract": read_contract(root / "requirements/current-contract.json")["digest"], "source": source,
            "inputs": input_identities(root, assets, None),
            "executables": [identity(path, executable=True) for path in executables]}


def require_current_bindings(binding: dict, *, contract: str, source: str) -> None:
    require(binding["contract"] == contract and binding["source"] == source, "selected contract or source closure differs")
    for key in ("inputs", "executables"):
        for file in binding[key]:
            require(identity(Path(file["path"]), executable=key == "executables") == file,
                    f"bound {key} identity changed: {file['path']}")


def _role_stamp(tag: int, index: int, wire: str) -> str:
    raw = bytes.fromhex(wire)
    checksum = tag + 17 * index + len(raw)
    for byte in raw:
        checksum = (checksum * 257 + byte) & 0xFFFF_FFFF_FFFF_FFFF
    return (checksum | (tag << 64) | (index << 72)).to_bytes(32, "little").hex()


def _expected_conversion(view: dict, index: int) -> dict:
    # Derive the final DTO independently from original field records. Its
    # Sapling fields omit physical presence; the raw view above still has it.
    for label in ("orchard", "ironwood"):
        flags = view[label]["flags"]
        if flags is not None and flags["value"] >= 8:
            return {"status": "refused", "code": f"{label}-flags"}

    def pool(component):
        if component["flags"] is None:
            return None
        flags = component["flags"]["value"]
        return {"enableSpends": bool(flags & 1), "enableOutputs": bool(flags & 2),
                "enableCrossAddress": bool(flags & 4), "valueBalance": component["valueBalance"]["value"],
                "anchor": component["anchor"]["wireHex"], "proofLength": component["proofLength"]["value"],
                "actions": [{"nullifier": row["nullifier"]["wireHex"], "cmx": row["cmx"]["wireHex"]}
                            for row in component["actions"]]}

    def canonical(component):
        return component is None or component["proofLength"] == 2720 + 2272 * len(component["actions"])

    wire = view["source"]["wireHex"]
    version = view["versionWord"]["value"]
    inputs = [{"previousHash": row["previousHash"]["wireHex"], "previousIndex": row["previousIndex"]["value"],
               "sequence": row["sequence"]["value"], "scriptSig": row["scriptSig"]["wireHex"]}
              for row in view["transparent"]["inputs"]]
    outputs = [{"value": row["value"]["value"], "scriptPubKey": row["scriptPubKey"]["wireHex"]}
               for row in view["transparent"]["outputs"]]
    sapling = view["sapling"]
    orchard, ironwood = pool(view["orchard"]), pool(view["ironwood"])
    return {"status": "ok", "rawSize": len(wire) // 2, "version": version & 0x7FFF_FFFF,
            "overwintered": bool(version & 0x8000_0000),
            **{name: view[name]["value"] for name in ("groupId", "branchId", "lockTime", "expiryHeight")},
            "transactionIdRole": _role_stamp(1, index, wire), "authorizationRole": _role_stamp(2, index, wire),
            "inputs": inputs, "outputs": outputs, "joinSplits": [],
            "saplingBalance": 0 if sapling["valueBalance"] is None else sapling["valueBalance"]["value"],
            "saplingSpends": [{"nullifier": row["nullifier"]["wireHex"],
                               "anchor": sapling["sharedAnchor"]["wireHex"]} for row in sapling["spends"]],
            "saplingCommitments": [row["cmu"]["wireHex"] for row in sapling["outputs"]],
            "orchard": orchard, "ironwood": ironwood,
            "orchardContextualFlags": orchard is None or not orchard["enableCrossAddress"],
            "orchardCanonicalProofLength": canonical(orchard), "ironwoodCanonicalProofLength": canonical(ironwood)}


def _occurrences(response: dict, mode: str):
    """Return the individual V6 views and their actual occurrence indices."""
    if response["status"] != "ok" or mode == "writer":
        return
    view = response["view"]
    if mode in ("prefix", "exact"):
        yield 0, view
        return
    for row in (view["transactions"] if mode == "block" else (view,)):
        if row["v6"] is not None:
            yield row["index"], row["v6"]


def _with_conversion(answer: dict, mode: str) -> dict:
    for index, view in _occurrences(answer, mode):
        view["recordConversion"] = _expected_conversion(view, index)
    return answer


def expected_case(request: dict) -> dict:
    return _with_conversion(v6_reference.observe(request), request["mode"])


def _pool_counts(view: dict) -> tuple[int, int, int, int]:
    return (view["sapling"]["spendCount"]["value"], view["sapling"]["outputCount"]["value"],
            view["orchard"]["actionCount"]["value"], view["ironwood"]["actionCount"]["value"])


def _original_occurrence(case: dict) -> dict:
    request = case["request"]
    identifier = case["id"]
    height, index, (start, stop), counts, block_hash = RETAINED[identifier]
    provenance = case["provenance"]
    _strict_equal([provenance["height"], provenance["transactionIndex"], provenance["transactionLocation"]],
                  [height, index, [start, stop]], f"{identifier}.original coordinates")
    require(provenance["kind"] == "immutable-nu63-original" and (request["start"], request["limit"]) == (start, stop)
            and request["mode"] == "exact", f"{identifier}: missing selected original interval")
    raw = bytes.fromhex(request["bytes"])
    require(sha256(raw).hexdigest() == provenance["blockSha256"] == block_hash
            and sha256(raw[start:stop]).hexdigest() == provenance["transactionSha256"],
            f"{identifier}: original raw binding differs")
    block_request = {"id": f"{identifier}-block", "mode": "block", "bytes": request["bytes"], "start": 0,
                     "limit": len(raw)}
    candidate = expected_case(block_request)
    require(candidate["status"] == "ok", f"{identifier}: independent original block did not frame")
    row = candidate["view"]["transactions"][index]
    require(row["classification"] == "v6" and row["index"] == index and row["location"] == [start, stop]
            and _pool_counts(row["v6"]) == counts, f"{identifier}: original occurrence or pool shape differs")
    return {"id": block_request["id"], "family": "retained", "request": block_request,
            "expected": candidate, "provenance": provenance}


def prepare_cases(synthetic: list[dict], retained: list[dict]) -> list[dict]:
    _inventory("V6 synthetic source cases", REQUIRED_CASES, (row["id"] for row in synthetic))
    _inventory("V6 immutable original cases", RETAINED, (row["id"] for row in retained))
    require(canonical_hash({row["id"]: {"family": row["family"], "request": row["request"]}
                           for row in synthetic}) == SYNTHETIC_INPUT_SHA256,
            "V6 reviewed synthetic request matrix differs")
    rows = []
    for row in (*synthetic, *retained):
        identifier, request = row["id"], row["request"]
        family = REQUIRED_CASES.get(identifier, "retained")
        require(identifier == request["id"], f"{identifier}: request not bound to its inventory member")
        _strict_equal(row["family"], family, f"{identifier}.family")
        from_bytes = v6_reference.observe(request)
        _strict_equal(row["expected"], from_bytes, f"{identifier}.independent source record")
        rows.append({**row, "expected": _with_conversion(from_bytes, request["mode"])})
    rows.extend(_original_occurrence(case) for case in retained)
    _require_distinguishing_cases({row["id"]: row for row in rows})
    return rows


def prepare_writer_cases(rows: list[dict]) -> list[dict]:
    _inventory("V6 checked writer cases", WRITER_CASES, (row["id"] for row in rows))
    require(canonical_hash({row["id"]: row for row in rows}) == WRITER_MATRIX_SHA256,
            "V6 reviewed writer inputs or independent expected bytes differ")
    for row in rows:
        _strict_equal(row["family"], WRITER_CASES[row["id"]], f"{row['id']}.family")
    return rows


def _require_distinguishing_cases(rows: dict[str, dict]) -> None:
    def view(suffix):
        return rows[f"v6-{suffix}"]["expected"]["view"]

    for name, shape in (("presence-empty", (0, 0, 0, 0)), ("presence-orchard-only", (0, 0, 1, 0)),
        ("presence-ironwood-only", (0, 0, 0, 1)), ("presence-dual-components", (0, 0, 1, 1)),
        ("sapling-spend-only", (1, 0, 0, 0)), ("sapling-output-only", (0, 1, 0, 0)),
        ("sapling-both", (1, 1, 0, 0))):
        require(tuple(int(count > 0) for count in _pool_counts(view(name))) == shape,
                f"v6-{name}: missing distinct pool presence")
    empty = view("presence-empty")
    require(empty["stop"] - empty["start"] == 26 and empty["ironwood"]["actionCount"]["wireHex"] == "00",
            "V6 minimum no longer has the mandatory Ironwood zero count")
    require(view("present-zero-vs-absent")["sapling"]["valueBalance"]["value"] == 0
            and empty["sapling"]["valueBalance"] is None, "V6 physical zero became absence")
    dual = view("presence-dual-components")
    require(dual["orchard"]["actionCount"]["value"] != dual["ironwood"]["actionCount"]["value"],
            "V6 unequal pool counts no longer distinguish the two Action sequences")
    asymmetric = view("asymmetric-all-fields")
    require(len({asymmetric[key]["value"] for key in ("branchId", "lockTime", "expiryHeight")}) == 3,
            "V6 common physical words are not distinguished")
    require(all(len(asymmetric["transparent"][item]) > 1 for item in ("inputs", "outputs"))
            and asymmetric["sapling"]["valueBalance"]["value"] < 0
            and asymmetric["orchard"]["valueBalance"]["value"] > 0
            and asymmetric["ironwood"]["valueBalance"]["value"] < 0,
            "V6 rich conversion no longer distinguishes ordered transparent data and signed balances")
    for field in ("spends", "outputs"):
        values = asymmetric["sapling"][field]
        require(len(values) >= 2 and len({row["wireHex"] for row in values}) == len(values)
                and len({row["proof"]["wireHex"] for row in values}) == len(values),
                f"V6 Sapling {field} and proofs are not independently indexed")
    pool = view("pool-equal-width-distinct")
    orchard, ironwood = pool["orchard"], pool["ironwood"]
    require(orchard["actionCount"]["value"] == ironwood["actionCount"]["value"] > 0
            and orchard["proofLength"]["value"] == ironwood["proofLength"]["value"]
            and orchard["proof"]["wireHex"] != ironwood["proof"]["wireHex"]
            and orchard["anchor"]["wireHex"] != ironwood["anchor"]["wireHex"]
            and orchard["bindingSig"]["wireHex"] != ironwood["bindingSig"]["wireHex"]
            and orchard["valueBalance"]["value"] != ironwood["valueBalance"]["value"]
            and all(orchard_action[field]["wireHex"] != ironwood_action[field]["wireHex"]
                    for orchard_action, ironwood_action in zip(orchard["actions"], ironwood["actions"], strict=True)
                    for field in ("nullifier", "cmx")),
            "V6 equal-width pools no longer distinguish represented payloads and opaque bytes")
    mixed = view("mixed-all-formats-two-v6")["transactions"]
    _strict_equal([row["classification"] for row in mixed],
                  ["v1", "effective-v2", "v3", "v4", "v5", "v6", "v6"], "V6 mixed formats")
    selected = [row for row in mixed if row["classification"] == "v6"]
    require(len(selected) >= 2 and len({row["wireHex"] for row in selected}) == len(selected),
            "V6 mixed positive has no multiple distinguishable occurrences")
    repeated = [row for row in view("mixed-repeated-identical-v6")["transactions"] if row["classification"] == "v6"]
    require(len(repeated) == 2 and repeated[0]["wireHex"] == repeated[1]["wireHex"]
            and repeated[0]["location"] != repeated[1]["location"]
            and (repeated[0]["v6"]["recordConversion"]["transactionIdRole"] !=
                 repeated[1]["v6"]["recordConversion"]["transactionIdRole"]),
            "V6 repeated bytes do not distinguish occurrence-scoped role inputs")


def native_plan(originals: list[dict], *, cases: list[dict] | None = None) -> tuple[list[dict], list[dict]]:
    _inventory("V6 native original inputs", RETAINED, (row["id"] for row in originals))
    originals_by_id = {row["id"]: row for row in originals}
    jobs = v6_cases.native_cases(originals) if cases is None else cases
    _inventory("V6 native requests", {*NATIVE_ORIGINALS, NATIVE_PREFIX, NATIVE_TRAILING, *NATIVE_REFUSALS},
               (row["id"] for row in jobs))
    require(canonical_hash({row["id"]: row["request"] for row in jobs}) == NATIVE_INPUT_SHA256,
            "V6 reviewed production-reader request matrix differs")
    by_id = {row["id"]: row for row in jobs}
    prefix = by_id[NATIVE_PREFIX]["request"]
    trailing = by_id[NATIVE_TRAILING]["request"]
    _strict_equal(trailing, {**prefix, "id": NATIVE_TRAILING, "mode": "exact"}, "V6 native wrapper interval")
    h420 = originals_by_id[RETAINED_H420]
    original_wire = h420["expected"]["serialized"]
    prefix_expectation = v6_reference.observe(prefix)
    require(prefix["mode"] == "prefix" and prefix["start"] > 0 and prefix_expectation["status"] == "ok"
            and prefix_expectation["serialized"] == original_wire and prefix_expectation["stop"] < prefix["limit"],
            "V6 native wrapper is not a successful original prefix with selected trailing bytes")
    expected, requests = [], []
    for row in jobs:
        identifier, request = row["id"], row["request"]
        require(identifier == request["id"], f"{identifier}: native request ID is not bound")
        require(set(request) == {"id", "mode", "bytes", "start", "limit"}, f"{identifier}: native request fields differ")
        if identifier in NATIVE_ORIGINALS:
            original = originals_by_id[NATIVE_ORIGINALS[identifier]]
            _strict_equal(request, {**original["request"], "id": identifier}, f"{identifier}.original request")
            source = original["expected"]
        elif identifier == NATIVE_PREFIX:
            source = prefix_expectation
        elif identifier == NATIVE_TRAILING:
            source = {"status": "refused", "kind": "trailing", "code": "bytes-remaining",
                      "stop": prefix_expectation["stop"]}
        else:
            code, raw_refusal = NATIVE_REFUSALS[identifier]
            raw = v6_reference.observe(request)
            _strict_equal(row["rawExpectation"], raw, f"{identifier}.original edit")
            require((raw["status"] == "ok" if raw_refusal is None else raw.get("code") == raw_refusal),
                    f"{identifier}: wrong result at the distinct raw codec boundary")
            source = {"status": "refused", "kind": "native", "code": code}
        if source["status"] == "ok":
            source = {"status": "ok", "stop": source["stop"], "serialized": source["serialized"],
                      "fields": source["view"]["nativeProjection"]}
        _strict_equal(row["expectation"], source, f"{identifier}.typed disposition")
        requests.append(request)
        expected.append({"id": identifier, "start": request["start"], "limit": request["limit"], **source})
    return requests, expected


def reconcile(expected: list[dict], observed: list[dict], label: str) -> None:
    require(type(observed) is list and all(type(row) is dict and type(row.get("id")) is str for row in observed),
            f"{label}: malformed response IDs")
    ids = [row["id"] for row in expected]
    actual = [row["id"] for row in observed]
    _inventory(f"{label} observations", ids, actual)
    _strict_equal(actual, ids, f"{label}.response order")
    for want, got in zip(expected, observed, strict=True):
        _strict_equal(got, want, want["id"])


def invoke(root: Path, output: Path, label: str, executable: dict, requests: list[dict],
           launches: list[dict], artifacts: list[dict]) -> list[dict]:
    _inventory(label, (row["id"] for row in requests), (row["id"] for row in requests))
    require(bool(requests), f"{label}: no requests selected")
    stdin = output / f"{label}.stdin.json"
    _dump(stdin, requests)
    argv = [executable["path"]]
    number = len(launches)
    run_process(root, output, label, argv, launches, timeout=120, stdin=stdin)
    require(len(launches) == number + 1, f"{label}: missing or duplicate invocation")
    row = launches[-1]
    _strict_equal({key: row.get(key) for key in ("label", "command", "exitCode", "timedOut")},
                  {"label": label, "command": argv, "exitCode": 0, "timedOut": False}, f"{label}.launch")
    require(identity(Path(argv[0]), executable=True) == executable, f"{label}: executable changed during execution")
    for name, path in (("stdin", stdin), ("stdout", output / f"{label}.stdout.log"),
                       ("stderr", output / f"{label}.stderr.log")):
        require(not path.is_symlink() and row.get(name) == identity(path), f"{label}: unbound {name} artifact")
        artifacts.append(row[name])
    _strict_equal(_load_json(stdin, label), requests, f"{label}.request bytes")
    result = _load_json(Path(row["stdout"]["path"]), label)
    require(type(result) is list, f"{label}: response is not a JSON array")
    return result


def _poison_view(target: dict, donor: dict) -> dict:
    """Insert a donor payload, retaining the target's extents and indices."""
    target = deepcopy(target)
    own = target["source"]["wireHex"]
    other = donor["source"]["wireHex"]
    require(own != other, "V6 substituted payload is not distinguishable")
    # Even unequal-width donors can replace all corresponding bytes while keeping
    # the target size. Do not repair byte fields from the candidate's writer.
    wire = (other + own[len(other):])[:len(own)]
    require(wire != own, "V6 donor prefix does not distinguish the original payload")
    target["source"]["wireHex"] = wire
    return target


def challenge_observations(observed: list[dict]):
    index, = [i for i, row in enumerate(observed) if row["id"] == POISON_CASE]
    base = observed[index]
    transactions = base["view"]["transactions"]
    first, second = [j for j, row in enumerate(transactions) if row["v6"] is not None][:2]
    for fault in POISONS:
        changed = deepcopy(base)
        left, right = (changed["view"]["transactions"][i] for i in (first, second))
        match fault:
            case "copied-view":
                left["v6"] = deepcopy(right["v6"])
            case "coordinate-corrected-payload":
                left["v6"] = _poison_view(left["v6"], right["v6"])
            case "swapped-views":
                left["v6"], right["v6"] = right["v6"], left["v6"]
            case "missing-index":
                del left["index"]
            case "duplicate-index":
                right["index"] = left["index"]
            case "whole-record-substitution":
                changed["view"]["transactions"][first] = deepcopy(right)
        yield fault, [*observed[:index], changed, *observed[index + 1:]]


def _consume_poisons(expected: list[dict], observed: list[dict]) -> list[dict]:
    reconcile(expected, observed, LEAN_RUN)
    poisoned = list(challenge_observations(observed))
    _inventory("V6 live observation poisons", POISONS, (name for name, _ in poisoned))
    offset, = [i for i, row in enumerate(observed) if row["id"] == POISON_CASE]
    transactions = observed[offset]["view"]["transactions"]
    first, second = [i for i, row in enumerate(transactions) if row["v6"] is not None][:2]
    targets = {"copied-view": (first, ".v6."), "coordinate-corrected-payload": (first, ".v6.source.wireHex"),
               "swapped-views": (first, ".v6."), "missing-index": (first, ":"),
               "duplicate-index": (second, ".index"), "whole-record-substitution": (first, ".index")}
    results = []
    for name, changed in poisoned:
        _strict_equal(changed[:offset] + changed[offset+1:], observed[:offset] + observed[offset+1:], f"{name}.scope")
        try:
            reconcile(expected, changed, LEAN_RUN)
        except QualificationError as error:
            ordinal, field = targets[name]
            diagnostic = str(error)
            require(diagnostic.startswith(f"{POISON_CASE}.view.transactions[{ordinal}]{field}"),
                    f"{name}: comparator rejected at wrong target: {diagnostic}")
        else:
            raise QualificationError(f"{name}: changed observation accepted")
        results.append({"id": f"v6-{name}", "case": POISON_CASE, "ordinal": ordinal, "diagnostic": diagnostic,
                        "originalSha256": canonical_hash(observed[offset]), "replacement": changed[offset], "executions": 1})
    return results


def run(root: Path, output: Path, arguments) -> tuple[dict, list[dict], list[dict]]:
    from v6_wire_mutations import run as mutate

    partial = arguments.partial_qualification
    completed, artifacts, launches = partial.cases, partial.artifacts, []
    partial.report = lambda: {"completed": [row["id"] for row in completed], "launched": launches}
    binding = bind_inputs(root, arguments.inputs, [arguments.v6_probe, arguments.v6_native], source=source_closure(root))
    bindings_path = output / "bindings.json"
    _dump(bindings_path, binding)
    artifacts.append(identity(bindings_path))
    originals = v6_reference.retained_cases(arguments.inputs / "corpora/nu63")
    synthetic = v6_cases.cases()
    cases = prepare_cases(synthetic, originals)
    audit = v6_cases.request_audit(synthetic)
    normalized = v6_cases.normalized_request_matrix_sha256(synthetic)
    require(audit["boundaryWitnesses"] == audit["distinctBoundaryRequests"]
            and normalized == NORMALIZED_INPUT_SHA256, "V6 normalized boundary inventory differs")
    audit_path = output / "synthetic-request-audit.json"
    _dump(audit_path, {**audit, "normalizedRequestMatrixSha256": normalized})
    artifacts.append(identity(audit_path))
    cases.extend(prepare_writer_cases(v6_writer_cases.cases()))
    native_requests, native_expected = native_plan(originals)
    cases.extend({"id": req["id"], "family": "native-source-boundary", "request": req, "expected": expected_case(req)}
                 for req in native_requests if req["id"] not in NATIVE_ORIGINALS)
    expected = [case["expected"] for case in cases]
    requests = [case["request"] for case in cases]
    expectation_path = output / "original-byte-expectations.json"
    _dump(expectation_path, cases)
    artifacts.append(identity(expectation_path))
    observed = invoke(root, output, LEAN_RUN, binding["executables"][0], requests, launches, artifacts)
    reconcile(expected, observed, LEAN_RUN)
    counts = Counter(f"v6-{row['family']}" for row in cases)
    counts["v6-projection"] = sum(sum(1 for _ in _occurrences(row, req["mode"]))
                                  for req, row in zip(requests, observed, strict=True))
    completed.extend({"id": req["id"], "inputSha256": canonical_hash(req), "expectedSha256": canonical_hash(want),
                      "observedSha256": canonical_hash(got), "executions": 1}
                     for req, want, got in zip(requests, expected, observed, strict=True))
    native_plan_path = output / "production-reader-expectations.json"
    _dump(native_plan_path, [{"request": req, "expected": want}
                            for req, want in zip(native_requests, native_expected, strict=True)])
    artifacts.append(identity(native_plan_path))
    native = invoke(root, output, NATIVE_RUN, binding["executables"][1], native_requests, launches, artifacts)
    reconcile(native_expected, native, NATIVE_RUN)
    for req, want, got in zip(native_requests, native_expected, native, strict=True):
        family = "v6-native-shared-domain" if want["status"] == "ok" else "v6-native-refusals"
        counts[family] += 1
        completed.append({"id": f"zebra-{req['id']}", "inputSha256": canonical_hash(req), "scope": family,
                          "expectedSha256": canonical_hash(want), "observedSha256": canonical_hash(got), "executions": 1})
    poisons = _consume_poisons(expected, observed)
    counts["v6-observation-poisons"] = len(poisons)
    poison_path = output / "observation-poisons.json"
    _dump(poison_path, {"stdout": launches[0]["stdout"], "witnesses": poisons})
    artifacts.append(identity(poison_path))
    completed.extend({**{key: value for key, value in row.items() if key != "replacement"},
                      "replacementSha256": canonical_hash(row["replacement"])} for row in poisons)
    lake, compiler = select_tools(root / "lean")
    mutation_rows, mutation_artifacts = mutate(root, output / "mutations", lake=lake, compiler=compiler)
    overlay_imports = consume_mutations(root, output / "mutations", mutation_rows, mutation_artifacts,
                                        lake=lake, compiler=compiler)
    _strict_equal([row["mutation"] for row in overlay_imports], [row["id"] for row in mutation_rows[1:]],
                  "V6 compiled overlay import inventory")
    artifacts.extend(mutation_artifacts)
    counts["v6-mutations"] = len(mutation_rows)
    counts["v6-mutation-overlay-imports"] = len(overlay_imports)
    completed.extend(mutation_rows)
    completed.extend(overlay_imports)
    unittest_counts, unittest_rows, unittest_artifacts = run_unittest_controls(root, output, gate=GATE,
        script_args={"v6_original_reference_controls.py": ("--originals", str(arguments.inputs / "corpora/nu63"))},
        tests=("v6_original_reference_controls.py", "v6_original_runner_controls.py"), family="v6-omission-controls")
    counts.update(unittest_counts)
    completed.extend({"id": row["label"], **row} for row in unittest_rows)
    artifacts.extend(unittest_artifacts)
    require_current_bindings(binding, contract=read_contract(root / "requirements/current-contract.json")["digest"],
                             source=source_closure(root))
    require(set(counts) == FAMILIES and all(value > 0 for value in counts.values()), "mandatory V6 families missing")
    execution_log = output / "launches.json"
    _dump(execution_log, launches)
    artifacts.append(identity(execution_log))
    return dict(counts), completed, artifacts
