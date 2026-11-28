"""Compare independent compiled historical policies without claiming public ancestry."""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import subprocess

from historical_nu5_evidence import require
from observations import identity

CONFIGURED_HEIGHTS = tuple(range(278, 298))
NU61_CONFIGURED_HEIGHTS = tuple(range(278, 412))
NU62_CONFIGURED_HEIGHTS = tuple(range(407, 421))
NU63_CONFIGURED_HEIGHTS = (407, 408, 409, 411, 412, 413, 419, 420, 421, 450, 479, 480, 481)
CAPABILITY_FIELDS = ("height", "era", "branchId", "exactCoinbase", "eraSelection", "adapterCapability",
                     "orchardRestricted", "orchardEnabled", "ironwoodEnabled", "orchardCircuit",
                     "ironwoodCircuit", "orchardCanonicalProofs", "historyReset")
MODEL_ORIGIN = "Zcash.Validation.Historical.coinbaseOutputValue -> checkedCoinbaseClaim"
REFERENCE_ORIGIN = "zebra_chain::parameters::subsidy::miner_fees_are_valid"
MAX_MONEY = 21_000_000 * 100_000_000  # protocol zatoshi limit for these deployments
REVISION2_STREAM_END = {"mainnet": 4_406_400, "testnet": 4_476_000}
# The pinned oracle extends Revision 2 beyond this package's execution cutoff.
PINNED_REFERENCE_STREAM_END = {"mainnet": 6_132_390, "testnet": 4_497_948}
PUBLIC_LOCKBOX = {
    "mainnet": {
        "address": "t3ev37Q2uL1sfTsiJQJiWJoFzQpDhmnUwYo",
        "scriptPubKey": "a914df3f053f9c73f96eb8502563f0566817e5c0b68087",
    },
    "testnet": {
        "address": "t2RnBRiqrN1nW4ecZs1Fj3WWjNdnSs4kiX8",
        "scriptPubKey": "a914d2f1b436490d63fc078d8aed2d966bd3e40d79f087",
    },
}
PUBLIC_NU61_DIRECT = {
    "mainnet": {
        "encoded": "t3cFfPt1Bcvgez9ZbMBFWeZsskxTkPzGCow",
        "scriptPubKey": "a914c20cd5bdf7964ca61764db66bc2531b1792a084d87",
    },
    "testnet": {
        "encoded": "t2HifwjUj9uyxr9bknR8LFuQbc98c3vkXtu",
        "scriptPubKey": "a9147a86d6c7eb12ce0aa309d7391a6f338eba3c242b87",
    },
}

PUBLIC_NU62 = {
    "mainnet": {"restriction": 3_363_426, "nu6_2": 3_364_600, "nu6_3": 3_428_143},
    "testnet": {"restriction": 4_048_500, "nu6_2": 4_052_000, "nu6_3": 4_134_000},
}
PUBLIC_NU63 = {
    "mainnet": {**PUBLIC_NU62["mainnet"], "nu7": 3_543_405},
    "testnet": {**PUBLIC_NU62["testnet"], "nu7": 4_465_026},
}
MAINNET_NU63_INTERIOR = 3_461_400
MAINNET_PROFILE = "profiles/zcash-historical-mainnet-v2.json"
MAINNET_FUNDING_INITIALIZATIONS = {
    "selected-mainnet": None,
    "shorten-at-nu62": "profile funding group has the wrong receiver multiplicity",
    "shorten-at-nu63": "profile funding group has the wrong receiver multiplicity",
    "shorten-interior-nu63": "profile funding group has the wrong receiver multiplicity",
    "substitute-recipient-7": "profile funding address differs from Zebra's selected recipient",
    "substitute-recipient-8": "profile funding address differs from Zebra's selected recipient",
    "substitute-recipient-9": "profile funding address differs from Zebra's selected recipient",
    "substitute-recipient-10": "profile funding address differs from Zebra's selected recipient",
    "substitute-recipient-11": "profile funding address differs from Zebra's selected recipient",
    "future-recipient-12": None,
    "future-end-at-nu7": None,
}
MAINNET_FUNDING_REQUESTS = (
    {"schemaVersion": 2, "command": "hello"},
    {"schemaVersion": 2, "command": "execute", "jobs": []},
    {"schemaVersion": 2, "command": "close"},
)


def check_mainnet_funding_initialization(stdout: Path, profile: dict, reason: str | None) -> list[dict]:
    hello, execute, close = rows = list(map(json.loads, stdout.read_bytes().splitlines()))
    require(close == {"schemaVersion": 2, "outcome": "closed"}, "primitive provider did not close the profile test")
    if reason is not None:
        failure = {"schemaVersion": 2, "outcome": "operational", "stage": "initialize", "code": reason}
        require(hello == execute == failure,
                f"malformed Mainnet profile did not fail before capabilities and jobs: {hello}, {execute}")
    else:
        capabilities = hello.get("capabilities", {})
        require(hello.get("schemaVersion") == 2 and hello.get("outcome") == "ok"
                and hello.get("profileSha256") == profile["sha256"]
                and hello.get("profileId") == "zcash-historical-mainnet-v2"
                and capabilities.get("granularPrimitives") is True
                and all(capabilities.get(capability) is True for capability in ("nu6_2", "nu6_3", "v6"))
                and capabilities.get("orchardCircuits") == [
                    "InsecurePreNu6_2", "FixedPostNu6_2", "PostNu6_3",
                ],
                "expected successful Mainnet profile admission and NU6.3 capability")
        require(execute == {"schemaVersion": 2, "outcome": "operational", "stage": "execute",
                            "code": "execute requires immediately preceding project"},
                "profile initialization test dispatched a job or reached an unrelated failure")
    return rows


def qualify_mainnet_funding_profiles(work: Path, zebra: Path, mainnet: Path) -> tuple[int, list[dict]]:
    """Call the production primitive initializer: profiles only, no raw block or job."""
    work.mkdir()
    document = json.loads(mainnet.read_bytes())
    streams = document["consensus"]["subsidy"]["fundingStreams"]
    final = [stream for stream in streams if stream["startHeight"] == 3_146_400]
    require({(stream["id"], stream["endHeight"]) for stream in final} == {(2, 4_406_400), (3, 4_406_400)}
            and len(final) == 2, "selected Mainnet profile does not have the expected final funding epoch")
    replacement = next(stream for stream in streams if stream["id"] == 0)["recipients"][0]
    receiver = next(stream for stream in final if stream["id"] == 2)
    receiver_index = streams.index(receiver)

    def shortened(end: int) -> dict:
        candidate = deepcopy(document)
        for stream in candidate["consensus"]["subsidy"]["fundingStreams"]:
            if stream["startHeight"] == 3_146_400:
                stream["endHeight"] = end
        return candidate

    generated = {
        "shorten-at-nu62": shortened(PUBLIC_NU62["mainnet"]["nu6_2"]),
        "shorten-at-nu63": shortened(PUBLIC_NU63["mainnet"]["nu6_3"]),
        "shorten-interior-nu63": shortened(MAINNET_NU63_INTERIOR),
        "future-end-at-nu7": shortened(PUBLIC_NU63["mainnet"]["nu7"]),
    }
    for index in range(7, 12):
        candidate = deepcopy(document)
        require(receiver["recipients"][index] != replacement,
                f"selected Mainnet recipient {index} substitution is not a change")
        candidate["consensus"]["subsidy"]["fundingStreams"][receiver_index]["recipients"][index] = replacement
        generated[f"substitute-recipient-{index}"] = candidate
    future_recipient = deepcopy(document)
    require(receiver["recipients"][12] != replacement,
            "future Mainnet recipient 12 substitution is not a change")
    future_recipient["consensus"]["subsidy"]["fundingStreams"][receiver_index]["recipients"][12] = replacement
    generated["future-recipient-12"] = future_recipient

    paths = {"selected-mainnet": mainnet}
    for case, data in generated.items():
        path = work / (case + ".json")
        path.write_text(json.dumps(data) + "\n")
        paths[case] = path
    require(set(paths) == set(MAINNET_FUNDING_INITIALIZATIONS),
            "missing required Mainnet profile initialization case")
    wire = work / "requests.jsonl"
    wire.write_text("".join(json.dumps(row) + "\n" for row in MAINNET_FUNDING_REQUESTS))
    provider = identity(zebra, executable=True)
    files, results = [identity(wire)], {}
    for case, expected in MAINNET_FUNDING_INITIALIZATIONS.items():
        profile = identity(paths[case])
        argv = [str(zebra), "--primitives", "--profile", profile["path"]]
        require(argv == [str(zebra), "--primitives", "--profile", profile["path"]],
                f"{case}: generated primitive initializer options differ")
        stdout, stderr = work / (case + ".stdout.jsonl"), work / (case + ".stderr")
        with wire.open("rb") as stdin, stdout.open("xb") as out, stderr.open("xb") as err:
            status = subprocess.run(argv, stdin=stdin, stdout=out, stderr=err, timeout=30)
        require(status.returncode == 0, f"{case}: primitive initializer exited {status.returncode}")
        responses = check_mainnet_funding_initialization(stdout, profile, expected)
        response = identity(stdout)
        require(identity(paths[case]) == profile, f"{case}: profile changed during initialization")
        results[case] = {"input": profile, "argv": argv, "exitCode": status.returncode,
                         "stdout": response, "responses": responses}
        files.extend((profile, response, identity(stderr)))
    require(identity(zebra, executable=True) == provider and identity(wire) == files[0],
            "Mainnet primitive initialization input changed")
    receipt = work / "mainnet-funding-initialization.json"
    receipt.write_text(json.dumps({"scope": "production primitive initialization; no block or job",
                                   "executable": provider, "wire": files[0], "cases": results}, indent=2) + "\n")
    return len(results), [*files, identity(receipt)]


def public_heights(boundaries: tuple[int, ...], first_halving: int, end: int) -> list[int]:
    # Sample both sides of every recipient change, including signed pre-halving periods.
    start = boundaries[0]
    periods = range(first_halving - ((first_halving - start) // 35_000) * 35_000, end, 35_000)
    return sorted({h + delta for h in {*boundaries, *periods} for delta in (-1, 0, 1)})


def funding_period_boundary(consensus: dict, after: int) -> int:
    """Independently calculate the first ZIP-207 period boundary after a height."""
    subsidy, activations = consensus["subsidy"], consensus["activations"]
    period = subsidy["fundingPeriodLength"]
    blossom, shift = activations["blossom"], subsidy["slowStartInterval"] // 2
    first_halving = subsidy["postBlossomHalvingInterval"] - 2 * (blossom - shift) + blossom
    offset = (after + subsidy["postBlossomHalvingInterval"] - first_halving) % period
    return after if offset == 0 else after + period - offset

def funding_rotation_boundaries(consensus: dict, start: int, end: int) -> tuple[int, ...]:
    """List each pre-NU7 funding-recipient rotation in a supported interval."""
    period = consensus["subsidy"]["fundingPeriodLength"]
    rotation = funding_period_boundary(consensus, start + 1)
    boundaries = []
    while rotation < end:
        boundaries.append(rotation)
        rotation += period
    return tuple(boundaries)



def public_testnet_parameters(mainnet: dict, testnet_addresses: dict) -> dict:
    """Construct Revision 2 Testnet parameters; this is not a replay profile."""
    consensus = mainnet["consensus"].copy()
    consensus["activations"] = dict(overwinter=207500, sapling=280000, blossom=584000, heartwood=903800,
                                    canopy=1028500, nu5=1842420, nu6=2976000, nu6_1=3536500,
                                    nu6_2=4052000, nu6_3=4134000, nu7=4465026)
    consensus["orchardRestrictionStart"] = 4048500
    prior = testnet_addresses["consensus"]["subsidy"]["fundingStreams"]
    streams = [{**row, "startHeight": 1028500, "endHeight": 2796000} for row in prior]
    direct = dict(kind="transparent", **PUBLIC_NU61_DIRECT["testnet"])
    streams += [
        dict(id=2, startHeight=2976000, endHeight=3396000, numerator=8, denominator=100,
             recipients=[direct] * 13),
        dict(id=3, startHeight=2976000, endHeight=3396000, numerator=12, denominator=100,
             recipients=[dict(kind="deferred")]),
        dict(id=2, startHeight=3536500, endHeight=REVISION2_STREAM_END["testnet"], numerator=8, denominator=100,
             recipients=[direct] * 27),
        dict(id=3, startHeight=3536500, endHeight=REVISION2_STREAM_END["testnet"], numerator=12, denominator=100,
             recipients=[dict(kind="deferred")]),
    ]
    lockbox = {**PUBLIC_LOCKBOX["testnet"], "value": 787_500_000_000}
    consensus["subsidy"] = {**consensus["subsidy"], "fundingStreams": streams,
                            "lockboxDisbursements": [lockbox] * 10}
    return {"scope": "testnet-revision2-activation-and-monetary-parameters", "consensus": consensus}


def observe(program: Path, args: list[str], work: Path, name: str, *, schema: int) -> tuple[dict, list[dict]]:
    out, err = (work / f"{name}.json", work / f"{name}.stderr")
    argv = [str(program), *args]
    invocation = work / f"{name}.argv.json"
    invocation.write_text(json.dumps(argv) + "\n")
    with out.open("xb") as stdout, err.open("xb") as stderr:
        status = subprocess.run(argv, stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr, timeout=120)
    require(status.returncode == 0, f"{name} policy observer failed; see {err}")
    report = json.loads(out.read_bytes())
    require(report.get("schemaVersion") == schema and report.get("outcome") == "ok", f"{name}: invalid policy response")
    return report, [identity(path) for path in (invocation, out, err)]


def compare_claim_projection(candidate: dict, row: dict, name: str, case: str) -> None:
    """Independently check the projected input, intermediate value and first stage."""
    where = f"{name} policy at {row['height']}/{case}"
    components = candidate["input"]
    t, s, o, d = (components[key] for key in ("transparentValue", "saplingValueBalance",
                                                "orchardValueBalance", "deferredBalanceChange"))
    fees, subsidy = candidate["fees"], row["subsidy"]
    require(all(type(x) is int for x in (t, s, o, d, fees, subsidy)) and d == row["deferredNetChange"],
            f"{where}: invalid projected coinbase inputs")
    require(components["kind"] == ("signed_shielded_components" if s or o else "transparent_only"),
            f"{where}: wrong projected coinbase input type")
    fee_ok = 0 <= fees <= MAX_MONEY
    input_ok = fee_ok and 0 <= t <= MAX_MONEY and abs(s) <= MAX_MONEY and abs(o) <= MAX_MONEY
    stages = (t - s, t - s - o)
    value = stages[-1] if input_ok and max(map(abs, stages)) <= MAX_MONEY else None
    paid_in = subsidy + fees
    paid_out = value + d if value is not None else None
    available = fee_ok and 0 <= subsidy <= MAX_MONEY and 0 <= paid_in <= MAX_MONEY
    claimed = paid_out is not None and abs(d) <= MAX_MONEY and abs(paid_out) <= MAX_MONEY
    if not input_ok:
        stage, kind = "input_construction", "amount_domain"
    elif value is None:
        stage, kind = "derived_value", "rejected"
    elif not (claimed and available):
        stage, kind = "claim_amount", "rejected"
    else:
        accepted = paid_out == paid_in if row["exactCoinbase"] else paid_out <= paid_in
        stage, kind = "claim", "accepted" if accepted else "rejected"
    require(candidate["coinbaseValue"] == value, f"{where}: production coinbase derivation differs")
    require(candidate["modelVerdict"] == {"origin": MODEL_ORIGIN, "stage": stage, "kind": kind},
            f"{where}: claim stage or verdict differs")
    require(candidate["feeInRange"] is fee_ok and candidate["availableInRange"] is available
            and candidate["claimedInRange"] is claimed and candidate["accepted"] is (kind == "accepted"),
            f"{where}: inconsistent observed claim diagnostics")


def compare_claim_case(candidate: dict, reference: dict, name: str, height: int, case: str) -> None:
    model = candidate.get("modelVerdict")
    source = reference.get("referenceVerdict")
    require(isinstance(model, dict) and isinstance(source, dict),
            f"{name} policy claim lacks model/reference origins at {height}/{case}")
    shared_fields = ("fees", "input", "feeInRange", "availableInRange")
    require(all(candidate[key] == reference[key] for key in shared_fields),
            f"{name} policy claim inputs differ at {height}/{case}")
    if model.get("stage") != "input_construction":
        require(candidate["claimedInRange"] == reference["claimedInRange"],
                f"{name} policy checked claim amount differs at {height}/{case}")
    source_kind = source.get("kind")
    require(source_kind != "operational",
            f"{name} policy reference had an operational/construction failure at {height}/{case}: {source.get('detail')}")
    require(source_kind in {"accepted", "consensus_rejected", "amount_domain"},
            f"{name} policy reference has an unknown result at {height}/{case}")
    require(source.get("executed") is (source_kind != "amount_domain"),
            f"{name} policy reference invocation classification differs at {height}/{case}")
    if source_kind == "amount_domain":
        require(isinstance(source.get("origin"), str) and source["origin"].startswith("zebra_chain::amount::")
                and source.get("sourceErrorVariant") is None,
                f"{name} policy amount-domain case lacks its constructor origin at {height}/{case}")
    else:
        require(source.get("origin") == REFERENCE_ORIGIN,
                f"{name} policy reference did not call miner_fees_are_valid at {height}/{case}")
        require((source_kind == "consensus_rejected") is isinstance(source.get("sourceErrorVariant"), str),
                f"{name} policy source error variant classification differs at {height}/{case}")
    expected_model = {"accepted": "accepted", "consensus_rejected": "rejected",
                      "amount_domain": "amount_domain"}[source_kind]
    require(model.get("kind") == expected_model,
            f"{name} policy verdict differs at {height}/{case}")
    require(candidate.get("accepted") is (model["kind"] == "accepted")
            and reference.get("accepted") is (source_kind == "accepted"),
            f"{name} policy accepted field disagrees with its named verdict at {height}/{case}")


def comparable_fields(row: dict, funding_overlap_end: int | None) -> dict:
    fields = {key: value for key, value in row.items()
              if key not in {"claimCases", "claimProjectionCases", "nsmAccounting"}}
    if funding_overlap_end is not None and "funding" in fields:
        fields["funding"] = [{**stream, "endHeight": min(stream["endHeight"], funding_overlap_end)}
                             for stream in fields["funding"]]
    return fields


def compare_policy_row(candidate: dict, reference: dict, name: str, *,
                       funding_overlap_end: int | None = None) -> None:
    height = candidate.get("height")
    require(height == reference.get("height") and isinstance(height, int),
            f"{name} policy observers disagree on row height")
    require(comparable_fields(candidate, funding_overlap_end) == comparable_fields(reference, funding_overlap_end),
            f"{name} policy differs at {height}: non-claim observation")
    candidate_cases, reference_cases = candidate.get("claimCases"), reference.get("claimCases")
    if candidate_cases is None or reference_cases is None:
        require(candidate_cases is reference_cases is None, f"{name} policy differs at {height}: claim cases")
        return
    require(isinstance(candidate_cases, dict) and isinstance(reference_cases, dict)
            and candidate_cases.keys() == reference_cases.keys(),
            f"{name} policy differs at {height}: claim case set")
    for case in candidate_cases:
        compare_claim_projection(candidate_cases[case], candidate, name, case)
        compare_claim_case(candidate_cases[case], reference_cases[case], name, height, case)
    projections = candidate["claimProjectionCases"]
    claimable = candidate["subsidy"] - candidate["deferredNetChange"]
    expected_projections = {
        "saplingOnly": (claimable - 17, -17, 0),
        "orchardOnly": (claimable - 19, 0, -19),
        "signedNegative": (0, 3, 2),
        "derivedOverflowThenCancel": (MAX_MONEY, -1, 1),
    } if candidate["era"] in {"nu5", "nu6", "nu6_1", "nu6_2", "nu6_3"} else {}
    require(projections.keys() == expected_projections.keys(), f"{name} policy missing projected-claim cases at {height}")
    for case, (t, s, o) in expected_projections.items():
        projected = projections[case]
        components = projected["input"]
        require((components["transparentValue"], components["saplingValueBalance"], components["orchardValueBalance"],
                 projected["fees"]) == (t, s, o, 0), f"{name} policy changed projected witness inputs at {height}/{case}")
        compare_claim_projection(projected, candidate, name, case)


def check_deferred_observation(row: dict, name: str) -> None:
    where = f"{name} policy at {row['height']}"
    disbursements = row.get("lockboxDisbursements")
    require(isinstance(disbursements, list)
            and all(isinstance(item, dict) and set(item) == {"address", "scriptPubKey", "value"}
                    and isinstance(item["address"], str) and isinstance(item["scriptPubKey"], str)
                    and type(item["value"]) is int for item in disbursements),
            f"{where}: malformed selected lockbox disbursements")
    require(type(row.get("deferred")) is int and type(row.get("deferredNetChange")) is int
            and row["deferredNetChange"] == row["deferred"] - sum(item["value"] for item in disbursements),
            f"{where}: deferred contribution and signed net change disagree")


def funding_by_id(row: dict, name: str) -> dict[int, dict]:
    funding = row.get("funding")
    require(isinstance(funding, list) and all(type(item.get("id")) is int for item in funding),
            f"{name}: malformed funding observation at {row['height']}")
    selected = {item["id"]: item for item in funding}
    require(len(selected) == len(funding), f"{name}: duplicate funding stream id at {row['height']}")
    return selected


def verify_public_revision2_witness(rows: dict[int, dict], reference_rows: list[dict], name: str, *,
                                    nu61: int, cutoff: int, period_boundary: int) -> None:
    reference = {row["height"]: row for row in reference_rows}
    model, observed = rows[nu61], reference[nu61]
    expected_lockbox = [{**PUBLIC_LOCKBOX[name], "value": 787_500_000_000}] * 10
    for row, source in ((model, "Revision 2 model"), (observed, "pinned reference")):
        funding = funding_by_id(row, f"{name} {source}")
        require(set(funding) == {2, 3}, f"{name} {source} has the wrong NU6.1 funding streams")
        direct, deferred = funding[2], funding[3]
        require((direct["startHeight"], deferred["startHeight"]) == (nu61, nu61)
                and (direct["numerator"], direct["denominator"], deferred["numerator"], deferred["denominator"]) ==
                    (8, 100, 12, 100)
                and direct["index"] == 0 and deferred["index"] is None
                and direct["encoded"] == PUBLIC_NU61_DIRECT[name]["encoded"]
                and direct["scriptPubKey"] == PUBLIC_NU61_DIRECT[name]["scriptPubKey"],
                f"{name} {source} has the wrong NU6.1 rate or selected recipient")
        require(row["lockboxDisbursements"] == expected_lockbox
                and row["deferredNetChange"] == row["deferred"] - 7_875_000_000_000,
                f"{name} {source} has the wrong NU6.1 payout or signed deferred delta")
    model_ends = {item["endHeight"] for item in funding_by_id(model, f"{name} Revision 2 model").values()}
    reference_ends = {item["endHeight"] for item in funding_by_id(observed, f"{name} pinned reference").values()}
    require(model_ends == {REVISION2_STREAM_END[name]},
            f"{name} Revision 2 model has the wrong independent funding end")
    require(reference_ends == {PINNED_REFERENCE_STREAM_END[name]},
            f"{name} pinned reference has an unexpected future funding end")
    for stream_id in (2, 3):
        model_stream = funding_by_id(model, f"{name} Revision 2 model")[stream_id]
        reference_stream = funding_by_id(observed, f"{name} pinned reference")[stream_id]
        require(model_stream["startHeight"] == reference_stream["startHeight"] == nu61
                and nu61 < cutoff <= min(model_stream["endHeight"], reference_stream["endHeight"]),
                f"{name} funding schedules do not overlap throughout the supported interval")
    before, boundary, after = (funding_by_id(rows[height], name)[2]["index"]
                               for height in (period_boundary - 1, period_boundary, period_boundary + 1))
    require(before + 1 == boundary == after,
            f"{name} independently selected funding-period boundary was not observed")


def compare_policy(lean: Path, zebra: Path, work: Path, name: str, document: Path, target: str,
                   heights, cutoff: int | None, prefix: Path | None = None, *,
                   funding_overlap_end: int | None = None, public_revision: dict | None = None,
                   control_era: str = "nu6", control_receipt: str = "configured-claim-verdict-mutation.json",
                   supported_era: str = "nu6_1", unsupported_era: str = "nu6_2",
                   capability_boundary: str = "nu6_2") -> tuple[dict, list[dict]]:
    heights_arg = ["--heights", ",".join(map(str, heights))]
    candidate, files = observe(lean, [str(document), *heights_arg], work, f"{name}-lean", schema=4)
    reference, native_files = observe(zebra, ["--observe-policy", target,
                                            *(["--scope", "through-nu6.3"] if cutoff is not None
                                              and target in ("mainnet", "testnet") else []),
                                            *(["--prefix-index", str(prefix)] if prefix is not None else []), *heights_arg],
                                     work, f"{name}-zebra", schema=3)
    files.extend(native_files)
    if prefix is not None:
        require(reference.get("profileId") == json.loads(document.read_bytes())["profileId"], "wrong observed configured profile")
    for report in (candidate, reference):
        require([row["height"] for row in report["observations"]] == list(heights), f"{name}: missing policy height")
    rows = {}
    for observed, expected in zip(candidate["observations"], reference["observations"], strict=True):
        height = observed["height"]
        if cutoff is not None:
            require(height < cutoff or set(observed) == set(CAPABILITY_FIELDS),
                    f"{name}: post-cutoff observer evaluated an unsupported monetary regime")
            require(height < cutoff or set(expected) == set(CAPABILITY_FIELDS),
                    f"{name}: reference evaluated an unsupported monetary regime")
        compare_policy_row(observed, expected, name, funding_overlap_end=funding_overlap_end)
        if cutoff is None or height < cutoff:
            check_deferred_observation(observed, name)
        rows[height] = observed
    if cutoff is not None:
        require(rows[cutoff - 1]["era"] == supported_era
                and rows[cutoff - 1]["eraSelection"]["v4EligibleBySelectedEra"]
                and rows[cutoff - 1]["eraSelection"]["v5EligibleBySelectedEra"]
                and rows[cutoff - 1]["eraSelection"]["v6EligibleBySelectedEra"]
                and rows[cutoff - 1]["adapterCapability"]["historicalAdapterSupportsHeight"]
                and all(row["era"] == unsupported_era
                        and not row["eraSelection"]["v4EligibleBySelectedEra"]
                        and not row["eraSelection"]["v5EligibleBySelectedEra"]
                        and not row["eraSelection"]["v6EligibleBySelectedEra"]
                        and not row["adapterCapability"]["historicalAdapterSupportsHeight"]
                        and row["adapterCapability"]["boundary"] == capability_boundary
                        and not row["orchardRestricted"]
                        for height, row in rows.items() if height >= cutoff),
                f"{name}: missing supported/unsupported capability transition")
    for row, reference_row in zip(rows.values(), reference["observations"], strict=True):
        height = row["height"]
        selection = row["eraSelection"]
        require(selection["exactCoinbaseBySelectedEra"] == row["exactCoinbase"],
                f"{name}: unlabeled exact-claim era selection at {height}")
        if cutoff is not None and height >= cutoff:
            continue
        claim = row["claimCases"]
        source_claim = reference_row["claimCases"]
        expected_cases = {"zeroFees", "nonzeroFees", "underclaim", "overclaim", "maxCoinbase",
                          "maxFees", "negativeFee", "outOfRangeCoinbase"}
        if row["era"] in {"nu5", "nu6", "nu6_1", "nu6_2", "nu6_3"}:
            expected_cases.add("signedShielded")
        require(set(claim) == expected_cases, f"{name}: incomplete policy claim probes at {height}")
        require(claim["zeroFees"]["accepted"] and claim["nonzeroFees"]["accepted"]
                and not any(claim[key]["accepted"]
                            for key in ("overclaim", "maxCoinbase", "maxFees", "negativeFee", "outOfRangeCoinbase"))
                and not claim["negativeFee"]["feeInRange"]
                and claim["underclaim"]["accepted"] != row["exactCoinbase"],
                f"{name}: missing checked claim case at {height}")
        require(source_claim["negativeFee"]["referenceVerdict"]["kind"] == "amount_domain"
                and source_claim["outOfRangeCoinbase"]["referenceVerdict"]["kind"] == "amount_domain"
                and not source_claim["negativeFee"]["referenceVerdict"]["executed"]
                and claim["outOfRangeCoinbase"]["input"]["transparentValue"] == claim["maxCoinbase"]["coinbaseValue"] + 1,
                f"{name}: missing amount-domain construction observations at {height}")
        rejected_sources = [source_claim[key]["referenceVerdict"] for key in ("overclaim", "maxCoinbase", "maxFees")]
        require(all(source["executed"] and source["kind"] == "consensus_rejected"
                    and isinstance(source["sourceErrorVariant"], str) for source in rejected_sources),
                f"{name}: source consensus rejection lacks its observed error variant at {height}")
        require(claim["maxCoinbase"]["claimedInRange"] == (row["deferredNetChange"] <= 0)
                and claim["maxFees"]["claimedInRange"] and not claim["maxFees"]["availableInRange"],
                f"{name}: missing staged signed/deferred or subsidy/fee overflow observation")
        if "signedShielded" in claim:
            signed = claim["signedShielded"]
            components = signed["input"]
            require(signed["accepted"] and source_claim["signedShielded"]["referenceVerdict"]["executed"]
                    and components["kind"] == "signed_shielded_components"
                    and components["saplingValueBalance"] == -17
                    and components["orchardValueBalance"] == -19
                    and components["transparentValue"] == signed["coinbaseValue"] - 36,
                    f"{name}: missing signed shielded coinbase component observation at {height}")
        if row["funding"]:
            require(sum(stream["roundedAt107"] for stream in row["funding"]) == 20,
                    f"{name}: missing independently rounded synthetic funding case")
    if public_revision is not None:
        verify_public_revision2_witness(rows, reference["observations"], name, **public_revision)
    if prefix is not None:
        # Perturb actual configured-oracle observations, not the case inputs.
        row = next(row for row in reference["observations"] if row["era"] == control_era)
        height = row["height"]
        cases = row["claimCases"]
        original = cases["overclaim"]["referenceVerdict"]
        controls = []
        for control, accepted, verdict, expected in (
            ("flip-invoked-verdict", True,
             {**original, "kind": "accepted", "detail": None, "sourceErrorVariant": None},
             f"{name} policy verdict differs at {height}/overclaim"),
            ("substitute-copied-formula-origin", False, {**original, "origin": "adapter_copied_formula"},
             f"{name} policy reference did not call miner_fees_are_valid at {height}/overclaim"),
        ):
            mutation = {**row, "claimCases": {**cases, "overclaim": {
                **cases["overclaim"], "accepted": accepted, "referenceVerdict": verdict}}}
            try:
                compare_policy_row(rows[height], mutation, name, funding_overlap_end=funding_overlap_end)
            except ValueError as error:
                diagnostic = str(error)
                require(diagnostic == expected, f"{control} failed at the wrong gate: {diagnostic}")
            else:
                raise ValueError(f"policy differential accepted {control}")
            controls.append({"id": control, "observed": original, "perturbed": verdict, "rejection": diagnostic})
        receipt = work / control_receipt
        receipt.write_text(json.dumps({"height": height, "case": "overclaim", "controls": controls}, indent=2) + "\n")
        files.append(identity(receipt))
    return rows, files


def qualify_policy(root: Path, work: Path, lean: Path, zebra: Path, configured: Path,
                   prefix: Path) -> tuple[dict, dict, list[dict], list[dict]]:
    work.mkdir()
    mainnet = root / "profiles/zcash-historical-mainnet-v2.json"
    testnet_source = root / "profiles/configured-regtest-nu5-sprout.json"
    testnet = work / "public-testnet-revision2-parameters.json"
    mainnet_document = json.loads(mainnet.read_bytes())
    testnet_document = public_testnet_parameters(mainnet_document, json.loads(testnet_source.read_bytes()))
    testnet.write_text(json.dumps(testnet_document, indent=2) + "\n")
    main_consensus, test_consensus = mainnet_document["consensus"], testnet_document["consensus"]
    main_period = funding_period_boundary(main_consensus, 3146401)
    test_period = funding_period_boundary(test_consensus, 3536501)
    main_rotations = funding_rotation_boundaries(
        main_consensus, PUBLIC_NU63["mainnet"]["nu6_3"], PUBLIC_NU63["mainnet"]["nu7"])
    test_rotations = funding_rotation_boundaries(
        test_consensus, PUBLIC_NU63["testnet"]["nu6_3"], PUBLIC_NU63["testnet"]["nu7"])
    require(MAINNET_NU63_INTERIOR in main_rotations and test_rotations,
            "public NU6.3 funding-rotation sample is incomplete")
    main_heights = public_heights((1046400, 1687104, 2726400, 3146400, main_period, *main_rotations,
                                   *PUBLIC_NU63["mainnet"].values()), 1046400, PUBLIC_NU63["mainnet"]["nu7"])
    test_heights = public_heights((1028500, 1116000, 1842420, 2796000, 2976000, 3396000, 3536500,
                                   test_period, *test_rotations, *PUBLIC_NU63["testnet"].values()),
                                  1116000, PUBLIC_NU63["testnet"]["nu7"])
    profiles = (
        ("mainnet", mainnet, "mainnet", main_heights, PUBLIC_NU63["mainnet"]["nu7"], None,
         PUBLIC_NU63["mainnet"]["nu7"],
         {"nu61": 3146400, "cutoff": PUBLIC_NU63["mainnet"]["nu7"], "period_boundary": main_period}),
        ("testnet", testnet, "testnet", test_heights, PUBLIC_NU63["testnet"]["nu7"], None,
         PUBLIC_NU63["testnet"]["nu7"],
         {"nu61": 3536500, "cutoff": PUBLIC_NU63["testnet"]["nu7"], "period_boundary": test_period}),
        ("configured", configured, str(configured), CONFIGURED_HEIGHTS, None, prefix, None, None),
    )
    reports, files = {}, []
    for name, doc, target, heights, cutoff, checkpoints, overlap, public_revision in profiles:
        reports[name], evidence = compare_policy(
            lean, zebra, work, name, doc, target, heights, cutoff, checkpoints,
            funding_overlap_end=overlap, public_revision=public_revision, supported_era="nu6_3",
            unsupported_era="nu7", capability_boundary="nu7",
        )
        files.extend(evidence)
    main, test, selected = (reports[name] for name in ("mainnet", "testnet", "configured"))
    for name, rows in (("Mainnet", main), ("Testnet", test)):
        _require_nu62_policy(rows, name, PUBLIC_NU63[name.lower()])
    require(main[2726399]["subsidy"] == 2 * main[2726400]["subsidy"]
            and main[2726400]["era"] == "nu6" and main[2726400]["deferred"] > 0,
            "Mainnet must combine NU6 with the second subsidy halving")
    require(test[2795999]["subsidy"] == 2 * test[2796000]["subsidy"] == 2 * test[2976000]["subsidy"]
            and test[2796000]["era"] == "nu5" and test[2976000]["era"] == "nu6"
            and all(not test[h]["funding"] and test[h]["exactCoinbase"] and test[h]["deferred"] == 0
                    for h in (3396000, 3396001, 3536499)), "Testnet must separate halving, NU6 and the zero-stream tail")
    require(selected[295]["era"] == "nu6" and selected[296]["era"] == "nu6_1"
            and selected[296]["adapterCapability"]["historicalAdapterSupportsHeight"]
            and all(selected[height]["adapterCapability"]["historicalAdapterSupportsHeight"]
                    for height in (296, 297)),
            "configured policy must support NU6.1 without an unscheduled NU6.2 cutoff")
    return selected, {name: len(reports[name]) for name in reports}, files, [
        identity(mainnet), identity(testnet_source), identity(testnet),
    ]


def _triplets(*boundaries: int) -> tuple[int, ...]:
    return tuple(sorted({height + delta for height in boundaries for delta in (-1, 0, 1)}))


def _require_nu62_schedule(document: dict, name: str, expected: dict) -> None:
    consensus = document.get("consensus", {})
    activations = consensus.get("activations", {})
    require(activations.get("nu6_2") == expected["nu6_2"] and activations.get("nu6_3") == expected["nu6_3"]
            and consensus.get("orchardRestrictionStart") == expected["restriction"],
            f"{name}: independently pinned NU6.2 deployment constants differ")


def _require_nu62_policy(rows: dict[int, dict], name: str, schedule: dict) -> None:
    restriction, activation, nu63 = (schedule[key] for key in ("restriction", "nu6_2", "nu6_3"))
    before, during, selected, after, activated = (
        rows[restriction - 1], rows[restriction], rows[activation], rows[activation + 1], rows[nu63])
    require(before["era"] == during["era"] == "nu6_1"
            and before["orchardRestricted"] is False and before["orchardEnabled"] is True
            and before["ironwoodEnabled"] is False and before["orchardCircuit"] == "InsecurePreNu6_2"
            and before["ironwoodCircuit"] is None and before["orchardCanonicalProofs"] is False
            and during["orchardRestricted"] is rows[activation - 1]["orchardRestricted"] is True
            and during["orchardCircuit"] == rows[activation - 1]["orchardCircuit"] == "InsecurePreNu6_2"
            and during["orchardCanonicalProofs"] is rows[activation - 1]["orchardCanonicalProofs"] is False
            and selected["era"] == after["era"] == "nu6_2"
            and selected["branchId"] == after["branchId"] == 0x5437f330
            and selected["orchardRestricted"] is after["orchardRestricted"] is False
            and selected["orchardEnabled"] is after["orchardEnabled"] is True
            and selected["ironwoodEnabled"] is after["ironwoodEnabled"] is False
            and selected["orchardCircuit"] == after["orchardCircuit"] == "FixedPostNu6_2"
            and selected["ironwoodCircuit"] is after["ironwoodCircuit"] is None
            and selected["orchardCanonicalProofs"] is after["orchardCanonicalProofs"] is True
            and selected["historyReset"] is True and after["historyReset"] is False
            and selected["eraSelection"]["v4EligibleBySelectedEra"]
            and selected["eraSelection"]["v5EligibleBySelectedEra"]
            and not selected["eraSelection"]["v6EligibleBySelectedEra"]
            and activated["era"] == "nu6_3" and activated["branchId"] == 0x37a5165b
            and activated["orchardRestricted"] is False
            and activated["orchardEnabled"] is activated["ironwoodEnabled"] is True
            and activated["orchardCircuit"] == activated["ironwoodCircuit"] == "PostNu6_3"
            and activated["orchardCanonicalProofs"] is activated["historyReset"] is True
            and all(activated["eraSelection"][field] for field in (
                "v4EligibleBySelectedEra", "v5EligibleBySelectedEra", "v6EligibleBySelectedEra"))
            and activated["adapterCapability"] == {
                "historicalAdapterSupportsHeight": True, "boundary": "nu7",
            },
            f"{name}: NU6.2 or NU6.3 selection differs from the independent rule map")
    if "nu7" in schedule:
        cutoff = schedule["nu7"]
        final, unsupported = rows[cutoff - 1], rows[cutoff]
        require(final["era"] == "nu6_3" and final["orchardEnabled"] is final["ironwoodEnabled"] is True
                and final["orchardCircuit"] == final["ironwoodCircuit"] == "PostNu6_3"
                and final["historyReset"] is False
                and unsupported["era"] == "nu7"
                and unsupported["orchardEnabled"] is unsupported["ironwoodEnabled"] is False
                and unsupported["orchardCircuit"] is unsupported["ironwoodCircuit"] is None
                and unsupported["orchardCanonicalProofs"] is unsupported["historyReset"] is False
                and not any(unsupported["eraSelection"][field] for field in (
                    "v4EligibleBySelectedEra", "v5EligibleBySelectedEra", "v6EligibleBySelectedEra"))
                and unsupported["adapterCapability"] == {
                    "historicalAdapterSupportsHeight": False, "boundary": "nu7",
                },
                f"{name}: NU7 capability boundary differs from the independent rule map")


def _require_nu63_schedule(document: dict, name: str, expected: dict) -> None:
    _require_nu62_schedule(document, name, expected)
    require(document.get("consensus", {}).get("activations", {}).get("nu7") == expected["nu7"],
            f"{name}: independently pinned NU7 deployment constant differs")


def _require_nu63_policy(rows: dict[int, dict], name: str, schedule: dict) -> None:
    _require_nu62_policy(rows, name, schedule)
    nu63, nu7 = schedule["nu6_3"], schedule["nu7"]
    activation, interior, final, unsupported = rows[nu63], rows[450], rows[nu7 - 1], rows[nu7]
    require(activation["historyReset"] is True
            and all(row["era"] == "nu6_3"
                    and row["orchardEnabled"] is row["ironwoodEnabled"] is True
                    and row["orchardCircuit"] == row["ironwoodCircuit"] == "PostNu6_3"
                    and all(row["eraSelection"][field] for field in (
                        "v4EligibleBySelectedEra", "v5EligibleBySelectedEra", "v6EligibleBySelectedEra"))
                    for row in (activation, interior, final))
            and interior["historyReset"] is final["historyReset"] is False
            and unsupported["era"] == "nu7"
            and unsupported["adapterCapability"]["historicalAdapterSupportsHeight"] is False,
            f"{name}: configured NU6.3 interval or NU7 refusal differs from the independent rule map")


def qualify_nu62_policy(root: Path, work: Path, lean: Path, zebra: Path, configured: Path,
                        prefix: Path) -> tuple[dict, dict, list[dict], list[dict]]:
    """Retain NU6.2 policy distinctions while observing the now-supported NU6.3 era."""
    work.mkdir()
    mainnet = root / "profiles/zcash-historical-mainnet-v2.json"
    testnet_source = root / "profiles/configured-regtest-nu5-sprout.json"
    testnet = work / "public-testnet-nu62-parameters.json"
    mainnet_document = json.loads(mainnet.read_bytes())
    testnet_document = public_testnet_parameters(mainnet_document, json.loads(testnet_source.read_bytes()))
    configured_document = json.loads(configured.read_bytes())
    _require_nu63_schedule(mainnet_document, "Mainnet", PUBLIC_NU63["mainnet"])
    require(testnet_document.get("scope") == "testnet-revision2-activation-and-monetary-parameters",
            "public Testnet probe is not explicitly parameter-only")
    _require_nu63_schedule(testnet_document, "Testnet", PUBLIC_NU63["testnet"])
    _require_nu62_schedule(configured_document, "configured Regtest",
                           {"restriction": 408, "nu6_2": 412, "nu6_3": 420})
    testnet.write_text(json.dumps(testnet_document, indent=2) + "\n")
    profiles = (
        ("mainnet-nu62", mainnet, "mainnet", _triplets(*PUBLIC_NU63["mainnet"].values()),
         PUBLIC_NU63["mainnet"]["nu7"], None, PUBLIC_NU63["mainnet"]),
        ("testnet-nu62", testnet, "testnet", _triplets(*PUBLIC_NU63["testnet"].values()),
         PUBLIC_NU63["testnet"]["nu7"], None, PUBLIC_NU63["testnet"]),
        ("configured-nu62", configured, str(configured), NU62_CONFIGURED_HEIGHTS, None, prefix,
         {"restriction": 408, "nu6_2": 412, "nu6_3": 420}),
    )
    reports, files = {}, []
    for name, document, target, heights, cutoff, checkpoints, schedule in profiles:
        reports[name], evidence = compare_policy(
            lean, zebra, work, name, document, target, heights, cutoff, checkpoints,
            funding_overlap_end=cutoff if checkpoints is None else None,
            control_era="nu6_2", control_receipt=f"{name}-claim-verdict-mutation.json",
            supported_era="nu6_3", unsupported_era="nu7", capability_boundary="nu7",
        )
        files.extend(evidence)
        _require_nu62_policy(reports[name], name, schedule)
    return reports["configured-nu62"], {name: len(rows) for name, rows in reports.items()}, files, [
        identity(mainnet), identity(testnet_source), identity(testnet), identity(configured),
    ]


def qualify_nu63_policy(root: Path, work: Path, lean: Path, zebra: Path, configured: Path,
                        prefix: Path) -> tuple[dict, dict, list[dict], list[dict]]:
    """Compare the configured NU6.3 interval and its NU7 capability boundary."""
    work.mkdir()
    document = json.loads(configured.read_bytes())
    schedule = {"restriction": 408, "nu6_2": 412, "nu6_3": 420, "nu7": 480}
    _require_nu63_schedule(document, "configured Regtest", schedule)
    rows, files = compare_policy(
        lean, zebra, work, "configured-nu63", configured, str(configured), NU63_CONFIGURED_HEIGHTS, 480, prefix,
        control_era="nu6_3", control_receipt="configured-nu63-claim-verdict-mutation.json",
        supported_era="nu6_3", unsupported_era="nu7", capability_boundary="nu7",
    )
    _require_nu63_policy(rows, "configured Regtest", schedule)
    return rows, {"configured-nu63": len(rows)}, files, [identity(configured)]


def qualify_nu61_policy(root: Path, work: Path, lean: Path, zebra: Path, configured: Path,
                        prefix: Path) -> tuple[dict, dict, list[dict], list[dict]]:
    """Qualify the configured NU6.1 boundary lane, separately from public probes."""
    work.mkdir()
    rows, files = compare_policy(lean, zebra, work, "configured-nu61", configured, str(configured),
                                 NU61_CONFIGURED_HEIGHTS, None, prefix, control_era="nu6_1",
                                 control_receipt="configured-nu61-claim-verdict-mutation.json")
    require(rows[295]["era"] == "nu6" and rows[296]["era"] == "nu6_1"
            and rows[296]["branchId"] == 0x4dec4df0
            and rows[296]["adapterCapability"]["historicalAdapterSupportsHeight"],
            "configured NU6.1 activation was not selected as supported")
    activation_payout = rows[296]["lockboxDisbursements"]
    require(len(activation_payout) == 10 and all(item["value"] == 52_500_000 for item in activation_payout)
            and rows[296]["deferred"] == 37_500_000 and rows[296]["deferredNetChange"] == -487_500_000,
            "configured NU6.1 activation does not expose its selected payout and signed net change")
    before_period, period = (funding_by_id(rows[height], "configured NU6.1")[2]["index"] for height in (299, 300))
    require(before_period + 1 == period and rows[395]["era"] == rows[396]["era"] == "nu6_1",
            "configured NU6.1 period or maturity-boundary selection is incomplete")
    require(not rows[407]["orchardRestricted"] and rows[408]["orchardRestricted"]
            and rows[411]["orchardRestricted"],
            "configured Orchard restriction does not have the required pre-NU6.2 interval")
    return rows, {"configured-nu61": len(rows)}, files, [identity(configured)]


def qualify_nu61_profiles(work: Path, zebra: Path, configured: Path, mainnet: Path,
                          prefix: Path) -> tuple[int, list[dict]]:
    """Malformed deployments fail before native verification or parameter observation."""
    work.mkdir()
    candidates = json.loads(configured.read_bytes())
    public = json.loads(mainnet.read_bytes())
    bad_address = deepcopy(candidates)
    bad_address["consensus"]["subsidy"]["lockboxDisbursements"][0]["address"] = "not-a-Zcash-address"
    wrong_network = deepcopy(candidates)
    wrong_network["consensus"]["subsidy"]["lockboxDisbursements"][0].update(PUBLIC_LOCKBOX["mainnet"])
    bad_script = deepcopy(candidates)
    bad_script["consensus"]["subsidy"]["lockboxDisbursements"][0]["scriptPubKey"] = "51"
    negative = deepcopy(candidates)
    negative["consensus"]["subsidy"]["lockboxDisbursements"][0]["value"] = -1
    aggregate = deepcopy(candidates)
    for item in aggregate["consensus"]["subsidy"]["lockboxDisbursements"][:2]:
        item["value"] = MAX_MONEY // 2 + 1
    wrong_interval = deepcopy(candidates)
    wrong_interval["consensus"]["orchardRestrictionStart"] = 412
    missing_payout = deepcopy(public)
    del missing_payout["consensus"]["subsidy"]["lockboxDisbursements"]
    rows, files = [], []
    for name, document, checkpoint_index, detail in (
        ("invalid-lockbox-address", bad_address, prefix, "profile transparent address is not Zebra-parseable"),
        ("wrong-lockbox-network", wrong_network, prefix, "profile transparent address belongs to the wrong network"),
        ("unbound-lockbox-script", bad_script, prefix, "profile transparent scriptPubKey does not bind its encoded address"),
        ("negative-lockbox-value", negative, prefix, "lockbox disbursement value is negative"),
        ("above-cap-lockbox-total", aggregate, prefix, "lockbox disbursement total is outside the monetary domain"),
        ("restriction-start-at-cutoff", wrong_interval, prefix, "Orchard restriction is not below NU6.2"),
        ("omitted-fixed-public-payout", missing_payout, None, "Mainnet profile omits the fixed NU6.1 lockbox disbursements"),
    ):
        path = work / f"{name}.json"
        path.write_text(json.dumps(document) + "\n")
        argv = [str(zebra), "--observe-policy", str(path), "--heights", "296"]
        if checkpoint_index is not None:
            argv += ["--prefix-index", str(checkpoint_index)]
        outcome = subprocess.run(argv, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30)
        require(outcome.returncode == 2 and not outcome.stdout
                and outcome.stderr.startswith("historical-canopy-reference: ") and detail in outcome.stderr,
                f"{name}: native profile did not return its controlled diagnostic: {outcome.stderr.strip()}")
        wire = identity(path)
        files.append(wire)
        rows.append({"case": name, "command": argv, "input": wire,
                     "exitCode": outcome.returncode, "diagnostic": outcome.stderr.rstrip()})
    report = work / "controls.json"
    report.write_text(json.dumps(rows, indent=2) + "\n")
    return len(rows), [*files, identity(report)]
