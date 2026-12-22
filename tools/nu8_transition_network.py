"""Check the instantiated modern network, not the builder inputs.

The caller must separately bind the checkpoint hashes to the original prefix.  NU8
at 600 is the comparison deployment override for the NU7-only base profile.
"""


def _equal(label, actual, expected):
    if actual != expected:
        raise ValueError(f"network {label}: observed {actual!r}, expected {expected!r}")


def verify(profile, readback):
    """Raise ValueError when the effective reference network differs from the profile."""
    c = profile["consensus"]
    net, a, pow_, sub = profile["network"], c["activations"], c["pow"], c["subsidy"]
    activation = 600 if profile["profileId"] == "configured-regtest-nu7" else a["nu8"]
    _equal("network kind", (net["kind"], net["addressNetwork"], net["zebraCompatible"]), ("configured_regtest", "testnet", True))
    _equal("profile NU8", a.get("nu8", 600), activation)
    fixed_pow = {"equihashN": 200, "equihashK": 9, "powLimit": "0f0f0f0000000000000000000000000000000000000000000000000000000000", "averagingWindow": 17, "maxAdjustUp": 16, "maxAdjustDown": 32, "preBlossomSpacing": 150, "postBlossomSpacing": 75, "noRetargeting": False, "minDifficultyAfterParentHeight": 299187}
    _equal("fixed profile PoW", pow_, fixed_pow)
    _equal("profile economic constants", (sub["maxMoney"], sub["maxSubsidy"], sub["coinbaseMaturity"]), (2100000000000000, 1250000000, 100))
    _equal("exceptions", c["exceptions"], {"localFutureSeconds": 7200, "mtpFutureSeconds": 5400, "mtpFutureFirstHeight": 653606, "zip209Enabled": True, "sproutBalanceCheckpoint": None})
    for key, value in {
        "name": net["name"], "magic": net["magic"], "kind": "Testnet", "regtest": False,
        "genesis": c["genesis"]["blockHash"], "emptyTrees": {"sproutRoot": c["genesis"]["emptySproutRoot"], "saplingRoot": c["genesis"]["emptySaplingRoot"], "saplingFrontier": c["genesis"]["emptySaplingFrontier"]}, "powDisabled": False, "powLimit": pow_["powLimit"],
        "slowStart": sub["slowStartInterval"], "preHalving": sub["preBlossomHalvingInterval"],
        "postHalving": sub["postBlossomHalvingInterval"], "postNu7Halving": sub["postBlossomHalvingInterval"] * 3,
        "fundingPeriod": sub["fundingPeriodLength"], "coinbaseUnshielded": not sub["coinbaseMustBeShielded"],
        "nsmSeed": c["nu7"]["initialNsmValueBalance"], "nsmReissuance": c["nu7"]["nsmReissuanceHeight"],
        "orchardRestriction": c["orchardRestrictionStart"], "mandatoryCheckpoint": a["canopy"] - 1,
        "founders": sub["founders"],
        "lockboxDisbursements": [{"address": d["address"], "script": d["scriptPubKey"], "value": d["value"]} for d in sub["lockboxDisbursements"]],
    }.items():
        _equal(key, readback[key], value)
    _equal("empty Sprout frontier format", c["genesis"]["emptySproutFrontier"], "000000")
    _equal("Canopy checkpoint height", a["canopy"], 106)
    checkpoints = readback["checkpoints"]
    _equal("checkpoint heights", [entry["height"] for entry in checkpoints], list(range(106)))
    _equal("checkpoint genesis", checkpoints[0]["hash"], c["genesis"]["blockHash"])
    if any(not isinstance(entry["hash"], str) or len(entry["hash"]) != 64 for entry in checkpoints):
        raise ValueError("invalid checkpoint hash")
    branch = {"overwinter":"5ba81b19", "sapling":"76b809bb", "blossom":"2bb40e60", "heartwood":"f5b9230b", "canopy":"e9ff75a6", "nu5":"c2d6d0b4", "nu6":"c8e71055", "nu6_1":"4dec4df0", "nu6_2":"5437f330", "nu6_3":"37a5165b", "nu7":"77190ad9", "nu8":"42e13092"}
    heights = {"genesis": 0, "before_overwinter": 1, **a, "nu8": activation}
    schedule = {}
    for name, height in heights.items():
        spacing = 150 if name in ("genesis", "before_overwinter", "overwinter", "sapling") else 25 if name in ("nu7", "nu8") else 75
        schedule[name] = {"height": height, "branchId": branch.get(name), "spacing": spacing, "window": 102 if name in ("nu7", "nu8") else 17}
    _equal("upgrade schedule", readback["schedule"], schedule)
    names = {0: "ecc", 1: "foundation", 2: "major_grants", 3: "deferred"}
    groups = {}
    for stream in sub["fundingStreams"]:
        _equal("funding denominator", stream["denominator"], 100)
        key = (stream["startHeight"], stream["endHeight"])
        if key[0] >= key[1]:
            raise ValueError("empty funding range")
        group = groups.setdefault(key, {})
        ident = stream["id"]
        if ident not in names or ident in group:
            raise ValueError("unsupported or duplicate funding receiver")
        group[ident] = stream
    funding = []
    for (start, end), streams in sorted(groups.items()):
        pieces = [(start, activation), (activation, end)] if start < activation < end else [(start, end)]
        for lo, hi in pieces:
            recipients = []
            for ident, stream in streams.items():
                redirect = ident == 2 and lo >= activation
                entries = stream["recipients"]
                if ident == 3:
                    _equal("deferred destination", entries, [{"kind":"deferred"}])
                elif any(r["kind"] != "transparent" for r in entries) or not entries:
                    raise ValueError("invalid funding recipient")
                addresses = [] if ident == 3 or redirect else [{"address":r["encoded"], "script":r["scriptPubKey"]} for r in entries]
                recipients.append({"receiver": "fdldf" if redirect else names[ident], "numerator": stream["numerator"], "addresses": addresses})
            funding.append({"start": lo, "end": hi, "recipients": sorted(recipients, key=lambda x:x["receiver"])})
    _equal("funding streams", readback["funding"], funding)
    # ZIP 207's signed, floor-divided period preserves the partial period at NU7.
    first_halving = sub["preBlossomHalvingInterval"] + sub["slowStartInterval"] // 2
    blossom = a["blossom"]
    if first_halving > blossom:
        first_halving = blossom + 2 * (first_halving - blossom)
    nu7 = a["nu7"]
    if first_halving > nu7:
        first_halving = nu7 + 3 * (first_halving - nu7)
    interval = sub["fundingPeriodLength"]
    post = sub["postBlossomHalvingInterval"]
    def period(height):
        if height < nu7:
            return (height - first_halving + post) // interval
        return (3 * (nu7 - first_halving + post) + height - nu7) // (3 * interval)
    selected = []
    for height in range(106, max(637, activation + 2)):
        entries = []
        for (start, end), streams in sorted(groups.items()):
            if not start <= height < end:
                continue
            for ident in (0, 1, 2):
                if ident in streams and not (ident == 2 and height >= activation):
                    entries.append({"receiver": names[ident], "address": streams[ident]["recipients"][period(height) - period(start)]["encoded"]})
        selected.append({"height":height, "addresses":entries})
    _equal("funding address selection", readback["selectedAddresses"], selected)
