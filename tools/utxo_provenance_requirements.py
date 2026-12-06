"""Reviewed evidence obligations, separate from the mixed probe's request generator."""
from __future__ import annotations

import re

if __package__:
    from .historical_capture import require
else:
    from historical_capture import require

SCENARIO = "scenario:history-utxo-provenance-execution"
SELECTOR = ("ordinal", "target", "inputIndex", "hashType")


def signing_selector(row: dict) -> dict:
    return {key: row[key] for key in SELECTOR}


def _hash(value: object) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def _natural(value: object) -> bool:
    return type(value) is int and value >= 0


def inventory(scenario: dict) -> dict:
    """Use the declared cases, never the cases the request generator happened to emit."""
    cases = scenario.get("provenance_cases")
    require(isinstance(cases, dict) and set(cases) == {"histories", "representations", "consumers"},
            "missing provenance case inventory")
    histories, representations, uses = (cases[key] for key in ("histories", "representations", "consumers"))
    require(all(isinstance(rows, dict) and rows for rows in (histories, representations, uses)),
            "empty or malformed provenance history, representation or consumer inventory")
    require(all(name and _hash(raw) for name, raw in representations.items()), "malformed representation inventory")
    for name, row in histories.items():
        require(isinstance(row, dict) and set(row) == {"profile", "through", "snapshots", "rejection"},
                f"{name}: malformed required history")
        through, cuts, reject = row["through"], row["snapshots"], row["rejection"]
        require(isinstance(row["profile"], str) and row["profile"].startswith("configured-regtest-")
                and _natural(through) and isinstance(cuts, list) and cuts
                and all(_natural(h) for h in cuts) and cuts == sorted(set(cuts)) and cuts[-1] == through,
                f"{name}: invalid required history profile or snapshot cuts")
        if reject is not None:
            require(isinstance(reject, dict) and set(reject) == {"id", "height", "stage", "code"}
                    and type(reject["height"]) is int and 0 < reject["height"] <= through
                    and reject["height"] - 1 in cuts and reject["height"] in cuts
                    and reject["stage"] in ("prepare", "finalize")
                    and all(isinstance(reject[field], str) and reject[field] for field in ("id", "code")),
                    f"{name}: missing rejection or repair cut")
    ids = set()
    for name, rows in uses.items():
        require(name in histories and isinstance(rows, list) and rows, f"{name}: missing consumer history or uses")
        selectors = set()
        for row in rows:
            require(isinstance(row, dict) and set(row) == {"id", "height", "format", "rawSha256", "transactionId",
                    "origins", "authorizationSpan", *SELECTOR}, f"{name}: malformed consumer obligation")
            identifier, height, ordinal = row["id"], row["height"], row["ordinal"]
            require(isinstance(identifier, str) and identifier and identifier not in ids
                    and _natural(height) and 0 < height <= histories[name]["through"] and _natural(ordinal)
                    and row["format"] in ("v5", "v6") and _hash(row["rawSha256"]) and _hash(row["transactionId"]),
                    f"{name}: duplicate or unbound consumer identity")
            ids.add(identifier)
            origins = row["origins"]
            require(isinstance(origins, list) and origins and all(isinstance(cut, list) and len(cut) == 4
                    and all(_natural(value) for value in cut) and tuple(cut[:2]) < (height, ordinal) for cut in origins),
                    f"{identifier}: missing ordered creator provenance")
            target, index, mode, span = (row[key] for key in ("target", "inputIndex", "hashType", "authorizationSpan"))
            require((target == "transparent" and _natural(index) and index < len(origins)
                     and type(mode) is int and mode in (1, 2, 3, 129, 130, 131) and span is None)
                    or (target == "saplingBinding" and index is None and mode is None and isinstance(span, list)
                        and len(span) == 2 and all(_natural(offset) for offset in span) and span[1] - span[0] == 64),
                    f"{identifier}: invalid signing use or authorization span")
            selector = (height, ordinal, target, index, mode)
            require(selector not in selectors, f"{name}: duplicate required consumer selector")
            selectors.add(selector)
    return cases
