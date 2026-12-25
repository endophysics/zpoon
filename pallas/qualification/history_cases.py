"""Frozen genuine V5/V6 source slice and independent Action expectations."""

from dataclasses import dataclass, replace
from hashlib import file_digest, sha256
import json
from pathlib import Path
import sys

# Reuse the maintained independent original-byte/digest/Pallas reference.
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import v6_reference
from orchard_action_reference import BundleExpectation, match_receipts, read_block
from v5_cases import parse_v5

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from historical_checked import equal, historical_request, native_request, wire


PROFILE = "f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e"
ZEBRA = "534549fe6b4c851b4785515fd03380cbea9e1a23"
HEIGHTS = (413, 424, 428)
INVENTORY = ((413, 1, 11), (413, 2, 11), (424, 1, 11), (424, 1, 15), (428, 1, 15), (428, 2, 15))
LINES = {"native": (1, 615, 616, 637, 638, 645, 646), "worker": (828, 829, 850, 851, 858, 859),
         "prefix": range(1, 214)}
# Full issued stream SHA-256; compact slices have a separate identity.
ORIGIN = {
    "native.stdin.raw": ("6c9295e8155ab7aceca61f90b30a3a8ead7e62a946f24775384b29b2fa65ae92", "f091c0dd9c7a2605a709f4af76d38b32dbe85a2e0f8fd2a97c70d9af0125ea40"),
    "native.stdout.raw": ("c9e023a2490b0a598d6947c316b41720dbb5d86915b841c93ebed0cb2d95b20a", "afe4f1bbbce17e0ec962e1db6d262483d0aa6941509c63b28c6ea3080d883448"),
    "worker.stdin.raw": ("2646eccd586cffb40a1cebcf6d7863a0a662281c34adf8125780820176db86cd", "360ddeef0ac146573288c66bd41af7b4fa0d134d75b628a39ef66a3eb87c91a6"),
    "worker.stdout.raw": ("f4d4cb299dfa20cb59200cf3b401af6a52071dd1e24eab4df5427d047b5c62cb", "34c48f29aa45e289be6d80773183f750b0cca37612589bcd3569da273d89eec7"),
    "prefix.stdin.raw": ("7ceebc5f5d38bf9256af32a9ad137999f68f02d21b745f1eb3377ad8607cc198", "925ffb64a1e44082138b62e81a24d526986c601e185708f6c9f0e0c82dfb49fb"),
    "prefix.stdout.raw": ("a6341214ca637bcf738e805d6e038d90640a88952a419c136d22c6ced9cc509e", "47526ab4c030d396379117143fb03cecb4e9a6d1b8a1e86af46f2948844b5c9a"),
}
ORIGINAL_NATIVE = {"bytes": 84455176, "sha256": "f0a52566f68888bab26ac30ae99d891f8e0af9063512eb8630c99105faae912f"}
ORIGINAL_WORKER = {"bytes": 119592328, "sha256": "6285ea7d7ec46bb4a1ce4ebbcb3e67f1a158a72b926371909250df9cb06fff67"}
PROFILE_FILE = "profile.json"
PREFIX_FILE = "checkpoint-index.jsonl"
# The issued owner includes its machine-local storage backend path. It is
# unrelated to the selected jobs. The portable projection has its own pin.
OWNER = "worker.stdout.portable.jsonl"
OWNER_SHA256 = "36c4daa7264cd26ad69ff1276b5969d2a5f3fa83262419eb92235c9b4e890480"


class CampaignError(ValueError):
    pass


def require(condition: bool, label: str) -> None:
    if not condition:
        raise CampaignError(label)


def identity(path: Path) -> dict:
    count = path.stat().st_size
    with path.open("rb") as handle:
        return {"bytes": count, "sha256": file_digest(handle, "sha256").hexdigest()}


def frame(raw: bytes) -> dict:
    def distinct(pairs):
        data = dict(pairs)
        require(len(data) == len(pairs), "duplicate field in JSON frame")
        return data

    def reject_constant(value):
        raise CampaignError(f"non-JSON constant {value}")

    require(raw.endswith(b"\n") and raw.count(b"\n") == 1, "incomplete JSON frame")
    result = json.loads(raw, object_pairs_hook=distinct, parse_constant=reject_constant)
    require(isinstance(result, dict), "JSON frame is not an object")
    return result


def frames(path: Path) -> list[dict]:
    with path.open("rb") as stream:
        return [frame(line) for line in stream]


def pairs(path: Path, actor: str):
    replies = OWNER if actor == "worker" else f"{actor}.stdout.raw"
    return list(zip(frames(path / f"{actor}.stdin.raw"), frames(path / replies), strict=True))


def portable_owner(raw: bytes) -> bytes:
    require(sha256(raw).hexdigest() == ORIGIN["worker.stdout.raw"][1], "issued owner slice")
    rows = []
    for line in raw.splitlines(keepends=True):
        row = frame(line)
        if row["outcome"] == "accepted":
            del row["historyStage"]["backend"]
        rows.append(wire(row))
    projected = b"".join(rows)
    require(sha256(projected).hexdigest() == OWNER_SHA256, "portable owner projection")
    return projected


def checkpoint_index(path: Path, profile: bytes) -> bytes:
    """Reconstruct only the metadata that native primitive initialization reads.

    The native primitive service does not open corpus `path` members. For
    reproduction they designate the raw project frames in the retained slice.
    This is not a recreated full validation corpus or a replay of its blocks.
    """
    exchanges = pairs(path, "prefix")
    _, hello = exchanges[0]
    require(hello.get("outcome") == "ok" and hello.get("profileSha256") == PROFILE
            and hello.get("sourcePin") == ZEBRA, "retained checkpoint handshake")
    canopy = json.loads(profile)["consensus"]["activations"]["canopy"]
    require(len(exchanges) == 1 + canopy * 2, "checkpoint source inventory")
    parent = "00" * 32
    rows = []
    for height, ((project, projected), (execute, executed)) in enumerate(zip(exchanges[1::2], exchanges[2::2], strict=True)):
        raw = bytes.fromhex(project["rawBlock"])
        _, end = v6_reference._header(raw, 0, len(raw))
        raw_hash = sha256(raw).hexdigest()
        block_hash = sha256(sha256(raw[:end]).digest()).digest()[::-1].hex()
        require(raw[4:36][::-1].hex() == parent and project["command"] == "project"
                and execute["command"] == "execute" and projected["outcome"] == executed["outcome"] == "ok"
                and all(r["ok"] is True for r in executed["receipts"]), f"retained checkpoint H{height}")
        require(equal([block_hash, raw_hash, parent], [projected["block"][k] for k in ("hash", "rawSha256", "parentHash")])
                and execute["jobs"][0]["height"] == height, f"checkpoint H{height} source identity")
        rows.append(wire({"height": height, "blockHash": block_hash, "rawSha256": raw_hash,
                          "path": f"checkpoint-source/{height}.raw"}))
        parent = block_hash
    return b"".join(rows)


def stage(issued: Path, path: Path) -> None:
    path.mkdir()
    profile = (issued / "source/profiles/configured-regtest-nu7.json").read_bytes()
    require(sha256(profile).hexdigest() == PROFILE, "issued profile identity")
    (path / PROFILE_FILE).write_bytes(profile)
    for name, (original, sliced) in ORIGIN.items():
        full = issued / "output/history" / name
        require(identity(full)["sha256"] == original, f"issued {name} identity")
        selected = frozenset(LINES[name.split(".", 1)[0]])
        with full.open("rb") as stream:
            data = b"".join(line for i, line in enumerate(stream, 1) if i in selected)
        require(sha256(data).hexdigest() == sliced, f"issued {name} source slice")
        if name == "worker.stdout.raw":
            (path / OWNER).write_bytes(portable_owner(data))
        else:
            (path / name).write_bytes(data)
    (path / PREFIX_FILE).write_bytes(checkpoint_index(path, profile))


@dataclass(frozen=True)
class Case:
    label: str
    raw: bytes
    era: str
    expected: BundleExpectation
    retained_receipt: dict

    @property
    def job(self) -> dict:
        return self.retained_receipt["job"]

    @property
    def observation(self) -> dict:
        return self.expected.observation

    @staticmethod
    def span(interval: list[int]) -> dict:
        return dict(zip(("start", "end"), interval, strict=True))

    def request(self) -> dict:
        return historical_request(self.raw, self.era, self.job, self.span(self.expected.source_spans["transaction"]))

    def result(self, stage_name: str, *, valid: bool = True) -> dict:
        result = {"outcome": "ok" if valid else "native_rejected", "stage": stage_name, "job": self.job,
                  "transactionSpan": self.span(self.expected.source_spans["transaction"]),
                  "componentSpan": self.span(self.expected.source_spans["bundle"]), "actionAuthorization": self.observation}
        if not valid:
            result["code"] = self.observation["pool"]
        return result


def sources(path: Path) -> tuple[bytes, list[Case]]:
    profile = (path / PROFILE_FILE).read_bytes()
    require(sha256(profile).hexdigest() == PROFILE, "retained profile identity")
    for name, (_, sliced) in ORIGIN.items():
        if name == "worker.stdout.raw":
            name, sliced = OWNER, OWNER_SHA256
        require(identity(path / name)["sha256"] == sliced, f"retained {name} source slice identity")
    require((path / PREFIX_FILE).read_bytes() == checkpoint_index(path, profile), "native checkpoint index identity")
    native = pairs(path, "native")
    worker = pairs(path, "worker")
    require(native[0][0] == native_request("hello") and native[0][1].get("sourcePin") == ZEBRA
            and native[0][1].get("profileSha256") == PROFILE, "retained native handshake identity")
    activations = json.loads(profile)["consensus"]["activations"]
    cases = []
    for height, ((project, projected), (execute, executed), (prepare, prepared), (finalize, finalized)) in zip(
        HEIGHTS, zip(native[1::2], native[2::2], worker[::2], worker[1::2], strict=True), strict=True,
    ):
        require([project["command"], execute["command"], prepare["command"], finalize["command"]]
                == ["project", "execute", "prepare", "finalize"]
                and [projected["outcome"], executed["outcome"], prepared["outcome"], finalized["outcome"]]
                == ["ok", "ok", "prepared", "accepted"], f"H{height} native/owner capture stages")
        require(equal(prepare["block"], projected["block"]) and equal(execute["jobs"], prepared["jobs"])
                and len(executed["receipts"]) == len(finalize["receipts"])
                and equal([finalized["height"], finalized["blockHash"]], [height, projected["block"]["hash"]]),
                f"H{height} retained original admission context")
        action_receipts = []
        prevouts = {}
        for job, receipt, installed in zip(execute["jobs"], executed["receipts"], finalize["receipts"], strict=True):
            if job["kind"] in (11, 15):
                # The historical owner might strip adapter readback from its wire
                # receipt; never treat its finalization as fresh checked acceptance.
                require(equal(job, receipt["job"]) and equal(job, installed["job"])
                        and receipt["ok"] is installed["ok"] is True,
                        f"H{height} action job native/installed correspondence")
                action_receipts.append(receipt)
                tx, outputs = job["txIndex"], job["previousOutputs"]
                require(tx not in prevouts or equal(prevouts[tx], outputs), f"H{height} ordered previous outputs")
                prevouts[tx] = outputs
        raw = bytes.fromhex(project["rawBlock"])
        expected = read_block(raw, profile_bytes=profile, height=height, previous_outputs=prevouts)
        match_receipts(expected, action_receipts)
        era = max((key for key, start in activations.items() if start <= height), key=activations.__getitem__)
        for item, receipt in zip(expected, action_receipts, strict=True):
            job = receipt["job"]
            cases.append(Case(f"h{height}-tx{job['txIndex']}-{item.observation['pool']}", raw, era, item, receipt))
    require(tuple((c.job["height"], c.job["txIndex"], c.job["kind"]) for c in cases) == INVENTORY,
            "required historical occurrence inventory")
    require(len({c.observation["bindingKey"] for c in cases}) == len(cases), "distinguishable historical bundles")
    return profile, cases


def wrong_context(profile: bytes, case: Case) -> Case:
    """Change only the signed expiry height; keep proof rows, keys and signatures."""
    raw, tx = case.raw, case.job["txIndex"]
    block, _ = v6_reference._block(raw, 0, len(raw))
    start, stop = block["transactions"][tx]["location"]
    expiry = parse_v5(raw, start, stop)["expiryHeight"]
    lo, hi = expiry["location"]
    changed = raw[:lo] + (expiry["value"] ^ 1).to_bytes(4, "little") + raw[hi:]
    prevouts = {tx: case.job["previousOutputs"]}
    target = next(item for item in read_block(changed, profile_bytes=profile, height=case.job["height"],
                                             previous_outputs=prevouts)
                  if item.job["txIndex"] == tx and item.job["kind"] == case.job["kind"])
    require(target.observation["sighash"] != case.observation["sighash"]
            and equal({**target.observation, "sighash": case.observation["sighash"]}, case.observation)
            and equal(target.source_spans, case.expected.source_spans), "wrong context must change only the signed digest")
    return replace(case, label="wrong-signed-context", raw=changed, expected=target,
                   retained_receipt={"job": {**case.job, "rawSha256": target.job["rawSha256"]}})
