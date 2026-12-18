"""Deterministic original-byte branch sessions and independent journal comparison.

The ``session`` callback executes, or reconsumes a retained execution of, one
whole session. Forward checkpoints come from separate no-undo checked sessions,
not from the branch being tested. Native snapshot comparison is a separate
cross-check performed by the caller; neither this module nor the finite journal
claims to validate the native implementation's rollback.
"""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path

import branch_native
import branch_reference as reference
from branch_sessions import live
from utxo_provenance_reference import read_original


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _load(path):
    return json.loads(Path(path).read_bytes())


def _initial(path):
    rows = Path(path).read_text().splitlines()
    require(len(rows) == 1, "expected one initialization frame")
    return json.loads(rows[0])


def _tip(state):
    return state["snapshot"][0]["state"]["tip"]


def _height(state):
    return state["snapshot"][0]["state"]["height"]


def _row(row, *, label, status, generation, height, tip, progress, code, head, observe):
    require(isinstance(row, dict), label + ": response is not an object")
    expected = {"status": status, "generation": generation, "height": height, "tip": tip,
                "progress": progress, "code": code, "head": head}
    for key, value in expected.items():
        require(type(row.get(key)) is type(value) and row.get(key) == value,
                f"{label}: {key} expected {value!r}, got {row.get(key)!r}")
    require((row.get("state") is not None) == observe, label + ": wrong observation presence")
    if observe:
        state = reference.normalized(row["state"])
        require(_height(state) == height and _tip(state) == tip, label + ": observation tip mismatch")
    return row


def _command(op, generation, blocks, *, observe=True, undo=None, token=None, budget=None):
    result = {"op": op, "generation": generation, "blocks": blocks, "observe": observe}
    if undo is not None:
        result["undo"] = undo
    if token is not None:
        response, = blocks
        return live(op, generation, token, response)
    if budget is not None:
        result["budget"] = budget
    return result


def _forward_session(session, name, init, frames, tips, observed):
    """One independent no-undo replay, with bounded full-state checkpoints."""
    commands = [_command("advance", h - 1, [frame], observe=h in observed)
                for h, frame in enumerate(frames, 1)]
    rows = session(name, "native", init, commands)
    require(isinstance(rows, list) and len(rows) == len(commands) + 1, name + ": response count")
    genesis_tip = init["block"]["hash"]
    _row(rows[0], label=name + "/genesis", status="initialized", generation=0, height=0,
         tip=genesis_tip, progress=0, code="ok", head=None, observe=True)
    checkpoints = {0: reference.normalized(rows[0]["state"])}
    for height, row in enumerate(rows[1:], 1):
        _row(row, label=f"{name}/H{height}", status="ok", generation=height, height=height,
             tip=tips[height], progress=1, code="ok", head=height, observe=height in observed)
        if height in observed:
            checkpoints[height] = reference.normalized(row["state"])
    return checkpoints


class _Schedule:
    """Build commands using a separate symbolic occurrence stack, not actor replies."""
    def __init__(self, base_height, base_tip):
        self.generation = base_height
        self.stack = [(height, f"h{height}") for height in range(1, base_height + 1)]
        self.key = f"h{base_height}"
        self.tip = base_tip
        self.commands = []
        self.events = []

    def _add(self, command, label, action, *, code="ok", progress=0, pending=None):
        self.commands.append(command)
        self.events.append(dict(label=label, action=action, code=code, progress=progress,
                                generation=self.generation, key=self.key,
                                head=self.stack[-1][0] if self.stack else None,
                                pending=pending))

    def advance(self, frame, key, label):
        command = _command("advance", self.generation, [frame])
        self.generation += 1
        self.stack.append((self.generation, key))
        self.key = key
        self._add(command, label, ("advance", key), progress=1)
        return self.generation

    def detach(self, count, label):
        ids = [issued for issued, _ in reversed(self.stack[-count:])]
        command = _command("detach", self.generation, [], undo=ids)
        del self.stack[-count:]
        self.generation += 1
        self.key = self.stack[-1][1] if self.stack else "h0"
        self._add(command, label, ("detach", ids))
        return ids

    def switch(self, count, frames, keys, label):
        ids = [issued for issued, _ in reversed(self.stack[-count:])] if count else []
        command = _command("switch", self.generation, frames, undo=ids)
        if count:
            del self.stack[-count:]
        for key in keys:
            self.generation += 1
            self.stack.append((self.generation, key))
        if not keys:
            self.generation += 1
        self.key = self.stack[-1][1] if self.stack else "h0"
        self._add(command, label, ("switch", ids, keys), progress=len(keys))
        return [issued for issued, _ in self.stack[-len(keys):]] if keys else []

    def refuse(self, command, label, code, progress=0):
        self.generation += progress + 1
        self._add(command, label, ("fail",), code=code, progress=progress)

    def prepare(self, frame, label):
        token = self.generation
        self._add(_command("prepare", token, [frame]), label, ("prepare",), pending=token)
        return token

    def retry(self, frame, token):
        command = _command("resume", self.generation, [frame], token=token)
        self._add(command, "retry-receipt-coverage", ("prepare",), code="receipt", pending=token)

    def resume(self, frame, token, key, label):
        command = _command("resume", self.generation, [frame], token=token)
        self.generation += 1
        self.stack.append((self.generation, key))
        self.key = key
        self._add(command, label, ("resume", token, key), progress=1)


def _prefix(frames, through):
    return [_command("advance", h - 1, [frames[h - 1]], observe=h == through)
            for h in range(1, through + 1)]


def _exercise_schedule(session, name, init, frames, tips, checkpoints, schedule, base=476):
    commands = _prefix(frames, base) + schedule.commands
    rows = session(name, "local", init, commands)
    require(isinstance(rows, list) and len(rows) == len(commands) + 1, name + ": response count")
    _row(rows[0], label=name + "/genesis", status="initialized", generation=0, height=0,
         tip=init["block"]["hash"], progress=0, code="ok", head=None, observe=True)
    require(reference.normalized(rows[0]["state"]) == checkpoints["h0"], name + ": genesis differs")
    for h, row in enumerate(rows[1:base + 1], 1):
        _row(row, label=f"{name}/prefix/H{h}", status="ok", generation=h, height=h,
             tip=tips[h], progress=1, code="ok", head=h, observe=h == base)
    require(reference.normalized(rows[base]["state"]) == checkpoints[f"h{base}"],
            name + ": independently replayed cut differs")
    model = reference.Reference(checkpoints[f"h{base}"])
    model.generation = base
    counts = {}
    for event, row in zip(schedule.events, rows[base + 1:], strict=True):
        label, action = event["label"], event["action"]
        if action[0] == "advance":
            model.advance(checkpoints[action[1]])
        elif action[0] == "detach":
            model.detach(action[1])
        elif action[0] == "switch":
            model.switch(action[1], [checkpoints[key] for key in action[2]])
        elif action[0] == "resume":
            model.resume(action[1], checkpoints[action[2]])
        elif action[0] == "prepare":
            require(model.prepare() == event["pending"], label + ": wrong preparation token")
        else:
            model.fail(event["progress"])
        expected = checkpoints[event["key"]]
        _row(row, label=name + "/" + label, status="ok" if event["code"] == "ok" else "refused",
             generation=event["generation"], height=_height(expected), tip=_tip(expected),
             progress=event["progress"], code=event["code"], head=event["head"], observe=True)
        require(model.generation == event["generation"], label + ": model generation mismatch")
        require((model.head if model.head is not None else base) == event["head"], label + ": model head mismatch")
        require(row.get("pending") == event["pending"], label + ": pending generation mismatch")
        if event["pending"] is not None:
            require(isinstance(row.get("jobs"), list), label + ": missing preparation jobs")
        model.compare(row["state"])
        require(model.state == expected, label + ": inverse differs from independent replay")
        if label == "bad-receipt-after-prefix":
            check_capture(row, frames[479], expected, [event["generation"] - 2, event["generation"] - 1])
        counts[label] = counts.get(label, 0) + 1
    return counts


def check_capture(row, frame, parent, issued):
    plan = row["captured"]
    require(row["issued"] == issued and plan["owner"] == issued[-1] and
            row["generation"] > max(issued) and plan["current"] is False,
            "publication reused a checker scope")
    require(reference.normalized(plan["parent"]) == parent and
            bytes.fromhex(plan["sourceHex"]) == branch_native.frame_raw(frame) and
            plan["receivedAt"] == frame["receivedAt"] and
            plan["jobs"] == [r["job"] for r in frame["finalize"]["receipts"]],
            "private preparation does not bind the reconstructed parent, source and exact jobs")


def lifecycle(session, init, frames):
    """Hold the same H2 child across the full failure matrix, including
    failed extension (no rewind) and genuine 1- and 2-edge reapplications."""
    first, child, next_block = frames[:3]
    short = deepcopy(next_block)
    short["finalize"]["receipts"].pop()
    cases = {}
    for kind in ("receipt", "resource", "provider"):
        for progress in (0, 1, 2):
            name = f"private-{kind}-{progress}"
            issued = list(range(2, 3 + progress))
            owner = issued[-1]
            survivor = owner + 1
            commands = [
                _command("advance", 0, [first]),
                _command("advance", 1, [child]),
                _command("trial", 2, frames[2-progress:2] + [short if kind == "receipt" else next_block],
                         undo=[2, 1][:progress]) | {"failure": kind},
                live("deliver", survivor, owner, next_block),
                _command("detach", survivor + 1, [], undo=[2]),
                _command("advance", survivor + 2, [child]),
                live("deliver", survivor + 3, owner, next_block),
                _command("prepare", survivor + 4, [next_block]),
                live("resume", survivor + 4, owner, next_block),
                _command("prepare", survivor + 5, [next_block]),
                live("resume", survivor + 5, survivor + 5, short),
                live("resume", survivor + 5, survivor + 5, next_block),
            ]
            rows = session(name, "local", init, commands)
            parent = reference.normalized(rows[2]["state"])
            check_capture(rows[3], next_block, parent, issued)
            expected = [(1, "ok", 1, 1), (2, "ok", 2, 1), (2, kind, survivor, progress),
                        (2, "stale", survivor+1, 0), (1, "ok", survivor+2, 0),
                        (2, "ok", survivor+3, 1), (2, "stale", survivor+4, 0),
                        (2, "ok", survivor+4, 0), (2, "stale", survivor+5, 0),
                        (2, "ok", survivor+5, 0), (2, "receipt", survivor+5, 0),
                        (3, "ok", survivor+6, 1)]
            for index, (row, (height, code, gen, done)) in enumerate(zip(rows[1:], expected, strict=True), 1):
                head = 1 if height == 1 else 2 if index < 6 else survivor+3 if height == 2 else gen
                tip = frames[height-1]["finalize"]["receipts"][0]["job"]["blockHash"]
                _row(row, label=f"{name}/{index}", status="ok" if code == "ok" else "refused",
                     generation=gen, height=height, tip=tip, progress=done, code=code, head=head, observe=True)
                if height != 3:
                    require(row["state"] == rows[height]["state"], name + ": abandoned state leaked")
                require(row["pending"] == (gen if index in (8, 10, 11) else None), name + ": wrong retry lifetime")
            require(rows[8]["jobs"] == rows[10]["jobs"] == rows[11]["jobs"] == rows[3]["captured"]["jobs"],
                    name + ": reissued jobs changed")
            cases[name] = {"exposed": issued, "publication": survivor, "reentered": survivor+3, "freshOwner": survivor+5}
    return cases


def _epoch_switches(session, init, frames, tips, forward, boundaries):
    """Use one additional real path. Revisit each activation from its predecessor."""
    requests, expected = [], []
    generation = 0

    def send(op, h, blocks, ids=None):
        nonlocal generation
        observe = h in forward
        requests.append(_command(op, generation, blocks, observe=observe, undo=ids))
        generation += max(1, len(blocks))
        expected.append((h, generation, len(blocks), observe))

    for h in range(1, max(boundaries) + 2):
        send("advance", h, [frames[h - 1]])
        if h - 1 in boundaries:
            send("detach", h - 2, [], [generation, generation - 1])
            send("switch", h, frames[h - 2:h], [])
    rows = session("epochs", "local", init, requests)
    _row(rows[0], label="epochs/genesis", status="initialized", generation=0, height=0,
         tip=tips[0], progress=0, code="ok", head=None, observe=True)
    for row, (h, gen, progress, observe) in zip(rows[1:], expected, strict=True):
        label = f"epoch H{h} generation {gen}"
        _row(row, label=label, status="ok", generation=gen, height=h, tip=tips[h], progress=progress,
             code="ok", head=gen if progress else gen - 3, observe=observe)
        if observe:
            require(reference.normalized(row["state"]) == forward[h], label + ": full cut differs")
    return sorted(boundaries)


def exercise(native, session):
    """Execute or recheck all sessions using ``branch_native.check`` output.

    ``session(name, mode, initialize, commands)`` returns one initialization
    response followed by one response per command. The callback owns transport,
    transcript custody and timeouts. Results explicitly distinguish genuine
    original-byte replay from the supplied-NU8 profile capability control.
    """
    init = _initial(native["initialize"])
    originals = _load(native["original_frames"])
    alternate = _load(native["alternative_frame"])
    invalid = _load(native["invalid_frame"])
    require(len(originals) == 483, "expected H1..H483 original-byte frames")
    tips = {0: init["block"]["hash"]}
    for height, frame in enumerate(originals, 1):
        parsed = read_original(branch_native.frame_raw(frame))
        require(parsed.parent_hash == tips[height - 1], f"H{height}: original parent mismatch")
        tips[height] = parsed.block_hash
    alt = read_original(branch_native.frame_raw(alternate))
    bad = read_original(branch_native.frame_raw(invalid))
    require(alt.parent_hash == bad.parent_hash == tips[477] and
            alt.block_hash == native["alternative_tip"] and tips[478] == native["original_tip"],
            "native custody and original fork disagree")

    boundaries = {init["consensus"]["activations"][name] for name in
                  ("sapling", "heartwood", "canopy", "nu5", "nu6", "nu6_1", "nu6_2", "nu6_3")}
    heights = set(range(476, 484)) | {h + d for h in boundaries for d in (-1, 0, 1)}
    forward = _forward_session(session, "original-forward", init, originals, tips, heights)
    restored = _epoch_switches(session, init, originals, tips, forward, boundaries)
    # Unlike comparing two forward executions, these checks discriminate a
    # shared mistake in the stored/logical seed projection and pool activation.
    seed = init["consensus"]["nu7"]["initialNsmValueBalance"]
    meta = {h: state["snapshot"][0]["state"] for h, state in forward.items()}
    require(not forward[3]["saplingActive"] and forward[4]["saplingActive"], "Sapling activation")
    for h, pool in ((108, "orchard"), (420, "ironwood")):
        require(not forward[h-1]["modern"]["pools"][pool]["active"] and
                forward[h]["modern"]["pools"][pool]["active"], pool + " activation")
    # The pinned pre-NU6 fixture has only a transparent coinbase. Its
    # miner output underclaims the configured 625,000,000 total by one.
    claimed = sum(coin["value"] for _, coin in forward[279]["maps"]["utxos"]
                  if coin["originHeight"] == 279 and coin["coinbase"])
    require(claimed == 625_000_000 - 1, "pre-NU6 underclaim")
    require(meta[279]["deferredValueBalance"] == 0 < meta[280]["deferredValueBalance"], "NU6 deferred funding")
    require(meta[479]["history"]["leafCount"] > 1 and meta[480]["history"]["leafCount"] == 1, "NU7 reset")
    require(seed > 0 and forward[479]["nsmRaw"] == 0 and meta[479]["nsmValueBalance"] == seed and
            forward[480]["nsmRaw"] == meta[480]["nsmValueBalance"] == seed and
            forward[483]["nsmRaw"] > forward[482]["nsmRaw"] > seed, "seed storage or fee credit")
    fork_tips = {h: tips[h] for h in range(478)} | {478: alt.block_hash}
    fork = _forward_session(session, "alternative-forward", init, originals[:477] + [alternate],
                            fork_tips, {477, 478})
    require(forward[477] == fork[477], "fresh original and alternative common ancestors differ")
    cuts = {f"h{h}": state for h, state in forward.items()} | {"alt478": fork[478]}
    schedule = _Schedule(476, tips[476])
    schedule.advance(originals[476], "h477", "advance-common")
    schedule.advance(originals[477], "h478", "advance-original")
    schedule.advance(originals[478], "h479", "advance-second")
    schedule.detach(2, "detach-strict-suffix")
    old = schedule.switch(0, originals[477:479], ["h478", "h479"], "reapply-suffix")
    schedule.switch(2, [alternate], ["alt478"], "replace-suffix")
    schedule.refuse(_command("detach", schedule.generation, [], undo=[old[0]]), "foreign-fork-record", "record")
    schedule.detach(1, "detach-alternative")
    schedule.advance(originals[477], "h478", "reenter-original")
    stale = schedule.prepare(originals[478], "prepare-before-aba")
    schedule.detach(1, "aba-detach")
    schedule.advance(originals[477], "h478", "aba-reapply")
    schedule.prepare(originals[478], "prepare-after-aba")
    schedule.refuse(_command("resume", schedule.generation, [originals[478]], token=stale),
                    "stale-preparation-aba", "stale")
    token = schedule.prepare(originals[478], "prepare-current")
    short = deepcopy(originals[478])
    short["finalize"]["receipts"].pop()
    schedule.retry(short, token)
    schedule.resume(originals[478], token, "h479", "resume-current")
    top = schedule.stack[-1][0]
    schedule.refuse(_command("switch", schedule.generation, [originals[478], invalid], undo=[top]),
                    "invalid-second-block", "prepare", progress=1)
    schedule.refuse(_command("switch", schedule.generation, originals[478:480], undo=[top], budget=1),
                    "resource-after-prefix", "resource", progress=1)
    missing = deepcopy(originals[478])
    require(missing["finalize"]["receipts"], "no receipt to remove")
    missing["finalize"]["receipts"].pop()
    schedule.refuse(_command("switch", schedule.generation, [missing], undo=[top]), "bad-receipt", "receipt")
    late = deepcopy(originals[479])
    late["finalize"]["receipts"].pop()
    owner = schedule.generation + 1
    schedule.refuse(_command("trial", schedule.generation, [originals[478], late], undo=[top]) |
                    {"failure": "receipt"}, "bad-receipt-after-prefix", "receipt", progress=1)
    schedule.refuse(live("deliver", schedule.generation, owner, originals[479]),
                    "abandoned-h480-response", "stale")
    schedule.refuse(_command("switch", schedule.generation, [invalid], undo=[top, schedule.stack[-2][0]]),
                    "invalid-script-sibling", "script")
    foreign = deepcopy(originals[478])
    foreign["finalize"]["receipts"][0]["job"]["profileSha256"] = "00" * 32
    schedule.refuse(_command("switch", schedule.generation, [foreign], undo=[top]), "wrong-profile-receipt", "receipt")
    schedule.refuse(_command("detach", schedule.generation, [], undo=[{"issued": top}]),
                    "reject-imported-record", "record")
    schedule.refuse(_command("advance", stale, [originals[479]]), "stale-write-cas", "stale")
    schedule.refuse(_command("detach", schedule.generation, [], undo=[top, top]), "duplicate-record", "record")
    schedule.refuse(_command("detach", schedule.generation, [], undo=[schedule.stack[-2][0], top]),
                    "reordered-records", "record")
    all_ids = [issued for issued, _ in reversed(schedule.stack)] + [0]
    schedule.refuse(_command("detach", schedule.generation, [], undo=all_ids), "past-genesis", "unavailable")
    require(init["consensus"]["activations"]["nu7"] == 480, "unexpected NU7 activation")
    schedule.advance(originals[479], "h480", "nu7-activation-healthy-after-failures")
    schedule.advance(originals[480], "h481", "nu7-after")
    schedule.detach(2, "restore-activation-predecessor")
    schedule.switch(0, originals[479:481], ["h480", "h481"], "replace-activation")
    # A native binding on a real script-bearing frame. The raw block is
    # unchanged; only the supplied previous-output amount is substituted.
    wrong = deepcopy(originals[481])
    job = next(r["job"] for r in wrong["finalize"]["receipts"] if r["job"]["previousOutputs"])
    job["previousOutputs"][0]["value"] += 1
    token = schedule.prepare(originals[481], "prepare-h482-previous-outputs")
    schedule.refuse(live("resume", schedule.generation, token, wrong), "foreign-previous-output", "receipt")
    token = schedule.prepare(originals[481], "prepare-h482-source")
    schedule.refuse(live("resume", schedule.generation, token, originals[482]), "foreign-source", "stale")
    token = schedule.prepare(originals[481], "prepare-h482-profile")
    wrong = deepcopy(originals[481])
    wrong["finalize"]["receipts"][0]["job"]["profileSha256"] = "00" * 32
    schedule.refuse(live("resume", schedule.generation, token, wrong), "foreign-live-profile", "receipt")
    schedule.advance(originals[481], "h482", "nu7-after-2")
    schedule.advance(originals[482], "h483", "nu7-after-3")
    counts = _exercise_schedule(session, "original-branch", init, originals, tips, cuts, schedule)

    # Altering the activation schedule is an explicitly supplied profile; no
    # genuine main-profile conclusion follows from this capability experiment.
    nu8_init = deepcopy(init)
    nu8_init["consensus"]["activations"]["nu8"] = 482
    supplied_forward = _forward_session(session, "supplied-nu8-forward", nu8_init, originals[:481], tips,
                                        {476, 480, 481})
    supplied_cuts = {f"h{h}": state for h, state in supplied_forward.items()}
    supplied = _Schedule(480, tips[480])
    supplied.refuse(_command("switch", supplied.generation, originals[480:482], undo=[]),
                    "nu8-capability-after-prefix", "capability", progress=1)
    supplied.advance(originals[480], "h481", "supplied-healthy-after-capability")
    counts.update(_exercise_schedule(session, "supplied-nu8-branch", nu8_init, originals, tips,
                                     supplied_cuts, supplied, base=480))
    return {"comparisons": {"scope": "genuine original-byte checked replay plus supplied-NU8 capability",
                             "lifecycle": lifecycle(session, init, originals),
                             "forward_original": len(originals), "forward_alternative": 478,
                             "complete_original_checkpoints": len(heights),
                             "restored_activations": restored,
                             "complete_branch_operations": counts,
                             "supplied_nu8_forward": 481},
            "states": {"original_h477": forward[477], "original_h478": forward[478],
                       "alternative_h477": fork[477], "alternative_h478": fork[478]}}
