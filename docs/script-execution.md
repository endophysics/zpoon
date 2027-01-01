# Historical transparent input execution

Scope: parent-admitted V1 through V6 before NU8. The previous output may have been created under another epoch. This is not relay policy, CSV, SegWit, Taproot, PQ, or authentication of an imported parent.

[Historical policy and authority matrix](historical-script-policy.md) distinguishes raw signing contexts from reached operands. In particular, apply the six-byte restriction below **only to V5/V6**. V1 and effective-V2 use the original word, transformed inputs and outputs, and one SHA256d request per eligible trial. ZIP 143 and ZIP 243 use the executed program, the resolved amount and the current branch; the later ZIP 244/229 rules commit to the spent output's script instead. An attempt can end before any digest is requested.

## Authority and fixed expectations

At protocol/ZIP pin `fe4349d6a619e05226c261a9b2517c86a5fe18bf`, `protocol.tex` §§ `scripts`, `bips`, `sighash`, `txnconsensus` select BIP 16/65/66 from genesis and disable CODESEPARATOR. ZIP 244 S.2a–g and ZIP 229 “Transaction Identifiers, Auth Digests, and Signature Digests” govern messages. ZIP 256 “Additional consensus node implementation conformance fixes” requires input order/alignment and correct P2SH counts; a mined txid is not a cache key for authorizations.

Execution evidence: `crates/offline-native/Cargo.lock` (own workspace), not just root: `zebra-script` 15.0.0 at `534549fe6b4c851b4785515fd03380cbea9e1a23`, `libzcash_script` 0.2.0, `zcash_script` 0.6.0, `zcash_primitives` 0.31.0, `secp256k1` 0.33.1. `historical/nu5_primitives.rs::scripts` checks the job and ordered vector, skips coinbase, then `CachedFfiTransaction::is_valid` selects **P2SH | CHECKLOCKTIMEVERIFY**, raw lock time and the selected sequence. `comparison-interpreter` is off. `get_interpreter` selects `CxxInterpreter::verify_callback`, not the parallel Rust evaluator. Below, C++ means the locked `libzcash_script/depend/zcash/src/script/interpreter.cpp`; inherited operational rules are local to this selection.

| Family | Rule and execution owner | Positive / separating observation |
|---|---|---|
| Framing, constants | C++ `EvalScript`, `script.h`; ≤10000 bytes per phase, ≤520 bytes per push, opcodes above 0x60 cost one (≤201), main + alt ≤1000 after each step. No MINIMALDATA. | `4c0101 51 87` true; `01ab 75 51` true; truncated push after a hash fails **after** its call. `51 00 87` false. |
| Branches | C++ `EvalScript`: decode and charge even while skipped. Always disabled 7e–81, 83–86, 8d–8e, 95–99, ab; VERIF/VERNOTIF (65/66) invalid even inactive. Reserved 50/62/89/8a, RETURN and unknown ba–ff fail only when active. | `00 63 ff 68 51` succeeds, same with ab/65 fails. `00 63 ac 68 51` emits no request but charges a static sigop. |
| Stack, comparison, arithmetic | C++ `CastToBool`, `CScriptNum`, `EvalScript`: sign magnitude little endian, negative zero false, arithmetic inputs ≤4 bytes, result may be wider. | `0180 91` true; adding one to 2147483647 succeeds, reusing the result for arithmetic fails. Alternate stack resets, extra main items allowed. |
| Hash/verify | C++ RIPEMD160, SHA1, SHA256, HASH160, HASH256 over exact pop; VERIFY consumes true and aborts on false. | `00 a8 82 0120 87` true with one SHA256(empty); `00 69 a8` fails with none. |
| Phases | BIP 16 / C++ `VerifyScript`: unlock → lock with preserved main stack; require truth, then for exact `a914…87` require push-only unlock and run the saved top as code over the rest. No SIGPUSHONLY otherwise, no CLEANSTACK. | push `00` as a program and match its hash: outer succeeds, redeem fails. Unlock `51` pushes `01`, a malformed redeem program, not the empty scanner payload. |
| Time | BIP 65 / `CheckLockTime`: nonnegative ≤5-byte top, same side of 500000000, ≤ raw lock time, selected sequence ≠ 0xffffffff, no pop. 61, b0 and b2–b9 are NOPs. | height 1, nonfinal: `51 b1` true, `52 b1` fails. Empty `b2 51` succeeds. Transaction finality stays with admission. |
| Signature | BIP 66 / `CheckSignatureEncoding` before `CallbackTransactionSignatureChecker::CheckSig`: empty permitted, otherwise mandatory short strict DER with suffix. CPubKey syntax 02/03 ×33 or 04/06/07 ×65; no STRICTENC. `pubkey.cpp::Verify` parses the point and scalars and normalizes high S. | Empty or wrong-sized key → false, no digest; malformed nonempty DER → fatal even with NOT. A well-formed off-curve key reaches digest then primitive false. |
| Multiple signatures | C++ `EvalScript` ac–af: top-first keys and signatures; add key count (0–20) to phase cost, require dummy but not NULLDUMMY. Stop when unmatched signatures exceed remaining keys. | `[dummy,s,1,kGood,kBad,2]` bottom first → (s,kBad,false), (s,kGood,true); two signatures with two keys stop on first false. `51 00 00 ae` true. |
| Message | `libzcash_script::sighash_callback` → `zcash_script::HashType::from_bits(_, false)` retains raw suffix → Zebra `calculate_sighash` → `SigHasher::sighash`. ZIP 244/229 use the actual outer script, amount, sequence, and ordered vector; not the supplied executed scriptCode. | `01 02 03 81 82 83` are the only tags; SINGLE requires matching output. An unlock ending with a pushed pubkey does not select its last byte as tag. |

**Discrepancy (supplied-input witness):** after DER and key-shape admission, use a signature with R=S=0 and suffix 04 (or 03 without output), a valid key and `CHECKSIG NOT`. ZIP 244 S.2a requires validation failure. Zebra `zebra-script/src/lib.rs::is_valid` substitutes a random 32-byte value because its C++ callback cannot return failure. The invalid scalars make verification false for any such value and NOT can succeed. Enforce the normative failure at digest demand, before ECDSA. Keep both observations; no attempt to predict a random message or to claim discrepancy-free equivalence. With a permitted target that workaround is not taken.

`libzcash_script` 0.2.0, `depend/zcash/src/script/interpreter.cpp:598–611`
checks `stack.size() < 2` before constructing `CScriptNum` for PICK and ROLL.
A five-byte singleton therefore fails for underflow; the same index above a
selectable item fails for numeric width. Negative and out-of-range indices
fail for underflow. Numeric unary/binary operations and WITHIN likewise
check their respective arities first. Native rejection alone does not
distinguish the categories.

### Required checked observations

| Original occurrence (configured NU7 profile) | Expected observation |
|---|---|
| H426 #2, V6 input 0, injected receipt | A false result alone reaches Script failure. Changing its 32-byte message, whether the result says true or false, reaches message disagreement instead. No installation; retry the healthy block. |
| H478 sibling on H477, #2 V5 and #3 V6 | Each spends three earlier outputs of V4 #1. Input 0 commits the resolved outer P2SH script, executes a stack-selected signature in the redeem program, and consumes a false then true multisignature trial. Inputs 1 and 2 verify. The complete checked block installs. |
| H478 siblings with a wrong signature at input 1, separately for V5 and V6 | Native rejection precedes the VM. Isolate the VM with one explicitly synthetic redundant Script receipt, retaining real primitive answers. Stop at input 1 without evaluating input 2. Both refusals preserve H477 for the healthy retry. |

## What the checked route establishes

`VM.execute_iff` relates the suspended interpreter to the instruction and phase rules for the entire trace, including failures. Progress is by bytes consumed and, in multisignature search, remaining keys. Stack and number operations use shared equations. Phase entry resets the alternate stack, control stack, position and operation count. The main stack crosses phases; P2SH uses the saved post-unlock stack, not a parser payload. Each hash, attempted check and actual verification carries the phase, program, byte position and invocation ordinal. A continuation can consume a false result and still succeed.

`ScriptExecution.accepted_history` selects an ordinary input of an admitted transaction in a checked mixed observation. It links the original wire occurrence to history-derived ordered outputs, including earlier-in-block origins. `AcceptedInput.instruction` locates a trial in unlock, lock or the saved redeem program. `AcceptedInput.trial` determines its version-specific message and primitive result. `InputSource.complete` gives the converse for the two pure input checks on an original view, not for foreign providers or whole blocks. `retained_history` uses the prefix at the retained edge; `concrete_input` specializes the locally computed BLAKE route. See `examples/downstream/ScriptExecution.lean`.

Both mixed finishes check replay and signing messages before installing the new trees and history. The staged driver obtains the message before calling ECDSA. Replay consumes SHA256d signing hashes separately from stack hashes; it rejects a mismatched site, preimage, digest, or unused reply. ZIP batches are checked at their own coordinates. Echo, order, exhaustion and digest checks do not prove the truth of mathematically well-formed primitive replies. Hash interpretations, secp256k1 parsing and ECDSA verification remain assumptions, as do staged exchange contracts for other domains. The driver distinguishes malformed replies and provider failures from Script failure. Limits on framing (40 MiB), batches (1024), primitive inputs and coordinates are operational, not new Script rules.

`LocalScript.produce` instead executes the original resolved input sequence,
including empty workloads and reached failed signature trials. The selected
era and alias policy determine the signing bytes. Each input's exact staged
requests, signing work and P2SH additions are tied to the same job; the
block total includes the header's legacy count. A refusal is not repaired by
supplying a native success. This is a shared producer, not a replacement for the NU8 startup provider.

The comparison path still requires the redundant native receipt and independent static sigops limit. The older historical worker protocol alone does **not** establish VM evaluation. No claim here authenticates a chain, proves a cryptographic implementation, verifies synthetic shielded material, or admits NU8/PQ scripts.

The `script-vm` gate also compares frozen historical cases, the actual ordered primitive requests and separate plain and instrumented Zebra observations for V4 in NU5 through NU6.3. The separate `historical_script_zcashd.py` observer uses a pinned 2.0.7 checkout in `ZPOON_ZCASHD_SOURCES` and a prepared legacy SDK in `ZPOON_ZCASHD_DEPS` (Darwin build). The same Python reference selects cases for both observers. It shares ZIP parsers, component encoders and VM rules with existing qualification helpers; the pre-Overwinter transformation is independent of the Lean writer and C++ serializer. `historical_script_history_runner.py` and `historical_script_history_later.py` cover configured histories, not public-chain replay.

In `--script-history` qualification the probe also calls the pure `finish`
on the same preparation and checked receipts as `finishM`. It consumes the
staged compression calls in plan order, rejecting missing, extra or inconsistent
answers for the same note-tree message. This supplies a finite interpretation,
not independent Sinsemilla truth. Successful finishes must agree on receipts
and the paged state snapshot. Script refusals must agree before any note or
history rounds. Separate isolated builds remove each caller; the unmodified
proof must lose the corresponding successful-check fact.

The caller controls also run one unchanged Lean witness against three
independently compiled modules: baseline, pure call removed, staged call
removed. A compatibility-protocol prefix supplies H425. Exact H426 bytes,
native receipt coverage, static sigops and the rest of completion stay fixed.
Both standalone Script checks must accept the observed verification and
report `falseTop` at transaction 2, input 0 when its result alone is flipped.
The baseline retains H425 on that fault. Only the altered finisher may
publish the H426 tip and history root. Its healthy companion must still
succeed. The reader checks the actual transcripts and the staged note and
history rounds, not just the proof diagnostics.

This is a local finisher distinction, **not** an accepted block at the worker
or network boundary. In particular the staged mutant leaves its Script signing
batches unused. The actor has a separate exhaustion check. A missing witness,
timeout, build error or unrelated refusal cannot earn behavioral credit.

## Reproduction

Use the pinned toolchains and prepared Linux inputs. `script-vm` is separate from `script-sigops`. The bounded command builds its required binaries and runs both gates:

```sh
python3 -B tools/zpoon.py config check
python3 -B tools/zpoon.py docs --check
python3 -B tools/zpoon.py contract diff
python3 -B tools/zpoon.py check
python3 -B tools/zpoon.py verify --suite bounded --inputs "$INPUTS" --run-dir "$RUN"
```

With those builds available, run the focused gate into a fresh output directory (`NATIVE` is the release binary directory). Export outside the checkout. Supply the printed manifest digest independently to the reader; use a trusted checkout of the same tools and an external copy of pinned Zebra. No archived code is run.

```sh
python3 -B tools/qualification.py --root "$PWD" --output "$OUT" script-vm \
  --inputs "$INPUTS" --native-dir "$NATIVE" --sha-backend "$NATIVE/sha256-batch" \
  --blake-backend "$NATIVE/blake2b256-batch"
python3 -B tools/script_vm_capsule.py export "$OUT" "$ARCHIVE"
python3 -B tools/script_vm_capsule.py unpack "$ARCHIVE" "$ISSUED" --manifest-sha256 "$DIGEST"
python3 -B tools/script_vm_capsule.py verify --issued-root "$ISSUED" \
  --manifest-sha256 "$DIGEST" --vendor vendor/zebra
```

H300/H414/H482 supply indexed V5 spends; H425/H426 supply V6. The H478 siblings are a local extension, not members of that index. They reuse the H477 prefix, original H478 coinbase and configured fixture key, with independent transaction and commitment constructors and mined nonce/solution tails. The same native header and completion checks apply to the healthy sibling. The invalid siblings each have an early genuine native refusal and a separate isolated checker run: one redundant Script receipt is synthetic, never fed to the worker. Plain C++ checks verdicts; isolated instrumentation observes the actual native calls. The reader rejects replacing a modern occurrence with H396 or an isolated VM refusal with the H300 native refusal.

`failed_outcome` selects the failed input under the original wire and granular interpretation assumptions. `failed_prefix_message` covers every reached verification, including false trials. Structural rejections can abandon all retained batches. Message disagreement stops at the offending request; Script failure consumes the entire reached prefix. No subsequent input is needed. The injected H426 controls and isolated no-verification consumers are not genuine candidate verdicts.

`script_execution_examples` in `examples/downstream` takes `history/script-history.stdout.jsonl`, `history/original-300-1-0.json` and `history/original-425-1-0.json` under `$OUT`. It selects each accepted transaction 1, input 0, event 2, checks the original P2PKH execution and digest, and emits the full verification. `Downstream.ScriptExecution.selected_history` derives source success, the actual event and `FaithfulTransparentRequest` from accepted history and a demand computed from the source program and HASH160 alone. The executable supplies concrete observations, not a proof of native cryptography.

Transfer the entire exported archive, not a filtered artifacts directory. Pin its SHA-256 separately from the manifest digest. The detached reader compares the external Zebra tree with `requirements/vendor-zebra.json`: revision `534549fe6b4c851b4785515fd03380cbea9e1a23`, 1642 files, content SHA-256 `54298fbdcc7923954d28ff78a3d29dfbd85c8b365d090d7c5285997c5490b44c`. Verification checks retained observations, not a fresh execution.
