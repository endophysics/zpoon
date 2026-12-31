# Historical transparent signing policy

Scope: consensus block inputs, not relay flags or a wallet API. The pre-Overwinter transformation below is recovered from the pinned Zcash implementation, **not** from a completed ZIP 76. The protocol's statement about ignoring undefined bits governs mode selection; it does not license clearing bits in the signed word. The independent cases are fixed in `tests/historical_script_cases.json`.

| Original grammar | Deployment selected for the candidate | Digest for a reached trial | Missing matching SINGLE output |
|---|---|---|---|
| unflagged 1 | Sprout | transformed V1, SHA256d | false candidate, no hash or ECDSA |
| unflagged 2–0x7fffffff | Sprout | transformed effective V2, SHA256d, actual word | same |
| flagged 3 / 03c48270 | Overwinter | ZIP 143, amount and current branch | zero outputs **component**, still verify |
| flagged 4 / 892f2085 | Sapling, Blossom, Heartwood, Canopy, NU5, NU6, NU6.1, NU6.2, NU6.3 | ZIP 243, amount and current branch | same as V3 |
| flagged 5 / 26a7270a, flagged 6 / d884b698 | V5 from NU5, V6 from NU6.3, both retained at NU7 | existing ZIP 244/229 previous-output commitments, encoded branch must match | existing VM refusal; only 01/02/03/81/82/83 admitted |

Use `Upgrades.Historical.formatFor`, `branchId` and `Transaction.Historical.Format.acceptsVersion` on prepared deployments. Zero is not admitted. No aliases migrate into the flagged formats. NU7 retires V4. The experimental V7 ALL-operand restriction is not a historical rule.

## Reading historical qualification evidence

Run `python3 -B tools/historical_script_review.py ARCHIVE MANIFEST_SHA256` from an independently trusted checkout with the pinned Zebra tree and external fixtures installed. `--retained-only` explicitly skips source and contract authentication, original upstream vector regeneration and the standalone modern component gate. It checks the supplied inventory, recomputes historical results, and replays recorded evidence. Neither mode executes the archived producers or checks Lean proofs anew.

`tests/historical_script_candidates.json` fixes the configured V1–V4 sibling identities. The honest negative stops at native completion. The separate isolation run changes only the failed whole-Script comparator receipt, not any ECDSA answer. It must reach `falseTop` at transaction 2, input 1 after input 0 succeeds, without reaching input 2. Transcript challenges are not truthful native runs. Both the mixed and retained actors must preserve their complete parent and accept the healthy sibling. The local ZIP runs compute BLAKE locally; SHA and ECDSA remain interpreted.

## Block flags and evaluation

zcashd [2.0.7](https://github.com/zcash/zcash/tree/0512e9eb00f97172346e0fac854625d59771e4f7/src) `main.cpp:2653`, [4.1.1](https://github.com/zcash/zcash/tree/6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d/src) `main.cpp:2837`, and [Zebra](https://github.com/ZcashFoundation/zebra/blob/534549fe6b4c851b4785515fd03380cbea9e1a23/zebra-script/src/lib.rs#L177-L272) use P2SH and CHECKLOCKTIMEVERIFY. Not MINIMALDATA, STRICTENC, LOW_S, NULLDUMMY or CLEANSTACK. `crates/historical-native/eras/legacy_script_job.hpp` and `modern_era_adapter.cpp:311` call VerifyScript; the later `nu5_primitives.rs::scripts` uses Zebra. Use zcashd for the earlier deployed domains and Zebra for the modern overlap, not Zebra as a V1–3 oracle.

* `script/interpreter.cpp` (2.0.7 lines 246–957, 1305–1411; corresponding 4.1.1 definitions): evaluate unlock then lock, fresh alt stack and opcode count, require truth; exact P2SH also requires push-only unlock, restores the saved unlock stack, pops and executes its final item as redeem, requires truth again. No recursive P2SH. Through each phase check 10,000 script bytes, instruction decoding, 520 element bytes, 201 operations above OP_16 (plus active multisig keys), disabled instructions, then activity, and 1,000 combined stack entries. Disabled string/bitwise/arithmetic ops and CODESEPARATOR fail even when inactive. VERIF/VERNOTIF enter control dispatch even when inactive; ordinary reserved/invalid opcodes fail only when reached. Pushed bytes are data. Numeric operands use up to four bytes; CLTV peeks a nonnegative at-most-five-byte operand, checks type across 500,000,000, value ≤ transaction lock time and sequence ≠ 0xffffffff.
* `CheckSignatureEncoding`, `TransactionSignatureChecker::CheckSig`, `pubkey.h:57–87`, `pubkey.cpp:23–36`: a reached nonempty signature must be strict DER including one trailing type byte, before key syntax. Empty or bad-length/prefix key gives false. Prefixes 2/3 (33), 4/6/7 (65) proceed to digest; point/scalar admission and high-S normalization belong to verification. Count attempted candidates even when they request no primitive. MULTISIG validates counts (≤20 keys), charges keys, requires and consumes an unconstrained extra item, tests top first, advances a key on false and both on true, stops when impossible. VERIFY forms fail on false; ordinary false can be consumed by later instructions. This is not static sigop cost.
* At CHECKSIG and CHECKMULTISIG the caller passes the **entire executing script** (`interpreter.cpp:838,896`; 4.1.1:840,898). No FindAndDelete or separator splitting, even in the raw serializer. Thus a redeem script, not its outer hash program, is scriptCode for pre-V5. Never infer the tag from the unlock suffix.

## Digest boundaries

`CTransactionSignatureSerializer`, `SignatureHash`, `CheckSig` (2.0.7 `script/interpreter.cpp:967–1056,1151–1303`, 4.1.1:969–1058,1153–1305), `primitives/transaction.h:439–443,613–620,722`: preserve the little-endian 32-bit type, zero-extended from an unsigned byte **only** at authorization. Mask 0x1f selects NONE=2, SINGLE=3, otherwise ALL; bit 0x80 selects ANYONECANPAY. A non-sentinel out-of-range index throws. NOT_AN_INPUT is a distinct raw target, never a spend. For pre-Overwinter it normally signs JoinSplits with ALL, all scripts blank. Do not invoke ACP on a sentinel (serializer would index by it). SINGLE without an output throws before pre-Overwinter serialization; the checker catches `logic_error` and returns false, not a uint256 constant or a mandatory Script error.

* SHA256d signs LE32 original version, CompactSize counted inputs (ACP keeps only the selected ordinal), each original outpoint, CompactSize scriptCode for the selected input or empty for others, original sequence except zero other sequences for NONE/SINGLE. Counted outputs are all, none, or through the original SINGLE ordinal with earlier slots encoded as −1 and empty script. Then LE32 lock time; effective V2 adds counted original JoinSplits and, if nonempty, their public key and **64 zero bytes** replacing joinSplitSig. Append LE32 type. No amount or branch.
* ZIP 143/243 use the original header/group, conditional components and branch-personalized BLAKE2b-256; a transparent target adds original outpoint, sized scriptCode, LE64 resolved amount and sequence. A no-input target omits this tail. Missing SINGLE leaves hashOutputs zero. ZIP 243 retains its Sapling components. No new proof/signature verification follows from including shielded bytes.
* Locked `libzcash_script` 0.2.0 `interpreter.cpp:833–895,967–994` passes the whole program and suffix to Zebra. Its V4 `sighash_v4_raw` takes raw bits through `zebra-chain/src/primitives/zcash_primitives.rs:444–523` to `zcash_primitives` 0.31.0 `sighash_v4.rs:189–270`. For V5+ invalid modes/missing SINGLE the Zebra callback substitutes a random digest rather than propagating failure; do not identify that workaround with the VM's explicit failure, or extend it to V4. A callback failure is not an authoritative negative ECDSA result.

## Native transport limits

The historical Script worker counts LF within each 40 MiB frame and
accepts at most 1,024 requests per batch. A reply echoes each raw request
plus its result. The caller budgets both directions before rendering.
The ordinary BLAKE path splits batches in order. A **single** larger-than-16-MiB
ZIP-244 preimage (for example, resolved scripts from many earlier outputs)
uses consecutive 1 MiB pieces under one personalized BLAKE state. Only the
last reply carries the digest. The provider checks identity and offset;
a missing, refused or mismatched piece is a transport or provider failure,
not a failed signature or an invitation to fall back to another verifier.
The local hash route does not serialize these messages. A block-size bound
alone would not justify a bound on the aggregate of resolved scripts.
