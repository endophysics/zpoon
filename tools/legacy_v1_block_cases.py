"""Independently authored all-V1 block-envelope fixtures for component comparison."""
from __future__ import annotations

from copy import deepcopy
import hashlib

import legacy_v1_cases as v1


GENESIS_HEADER_SIZE = 1487
GENESIS_COUNT_SPAN = [1487, 1488]
GENESIS_TRANSACTION_SPANS = [[1488, 1692]]
GENESIS_HEADER_SOLUTION = bytes.fromhex(
    "000a889f00854b8665cd555f4656f68179d31ccadc1b1f7fb0952726313b16941da348284d67add4686121d4e3d930160c1348d8191c25f12b267a6a9c131b50"
    "31cbf8af1f79c9d513076a216ec87ed045fa966e01214ed83ca02dc1797270a454720d3206ac7d931a0a680c5c5e099057592570ca9bdf6058343958b31901fc"
    "e1a15a4f38fd347750912e14004c73dfe588b903b6c03166582eeaf30529b14072a7b3079e3a684601b9b3024054201f7440b0ee9eb1a7120ff43f713735494a"
    "a27b1f8bab60d7f398bca14f6abb2adbf29b04099121438a7974b078a11635b594e9170f1086140b4173822dd697894483e1c6b4e8b8dcd5cb12ca4903bc61e1"
    "08871d4d915a9093c18ac9b02b6716ce1013ca2c1174e319c1a570215bc9ab5f7564765f7be20524dc3fdf8aa356fd94d445e05ab165ad8bb4a0db096c097618"
    "c81098f91443c719416d39837af6de85015dca0de89462b1d8386758b2cf8a99e00953b308032ae44c35e05eb71842922eb69797f68813b59caf266cb6c21356"
    "9ae3280505421a7e3a0a37fdf8e2ea354fc5422816655394a9454bac542a9298f176e211020d63dee6852c40de02267e2fc9d5e1ff2ad9309506f02a1a71a050"
    "1b16d0d36f70cdfd8de78116c0c506ee0b8ddfdeb561acadf31746b5a9dd32c21930884397fb1682164cb565cc14e089d66635a32618f7eb05fe05082b8a3fae"
    "620571660a6b89886eac53dec109d7cbb6930ca698a168f301a950be152da1be2b9e07516995e20baceebecb5579d7cdbc16d09f3a50cb3c7dffe33f26686d4f"
    "f3f8946ee6475e98cf7b3cf9062b6966e838f865ff3de5fb064a37a21da7bb8dfd2501a29e184f207caaba364f36f2329a77515dcb710e29ffbf73e2bbd773fa"
    "b1f9a6b005567affff605c132e4e4dd69f36bd201005458cfbd2c658701eb2a700251cefd886b1e674ae816d3f719bac64be649c172ba27a4fd55947d95d53ba"
    "4cbc73de97b8af5ed4840b659370c556e7376457f51e5ebb66018849923db82c1c9a819f173cccdb8f3324b239609a300018d0fb094adf5bd7cbb3834c69e6d0"
    "b3798065c525b20f040e965e1a161af78ff7561cd874f5f1b75aa0bc77f720589e1b810f831eac5073e6dd46d00a2793f70f7427f0f798f2f53a67e615e65d35"
    "6e66fe40609a958a05edb4c175bcc383ea0530e67ddbe479a898943c6e3074c6fcc252d6014de3a3d292b03f0d88d312fe221be7be7e3c59d07fa0f2f4029e36"
    "4f1f355c5d01fa53770d0cd76d82bf7e60f6903bc1beb772e6fde4a70be51d9c7e03c8d6d8dfb361a234ba47c470fe630820bbd920715621b9fbedb49fcee165"
    "ead0875e6c2b1af16f50b5d6140cc981122fcbcf7c5a4e3772b3661b628e08380abc545957e59f634705b1bbde2f0b4e055a5ec5676d859be77e20962b645e05"
    "1a880fddb0180b4555789e1f9344a436a84dc5579e2553f1e5fb0a599c137be36cabbed0319831fea3fddf94ddc7971e4bcf02cdc93294a9aab3e3b13e3b0582"
    "35b4f4ec06ba4ceaa49d675b4ba80716f3bc6976b1fbf9c8bf1f3e3a4dc1cd83ef9cf816667fb94f1e923ff63fef072e6a19321e4812f96cb0ffa864da50ad74"
    "deb76917a336f31dce03ed5f0303aad5e6a83634f9fcc371096f8288b8f02ddded5ff1bb9d49331e4a84dbe1543164438fde9ad71dab024779dcdde0b6602b5a"
    "e0a6265c14b94edd83b37403f4b78fcd2ed555b596402c28ee81d87a909c4e8722b30c71ecdd861b05f61f8b1231795c76adba2fdefa451b283a5d527955b9f3"
    "de1b9828e7b2e74123dd47062ddcc09b05e7fa13cb2212a6fdbc65d7e852cec463ec6fd929f5b8483cf3052113b13dac91b69f49d1b7d1aec01c4a68e41ce157"
)

SECOND_V1_BYTES = bytes.fromhex(
    "01000000 01 "
    "00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff 44332211 02 51ae 78563412 "
    "02 0100000000000000 01 51 0807060504030201 05 6a03010203 44332211"
)
SECOND_V1_TXID = "79f2400ddcfd53448429ee0988b5fb8d69f21ba155db527da706ba4b701eb7e2"
SECOND_V1_INPUTS = [{
    "prevHash": "ffeeddccbbaa99887766554433221100ffeeddccbbaa99887766554433221100",
    "index": 0x11223344, "sequence": 0x12345678, "scriptSig": "51ae",
}]
SECOND_V1_OUTPUTS = [
    {"value": 1, "scriptPubKey": "51"},
    {"value": 0x0102030405060708, "scriptPubKey": "6a03010203"},
]
SECOND_V1_INPUT_SPANS = [[42, 44]]
SECOND_V1_OUTPUT_SPANS = [[58, 59], [68, 73]]
SECOND_V1_LOCK = 0x11223344


def _sha256d_display(data: bytes) -> str:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()[::-1].hex()


def _display(raw: bytes) -> str:
    return raw[::-1].hex()


def _header(*, raw_version: int, hash_: str, parent: bytes, merkle: bytes, commitment: bytes,
            time: int, n_bits: int, nonce: bytes, solution: bytes) -> dict:
    raw = (raw_version.to_bytes(4, "little") + parent + merkle + commitment
           + time.to_bytes(4, "little") + n_bits.to_bytes(4, "little") + nonce
           + _compact_size(len(solution)) + solution)
    assert len(parent) == len(merkle) == len(commitment) == len(nonce) == 32
    assert _sha256d_display(raw) == hash_
    return {
        "rawVersion": raw_version, "hash": hash_, "parentHash": _display(parent),
        "merkleRoot": _display(merkle), "commitment": _display(commitment), "time": time,
        "nBits": n_bits, "nonce": nonce.hex(), "solution": solution.hex(),
        "rawSize": len(raw), "rawHex": raw.hex(),
    }


def _compact_size(value: int) -> bytes:
    if value < 253:
        return bytes([value])
    if value <= 0xffff:
        return b"\xfd" + value.to_bytes(2, "little")
    if value <= 0xffffffff:
        return b"\xfe" + value.to_bytes(4, "little")
    return b"\xff" + value.to_bytes(8, "little")


GENESIS_HEADER = _header(
    raw_version=4, hash_="00040fe8ec8471911baa1db1266ea15dd06b4a8a5c453883c000b031973dce08",
    parent=bytes(32), merkle=bytes.fromhex(v1.GENESIS_TXID)[::-1], commitment=bytes(32),
    time=1477641360, n_bits=520617983,
    nonce=bytes.fromhex("5712000000000000000000000000000000000000000000000000000000000000"),
    solution=GENESIS_HEADER_SOLUTION,
)

SYNTHETIC_HEADER = _header(
    raw_version=0xfffffff9, hash_="5a5f1561729053986cf37bb87dfe3f4e3e58dd9452055bfaa4212637f2394563",
    parent=bytes(range(0x00, 0x20)), merkle=bytes(range(0x20, 0x40)),
    commitment=bytes(range(0x40, 0x60)), time=0xdec0adde, n_bits=0x1f00ffff,
    nonce=bytes(range(0xa0, 0xc0)), solution=bytes(range(0xc0, 0xe4)),
)
SYNTHETIC_RAW = (bytes.fromhex(SYNTHETIC_HEADER["rawHex"]) + b"\x02"
                 + v1.ASYMMETRIC_BYTES + SECOND_V1_BYTES)
SYNTHETIC_RAW_SHA256 = "ee1ffbb2394cd943df884abce6b99a8083c5dcf77b0197881fc0b9b6075c1907"
assert len(SYNTHETIC_RAW) == 379 and hashlib.sha256(SYNTHETIC_RAW).hexdigest() == SYNTHETIC_RAW_SHA256
assert len(SECOND_V1_BYTES) == 77 and _sha256d_display(SECOND_V1_BYTES) == SECOND_V1_TXID


def _block(header: dict, raw_sha256: str, raw_size: int, transactions: list[dict]) -> dict:
    return {
        "rawSha256": raw_sha256, "hash": header["hash"], "parentHash": header["parentHash"],
        "version": header["rawVersion"] if header["rawVersion"] < 0x80000000 else header["rawVersion"] - 0x100000000,
        "time": header["time"], "nBits": header["nBits"], "merkleRoot": header["merkleRoot"],
        "commitment": header["commitment"], "rawSize": raw_size, "transactions": transactions,
    }


def original(raw: bytes) -> dict:
    assert len(raw) == 1692 and raw[:GENESIS_HEADER_SIZE].hex() == GENESIS_HEADER["rawHex"]
    assert raw[GENESIS_COUNT_SPAN[0]:GENESIS_COUNT_SPAN[1]] == b"\x01"
    assert hashlib.sha256(raw).hexdigest() == v1.GENESIS_BLOCK_SHA
    transaction = v1.projection(v1.GENESIS_TXID, 204, 0, v1.GENESIS_INPUTS, v1.GENESIS_OUTPUTS)
    return {
        "label": "original-v1-block-framing", "raw": raw,
        "expected": {"header": GENESIS_HEADER,
                     "block": _block(GENESIS_HEADER, v1.GENESIS_BLOCK_SHA, 1692, [transaction])},
        "spans": {"block": [0, 1692], "header": [0, GENESIS_HEADER_SIZE],
                  "count": GENESIS_COUNT_SPAN, "transactions": GENESIS_TRANSACTION_SPANS,
                  "inputs": v1.GENESIS_INPUT_SPANS, "outputs": v1.GENESIS_OUTPUT_SPANS},
        "parameterization": {"n": 200, "k": 9, "solutionBytes": 1344},
    }


def synthetic() -> dict:
    first = v1.projection(v1.ASYMMETRIC_TXID, 124, v1.ASYMMETRIC_LOCK,
                          v1.ASYMMETRIC_INPUTS, v1.ASYMMETRIC_OUTPUTS)
    second = v1.projection(SECOND_V1_TXID, 77, SECOND_V1_LOCK, SECOND_V1_INPUTS, SECOND_V1_OUTPUTS)
    return {
        "label": "asymmetric-multi-v1-block-framing", "raw": SYNTHETIC_RAW,
        "expected": {"header": SYNTHETIC_HEADER,
                     "block": _block(SYNTHETIC_HEADER, SYNTHETIC_RAW_SHA256, len(SYNTHETIC_RAW), [first, second])},
        "spans": {"block": [0, 379], "header": [0, 177], "count": [177, 178],
                  "transactions": [[178, 302], [302, 379]],
                  "inputs": [[220, 223], [264, 268], [344, 346]],
                  "outputs": [[282, 285], [294, 298], [360, 361], [370, 375]]},
        "parameterization": {"n": 48, "k": 5, "solutionBytes": 36},
    }


def mismatches(record: dict) -> list[dict]:
    result = []

    def changed(label: str, path: list, value) -> None:
        candidate = deepcopy(record)
        target = candidate
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        assert candidate != record
        result.append({"field": label, "record": candidate})

    changed("header-raw-version", ["header", "rawVersion"], record["header"]["rawVersion"] ^ 1)
    changed("header-nonce", ["header", "nonce"], "00" * 32)
    changed("block-size", ["block", "rawSize"], record["block"]["rawSize"] + 1)
    changed("block-fingerprint", ["block", "rawSha256"], "00" * 32)
    changed("header-id", ["block", "hash"], "00" * 32)
    changed("transaction-order", ["block", "transactions"], list(reversed(record["block"]["transactions"])))
    changed("transaction-size", ["block", "transactions", 1, "rawSize"], record["block"]["transactions"][1]["rawSize"] + 1)
    changed("transaction-id", ["block", "transactions", 1, "hash"], "00" * 32)
    return result
