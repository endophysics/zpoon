"""Static structural fixtures for the independent mixed-block reference.

Synthetic records intentionally establish parser/tree structure only. The one
native-eligible source is kept separate and names its pinned Zebra vector; no
synthetic fixture is labelled as native or contextual admission evidence.
"""
from __future__ import annotations

import hashlib
from pathlib import Path
from typing import Any

Json = dict[str, Any]
V3_WORD, V3_GROUP = 0x80000003, 0x03C48270
V4_WORD, V4_GROUP = 0x80000004, 0x892F2085
V5_WORD, V5_GROUP, V6_WORD, V6_GROUP = 0x80000005, 0x26A7270A, 0x80000006, 0xD884B698
PREFIX_BYTES = b"mixed-reference:\0"  # 17 nonzero backing-buffer bytes.
PARENT_OLD = "00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff"
PARENT_NEW = "ffeeddccbbaa99887766554433221100ffeeddccbbaa99887766554433221100"

CASE_IDS = (
    "mixed-count-0-empty", "mixed-count-1-v1", "mixed-count-1-v6", "mixed-count-2-pre-v5",
    "mixed-unflagged-v6-effective-v2", "mixed-count-3-pre-v5", "mixed-duplicate-not-tail",
    "mixed-count-5-all-formats", "mixed-count-8-repeated-v5", "mixed-v5-v6", "mixed-legacy-v5-v6",
    "mixed-v6-nonempty-pools", "mixed-count-8-repeated-v6", "mixed-offset-exact", "mixed-v6-offset-exact",
    "mixed-trailing-refusal", "mixed-late-malformed-refusal", "mixed-v6-indexed-positive",
    "mixed-v6-malformed-refusal", "mixed-v6-late-malformed-refusal", "mixed-v6-unknown-group-refusal",
    "mixed-v5-dto-refusal", "mixed-v6-orchard-dto-refusal", "mixed-v6-ironwood-dto-refusal",
    "mixed-output-ordinal-refusal", "mixed-auth-only-change-before", "mixed-auth-only-change-after",
    "mixed-v6-auth-only-change-before", "mixed-v6-auth-only-change-after",
    "mixed-parent-context-old", "mixed-parent-context-new",
    "mixed-nested-noncanonical-compact", "mixed-fingerprint-leading-zero",
)
JOB_BY_ID = {identifier: index + 1 for index, identifier in enumerate(CASE_IDS)}
BOUNDARIES = {
    "counts": [0, 1, 2, 3, 4, 5, 8], "offset": len(PREFIX_BYTES), "maxPaddedLeaves": 262144,
    "rawLimit": 2000000, "formats": ["v1", "effective-v2", "v3", "v4", "v5"],
    "v6Formats": ["v1", "effective-v2", "v3", "v4", "v5", "v6"],
    "v6Widths": {"saplingSpend": 96, "saplingOutput": 756, "action": 820, "signature": 64},
}
EXPECTED_ANCHORS = {
    "mixed-count-1-v1": ("62f3d907de8b06c06c96f2c35edadf9fd08eaf1e3f64994e86b0bec367ff4c76", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "257cbd7bcf77cfa018eb2dc069f7a878a8ed66b256c36089fc4edeb5b6f9d176", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", None),
    "mixed-count-2-pre-v5": ("a7293e921934fb36553fe84db9318e22f36e429354f1394f87e9c896f99aa921", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "d98e229d9661a028f5b8a156dd3534c2d1a1c8e2daead1ab7b5f71b8afc6fb46", "ad52724e37f52c500d815c47e0abd56a5caa0e0910a8feb4dfc8ed9deba4040e", None),
    "mixed-count-3-pre-v5": ("9a64a6c2b39499dc1a75871471c3d5e20fa9f1ed6a120faa152789d556081b66", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "7ade0acac4e9876c3fb803ac870081b54abc37523ec56c8bb81bd8cac8ae3191", "d4ac15b68ab2a886d18bb2e155bb5e2f8135201ca391a3ea03c61eb833c14fff", None),
    "mixed-duplicate-not-tail": ("b38f42a25279b871b52959db041ea201edbd711a3c7844380c8bfdef707ad9ad", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "e522dcba515f32eca039d81516417cc1b5f2f637f45e10bf23585c84e413e9ec", "d4ac15b68ab2a886d18bb2e155bb5e2f8135201ca391a3ea03c61eb833c14fff", None),
    "mixed-count-5-all-formats": ("637bcce3e5731c5625a774db648552406df0bd4ac76a7040b2005771b0f72d4b", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "194054a14ceb656192a18ac2d9c3a35fa924b5725d1eb4c9bd8f8d010e3114d0", "b3f45e9c2a3f78df19373eef9896f21d1afaff1db1ab841e27421326dc8091cc", None),
    "mixed-count-8-repeated-v5": ("e0552c958c16be7562801f0846e4678d34e342323ccffea57b7d545a179e79db", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "04bf5369c81e7069daabdc7b064c3650a05e4473c4345f2b3d65c7ebf8cf0191", "939813a18686a6f70506f3c7fdb8dc162eb4d3f3c8002f4fb1200baaf56f1726", None),
    "mixed-offset-exact": ("637bcce3e5731c5625a774db648552406df0bd4ac76a7040b2005771b0f72d4b", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "194054a14ceb656192a18ac2d9c3a35fa924b5725d1eb4c9bd8f8d010e3114d0", "b3f45e9c2a3f78df19373eef9896f21d1afaff1db1ab841e27421326dc8091cc", None),
    "mixed-auth-only-change-before": ("1a270a256b7168185fcd38fba9af2d51b9db57df9d7e9e07b1e270441166fc2c", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "33b063dd4467eaaf4ac9b4744c2b06db34d79604b5d6dd09fed26673e9834264", "674f562b22f83f2c1b8f281bd7d99d0d9b2a1e85fc5c178440544681417a4d17", None),
    "mixed-auth-only-change-after": ("222fc48492dd1cf80548b2c31753ed4201118b819987b345212362028831a15c", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "33b063dd4467eaaf4ac9b4744c2b06db34d79604b5d6dd09fed26673e9834264", "d90ddb20d1b9fa234da6ac6161344aad9e969736a7b67ac68b86afe427449e88", None),
    "mixed-parent-context-old": ("637bcce3e5731c5625a774db648552406df0bd4ac76a7040b2005771b0f72d4b", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "194054a14ceb656192a18ac2d9c3a35fa924b5725d1eb4c9bd8f8d010e3114d0", "b3f45e9c2a3f78df19373eef9896f21d1afaff1db1ab841e27421326dc8091cc", "79e6c8ab618ea0071adb40d4ba53cf9614ec378d2c0bf546cfc39b26fa778e1c"),
    "mixed-parent-context-new": ("637bcce3e5731c5625a774db648552406df0bd4ac76a7040b2005771b0f72d4b", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "194054a14ceb656192a18ac2d9c3a35fa924b5725d1eb4c9bd8f8d010e3114d0", "b3f45e9c2a3f78df19373eef9896f21d1afaff1db1ab841e27421326dc8091cc", "837de9d92249422567407b38f1f7251ad1bd24f912526b22cb18d5f39d6ca67f"),
    "mixed-fingerprint-leading-zero": ("00e524313b148391941eccf3097e389ef00f5486e0782fa586c63858ebc50170", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "a3a70d7c6ceeb99cf578ecd2ca15c09deaea57be459afdf9a15ded5c9b543de2", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", None),
    "mixed-count-1-v6": ("bc9f27e19d84450068388bfaa8a3946ed0101d3317038658e29058b3736f649a", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "08cbfcd122510a3569a17628f27ac077ccc414be96e0ca6637f15480a28eb166", "2b5439f8f878befdbe577ad4ea5d8f1b604a388c5373c3cce6d981705fe44ba6", None),
    "mixed-unflagged-v6-effective-v2": ("1a7d7afffb47ab377fb54736ea4de2a32ad269b0db2d5c87c483514f3654cdd9", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "f52ac3bd38a787fecf966a95ff942b6115f54758a72a9b6f6e45950a58391f3f", "ad52724e37f52c500d815c47e0abd56a5caa0e0910a8feb4dfc8ed9deba4040e", None),
    "mixed-v5-v6": ("1348d3ef5b8d5b3ffc8aabf7389659e16e8ca6f6382e50692a8c117b8b643535", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "8341f8dfd678912df230328335d4006328c1efc00cc0a5c2eef9afb18d63ad6f", "030f096db00eda705f9cca226705907a8a6a4c25426862df6a5484860cbd84fa", None),
    "mixed-legacy-v5-v6": ("b41741106d6e50f31b14bb188bc66afb87294912fa25bd2a311cae7369028985", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "1a1aaceff02cf08b1aacc7a11355ae25d5c30cc0007fd9beaeadb5788ed50e6e", "128c1d213d3a1397c3d7bda23a2d86e0ddb97e148804565734b65645f1d0628a", None),
    "mixed-v6-nonempty-pools": ("7a35d4fa4ed6a135a2fec4ced061c2daab4a3d9d8e8b2ee37bbadb1ceefa20db", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "e4aca0250a1035d1b3ad4b5ebb7f8782b227e2f0ddfbb89187b489afc5b83f51", "499f399d005aaf21986764c99c43046af644bafc9e248374ea8a9639436b797b", None),
    "mixed-count-8-repeated-v6": ("a89804a5135e6a3a6148e590b79e84aec9971c93270ad41d24d16dfa0e4fa684", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "92319296562d7253d39daeeb0099b083fc726d2d45e35318031a6d019c4853bd", "10ac3467b8a3a4eee85c2ceadcbeb26bcabafdbf0e985ff3f207bad12d398249", None),
    "mixed-v6-offset-exact": ("b41741106d6e50f31b14bb188bc66afb87294912fa25bd2a311cae7369028985", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "1a1aaceff02cf08b1aacc7a11355ae25d5c30cc0007fd9beaeadb5788ed50e6e", "128c1d213d3a1397c3d7bda23a2d86e0ddb97e148804565734b65645f1d0628a", None),
    "mixed-v6-indexed-positive": ("f2858f008284b9b310124b34f37dbab4ab832efb2c71e9930cb86f38fbadd73c", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "40b1c482057d1b1e7d2e73ed436c3a0f426c69467b017e58601d48a16d15d5da", "5c66cc96eb5f2bcb363afc4e11fef8954189c31b96541edf85e01a975aad05ec", None),
    "mixed-v6-auth-only-change-before": ("79d04a543d1540c02c980b5e2d69de08db09835bf5aba69719aed6059dd43a2a", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "481f6fb1b95b4eef4257cbc4a30ec54f0cb912ce1d1dea34aac775f6a1f6dcf3", "40cde4d29267298d858d0aae517022c93fe2a1699b39c1f3bfe93ba0e4dc1f69", None),
    "mixed-v6-auth-only-change-after": ("efef67dfb77ff55bb0986cdcaccfa6b277148e75a354c1c1a2dc035f348e51e5", "a28ec1a9c2552699d385b7e973710dfff043eba33acef82ee078c83686eb36d2", "481f6fb1b95b4eef4257cbc4a30ec54f0cb912ce1d1dea34aac775f6a1f6dcf3", "365f224a321f420457a44c909853c78efb814db7e2f5034c6251133e37d6939f", None),
}

NEGATIVE_WITNESSES = {
    "mixed-late-malformed-refusal": {
        "kind": "source", "code": "truncated", "ordinal": 1,
        "headerSpan": [0, 144], "countSpan": [144, 145], "count": 2,
        "validOccurrences": [{"ordinal": 0, "format": "v1", "span": [145, 155]}],
        "failure": {"format": "v5", "envelope": {"versionWord": V5_WORD, "groupId": V5_GROUP},
                    "field": "consensusBranchId", "offset": 163, "available": 2, "required": 4},
    },
    "mixed-v6-malformed-refusal": {
        "kind": "source", "code": "truncated", "ordinal": 1,
        "headerSpan": [0, 144], "countSpan": [144, 145], "count": 2,
        "validOccurrences": [{"ordinal": 0, "format": "v1", "span": [145, 155]}],
        "failure": {"format": "v6", "envelope": {"versionWord": V6_WORD, "groupId": V6_GROUP},
                    "field": "consensusBranchId", "offset": 163, "available": 2, "required": 4},
    },
    "mixed-v6-late-malformed-refusal": {
        "kind": "source", "code": "truncated", "ordinal": 2,
        "headerSpan": [0, 144], "countSpan": [144, 145], "count": 3,
        "validOccurrences": [{"ordinal": 0, "format": "v5", "span": [145, 1163]},
                             {"ordinal": 1, "format": "v6", "span": [1163, 4635]}],
        "failure": {"format": "v6", "envelope": {"versionWord": V6_WORD, "groupId": V6_GROUP},
                    "field": "consensusBranchId", "offset": 4643, "available": 2, "required": 4},
    },
    "mixed-v6-unknown-group-refusal": {
        "kind": "source", "code": "unsupported-version", "ordinal": 1,
        "headerSpan": [0, 144], "countSpan": [144, 145], "count": 2,
        "validOccurrences": [{"ordinal": 0, "format": "v1", "span": [145, 155]}],
        "failure": {"format": "v6", "envelope": {"versionWord": V6_WORD, "groupId": V6_GROUP + 1},
                    "field": "transaction", "offset": 155},
    },
    "mixed-v5-dto-refusal": {
        "kind": "dto", "code": "orchard-flags", "ordinal": 1,
        "headerSpan": [0, 144], "countSpan": [144, 145], "count": 2,
        "validOccurrences": [{"ordinal": 0, "format": "v1", "span": [145, 155]}],
        "failure": {"format": "v5", "envelope": {"versionWord": V5_WORD, "groupId": V5_GROUP},
                    "field": "orchardFlags", "offset": 1000, "raw": "80"},
    },
    "mixed-v6-orchard-dto-refusal": {
        "kind": "dto", "code": "orchard-flags", "ordinal": 2,
        "headerSpan": [0, 144], "countSpan": [144, 145], "count": 3,
        "validOccurrences": [{"ordinal": 0, "format": "v5", "span": [145, 1163]},
                             {"ordinal": 1, "format": "v6", "span": [1163, 4635]}],
        "failure": {"format": "v6", "envelope": {"versionWord": V6_WORD, "groupId": V6_GROUP},
                    "field": "orchardFlags", "offset": 6941, "raw": "08"},
    },
    "mixed-v6-ironwood-dto-refusal": {
        "kind": "dto", "code": "ironwood-flags", "ordinal": 2,
        "headerSpan": [0, 144], "countSpan": [144, 145], "count": 3,
        "validOccurrences": [{"ordinal": 0, "format": "v5", "span": [145, 1163]},
                             {"ordinal": 1, "format": "v6", "span": [1163, 4635]}],
        "failure": {"format": "v6", "envelope": {"versionWord": V6_WORD, "groupId": V6_GROUP},
                    "field": "ironwoodFlags", "offset": 7933, "raw": "08"},
    },
    "mixed-nested-noncanonical-compact": {
        "kind": "source", "code": "noncanonical-compact", "ordinal": 0,
        "headerSpan": [0, 144], "countSpan": [144, 145], "count": 1, "validOccurrences": [],
        "failure": {"format": "v1", "field": "transparentInputCount", "offset": 149, "raw": "fd0000"},
    },
}
NEGATIVE_RAW_SHA256 = {
    "mixed-late-malformed-refusal": "c2df998491942e8c7d85d28d7622313a30319df900476b7d407d95944211a049",
    "mixed-v6-malformed-refusal": "f0b465ab0d50823a1483294071097478c8e6c42ed9dfd365efef15963287e24e",
    "mixed-v6-late-malformed-refusal": "10778a36ec207df6c995886fbce98e0d8ff9de0838e9b58e067b5f911a09cb03",
    "mixed-v6-unknown-group-refusal": "0e4c9bf622ade0b707508c9855d6001602703e12bd96939d2263f1f8aaf9bb97",
    "mixed-v5-dto-refusal": "526bc90a4ebc4b3fd6d9d50dcfe7881d6904bb1ed33c15bce5ee0a4cf452292c",
    "mixed-v6-orchard-dto-refusal": "d28f2642b7f8f96f811db6d2191f18eed68ddd4582f45d57cc66cff05f44a61f",
    "mixed-v6-ironwood-dto-refusal": "bab1878eb7acc6b856fb44d9469549e6c8a38d91ab951c5db1977b0539cb04ef",
    "mixed-nested-noncanonical-compact": "ec780ca184475ea432755bc65e901e0d35f623652b732d0e7c08e8b8c8267fcc",
}
NONCANONICAL_COMPACT_BLOCK = bytes.fromhex(
    "04000000000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
    "202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f"
    "404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f"
    "4433221188776655000102030405060708090a0b0c0d0e0f101112131415161718"
    "191a1b1c1d1e1f03a1b2c30101000000fd00000000000000")
LEADING_ZERO_FINGERPRINT_BLOCK = bytes.fromhex(
    "04000000000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
    "202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f"
    "404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f"
    "4433221188776655000102030405060708090a0b0c0d0e0f101112131415161718"
    "191a1b1c1d1e1f03a1b2c30101000000000091000000")


def _compact(value: int) -> bytes:
    if value < 253:
        return bytes((value,))
    if value <= 0xffff:
        return b"\xfd" + value.to_bytes(2, "little")
    if value <= 0xffffffff:
        return b"\xfe" + value.to_bytes(4, "little")
    return b"\xff" + value.to_bytes(8, "little")


def _header() -> bytes:
    fixed = (int.to_bytes(4, 4, "little", signed=True) + bytes(range(32)) + bytes(range(32, 64)) + bytes(range(64, 96))
             + (0x11223344).to_bytes(4, "little") + (0x55667788).to_bytes(4, "little") + bytes(range(32)))
    assert len(fixed) == 140
    return fixed + _compact(3) + b"\xa1\xb2\xc3"


def _block(transactions: list[bytes]) -> bytes:
    return _header() + _compact(len(transactions)) + b"".join(transactions)


def _v1(lock: int) -> bytes:
    return (1).to_bytes(4, "little") + b"\0\0" + lock.to_bytes(4, "little")


def _effective_v2(raw_word: int, lock: int) -> bytes:
    assert raw_word >= 2 and raw_word < 1 << 31
    return raw_word.to_bytes(4, "little") + b"\0\0" + lock.to_bytes(4, "little") + b"\0"


def _v3(lock: int, expiry: int) -> bytes:
    return (V3_WORD.to_bytes(4, "little") + V3_GROUP.to_bytes(4, "little") + b"\0\0" + lock.to_bytes(4, "little")
            + expiry.to_bytes(4, "little") + b"\0")


def _v4(lock: int, expiry: int) -> bytes:
    return (V4_WORD.to_bytes(4, "little") + V4_GROUP.to_bytes(4, "little") + b"\0\0" + lock.to_bytes(4, "little")
            + expiry.to_bytes(4, "little") + (0).to_bytes(8, "little", signed=True) + b"\0\0\0")


def _orchard_action(effect_tag: int, authorization_tag: int, flags: int) -> bytes:
    effect = bytes((effect_tag + index) & 0xff for index in range(820))
    proof = bytes((effect_tag ^ 0x5a, effect_tag ^ 0xa5, effect_tag))
    signature = bytes((authorization_tag + index) & 0xff for index in range(64))
    binding = bytes((authorization_tag ^ 0x55 ^ index) & 0xff for index in range(64))
    return (V5_WORD.to_bytes(4, "little") + V5_GROUP.to_bytes(4, "little") + (0xc2d6d0b4).to_bytes(4, "little")
            + (0x01020304 + effect_tag).to_bytes(4, "little") + (0x0a0b0c0d + effect_tag).to_bytes(4, "little")
            + b"\0\0\0\0" + b"\x01" + effect + bytes((flags,)) + (-7).to_bytes(8, "little", signed=True)
            + bytes((effect_tag ^ 0x33,)) * 32 + _compact(len(proof)) + proof + signature + binding)


def _v5_empty(tag: int) -> bytes:
    return (V5_WORD.to_bytes(4, "little") + V5_GROUP.to_bytes(4, "little") + (0xc2d6d0b4).to_bytes(4, "little")
            + (0x11121314 + tag).to_bytes(4, "little") + (0x21222324 + tag).to_bytes(4, "little") + b"\0\0\0\0\0")



def _marker(tag: int, width: int) -> bytes:
    return bytes((tag + offset) & 0xff for offset in range(width))


def _v6_input(tag: int) -> bytes:
    return (_marker(tag, 32) + (0x10203040 + tag).to_bytes(4, "little") + _compact(3)
            + _marker(tag + 0x20, 3) + (0x50607080 + tag).to_bytes(4, "little"))


def _v6_output(tag: int) -> bytes:
    return (1000 + tag).to_bytes(8, "little", signed=True) + _compact(4) + _marker(tag + 0x30, 4)


def _v6_action(tag: int) -> bytes:
    return _marker(tag, 820)


def _v6_component(actions: list[bytes], *, tag: int, flags: int = 0, balance: int = 0, proof: bytes = b"") -> bytes:
    if not actions:
        return b"\0"
    if not 0 <= flags < 256 or any(len(action) != 820 for action in actions):
        raise ValueError("V6 component fixture fields differ")
    return (_compact(len(actions)) + b"".join(actions) + bytes((flags,)) + balance.to_bytes(8, "little", signed=True)
            + _marker(tag + 1, 32) + _compact(len(proof)) + proof
            + b"".join(_marker(tag + 0x40 + index, 64) for index in range(len(actions)))
            + _marker(tag + 0x80, 64))


def _v6(*, tag: int = 0x30, complete: bool = False, orchard_flags: int = 0, orchard_proof: bytes = b"",
        ironwood_flags: int = 0, ironwood_proof: bytes = b"", branch: int = 0x374617E3,
        lock: int = 25, expiry: int = 0x01020304) -> bytes:
    inputs = [_v6_input(tag)] if complete else []
    outputs = [_v6_output(tag + 1)] if complete else []
    spends = [_marker(tag + 2, 96)] if complete else []
    sapling_outputs = [_marker(tag + 3, 756)] if complete else []
    orchard_actions = [_v6_action(tag + 4)] if complete else []
    ironwood_actions = [_v6_action(tag + 0x44)] if complete else []
    if not all(0 <= value <= 0xffffffff for value in (branch, lock, expiry)):
        raise ValueError("V6 header fixture field differs")
    raw = (V6_WORD.to_bytes(4, "little") + V6_GROUP.to_bytes(4, "little") + branch.to_bytes(4, "little")
           + lock.to_bytes(4, "little") + expiry.to_bytes(4, "little")
           + _compact(len(inputs)) + b"".join(inputs) + _compact(len(outputs)) + b"".join(outputs)
           + _compact(len(spends)) + b"".join(spends) + _compact(len(sapling_outputs)) + b"".join(sapling_outputs))
    if spends or sapling_outputs:
        raw += ((-13).to_bytes(8, "little", signed=True) + _marker(tag + 5, 32)
                + _marker(tag + 6, 192) + _marker(tag + 7, 64) + _marker(tag + 8, 192)
                + _marker(tag + 9, 64))
    return raw + _v6_component(orchard_actions, tag=tag + 0x80, flags=orchard_flags,
                               balance=-7, proof=orchard_proof) + _v6_component(
                                   ironwood_actions, tag=tag + 0xc0, flags=ironwood_flags,
                                   balance=11, proof=ironwood_proof)

def _request(identifier: str, raw: bytes, parent: str | None = None, *, offset: bool = False,
             backing_suffix: bytes = b"") -> Json:
    start = len(PREFIX_BYTES) if offset else 0
    source = (PREFIX_BYTES if offset else b"") + raw + backing_suffix
    return {"id": identifier, "job": JOB_BY_ID.get(identifier, 1000), "sourceHex": source.hex(), "start": start,
            "limit": start + len(raw), "parentHistoryRoot": parent}


def _case(identifier: str, raw: bytes, formats: list[str], *, parent: str | None = None, offset: bool = False,
          backing_suffix: bytes = b"", failure: Json | None = None, semantic: Json | None = None) -> Json:
    return {"id": identifier, "request": _request(identifier, raw, parent, offset=offset, backing_suffix=backing_suffix),
            "expected": {"formats": formats, "count": len(formats), "exact": failure is None,
                         "native": {"expectation": "inapplicable", "reason": "synthetic structural fixture"},
                         "failure": failure, "semantic": semantic or {}},
            "rawSha256": hashlib.sha256(raw).hexdigest()}


def _negative_failure(identifier: str, runtime: list[object]) -> Json:
    witness = NEGATIVE_WITNESSES[identifier]
    return {"reference": [witness["kind"], witness["code"]], "runtime": runtime, "prehash": True,
            "ordinal": witness["ordinal"], "witness": witness}


def cases() -> list[Json]:
    v1, effective, v3, v4 = _v1(1), _effective_v2(5, 2), _v3(3, 4), _v4(5, 6)
    v5a, v5b, repeated = _v5_empty(7), _orchard_action(8, 9, 3), _v5_empty(7)
    v6_empty = _v6()
    v6a = _v6(tag=0x30, complete=True, orchard_flags=3, orchard_proof=b"\xaa\xbb\xcc",
              ironwood_flags=7, ironwood_proof=b"\x11\x22")
    v6b = _v6(tag=0x50, complete=True, orchard_flags=1, orchard_proof=b"\xdd",
              ironwood_flags=4, ironwood_proof=b"\x33\x44\x55\x66")
    v6_bad_orchard = _v6(tag=0x50, complete=True, orchard_flags=8, orchard_proof=b"\xdd",
                          ironwood_flags=4, ironwood_proof=b"\x33\x44\x55\x66")
    v6_bad_ironwood = _v6(tag=0x50, complete=True, orchard_flags=1, orchard_proof=b"\xdd",
                           ironwood_flags=8, ironwood_proof=b"\x33\x44\x55\x66")
    v6_auth_before = _v6(tag=0x70, complete=True, orchard_flags=3, orchard_proof=b"\xa5",
                          ironwood_flags=7, ironwood_proof=b"\x5a")
    v6_auth_after = _v6(tag=0x70, complete=True, orchard_flags=3, orchard_proof=b"\xa5\xb6\xc7\xd8",
                         ironwood_flags=7, ironwood_proof=b"\x5a")
    all_formats = _block([v1, effective, v3, v4, v5b])
    legacy_v5_v6 = _block([v1, v5b, v6a, v6b])
    auth_before, auth_after = _block([v1, _orchard_action(19, 20, 3)]), _block([v1, _orchard_action(19, 21, 3)])
    malformed = (_header() + _compact(2) + v1 + V5_WORD.to_bytes(4, "little")
                 + V5_GROUP.to_bytes(4, "little") + b"\0\0")
    malformed_v6 = _block([v1, v6_empty[:8] + b"\xa5\x5a"])
    late_malformed_v6 = _header() + _compact(3) + v5b + v6a + v6_empty[:8] + b"\xa5\x5a"
    # Keep the complete neighboring V6 body so the declared two transactions
    # fit the common minimum and the selector itself is reached.
    unknown_v6_group = _block([v1, v6_empty[:4] + (V6_GROUP + 1).to_bytes(4, "little") + v6_empty[8:]])
    rows = [
        _case("mixed-count-0-empty", _block([]), [], failure={"reference": ["authorization", "empty-leaves"], "runtime": ["authorization", "empty-leaves"], "prehash": True}),
        _case("mixed-count-1-v1", _block([v1]), ["v1"], semantic={"preV5Leaf": "ff" * 32, "singletonAuthorization": True}),
        _case("mixed-count-1-v6", _block([v6a]), ["v6"], semantic={
            "v6Complete": True, "nonemptyPools": ["orchard", "ironwood"],
            "poolFlags": {"orchard": 3, "ironwood": 7}, "poolActionCounts": {"orchard": 1, "ironwood": 1}}),
        _case("mixed-count-2-pre-v5", _block([v1, effective]), ["v1", "effective-v2"], semantic={"effectiveV2RawWord": 5, "preV5Only": True}),
        _case("mixed-unflagged-v6-effective-v2", _block([v1, _effective_v2(6, 2)]), ["v1", "effective-v2"],
              semantic={"effectiveV2RawWord": 6, "notFlaggedV6": True}),
        _case("mixed-count-3-pre-v5", _block([v1, effective, v3]), ["v1", "effective-v2", "v3"], semantic={"effectiveV2RawWord": 5, "partiallyPadded": True}),
        _case("mixed-duplicate-not-tail", _block([v1, v1, effective]), ["v1", "v1", "effective-v2"],
              semantic={"duplicateTxids": True, "legacyTailMutated": False, "equalRealSibling": [0, 1]}),
        _case("mixed-count-5-all-formats", all_formats, ["v1", "effective-v2", "v3", "v4", "v5"], semantic={"allFormats": True, "v5HasOrchardBundle": True, "effectiveV2RawWord": 5, "partiallyAndFullyPadded": True}),
        _case("mixed-count-8-repeated-v5", _block([v1, effective, v3, v4, v5a, v5b, repeated, _v5_empty(10)]), ["v1", "effective-v2", "v3", "v4", "v5", "v5", "v5", "v5"], semantic={"powerOfTwoNoPadding": True, "repeatedEqualOccurrence": [4, 6], "distinctV5Payloads": [5, 7]}),
        _case("mixed-v5-v6", _block([v5b, v6a]), ["v5", "v6"],
              semantic={"modernFormats": ["v5", "v6"], "v6Ordinal": 1}),
        _case("mixed-legacy-v5-v6", legacy_v5_v6, ["v1", "v5", "v6", "v6"],
              semantic={"v6Ordinals": [2, 3], "distinctV6Payloads": [2, 3], "lateGoodV6": 3}),
        _case("mixed-v6-nonempty-pools", _block([v1, v6a, v6b]), ["v1", "v6", "v6"], semantic={
            "oddTransactionParity": True, "authorizationPadding": 1, "distinctPoolDTOs": [1, 2],
            "nonemptyPools": ["orchard", "ironwood"]}),
        _case("mixed-count-8-repeated-v6", _block([v1, _effective_v2(6, 2), v3, v4, v5a, v6a, v6a, v6b]), ["v1", "effective-v2", "v3", "v4", "v5", "v6", "v6", "v6"], semantic={"powerOfTwoNoPadding": True, "effectiveV2RawWord": 6, "repeatedEqualOccurrence": [5, 6], "distinctV6Payloads": [5, 7], "v6Ordinals": [5, 6, 7]}),
        _case("mixed-offset-exact", all_formats, ["v1", "effective-v2", "v3", "v4", "v5"], offset=True,
              backing_suffix=b"\xde\xad", semantic={"start": len(PREFIX_BYTES), "exact": True, "backingTrailingBytes": 2}),
        _case("mixed-v6-offset-exact", legacy_v5_v6, ["v1", "v5", "v6", "v6"], offset=True,
              backing_suffix=b"\xde\xad", semantic={"start": len(PREFIX_BYTES), "exact": True,
                                                     "backingTrailingBytes": 2, "distinctV6Payloads": [2, 3]}),
        _case("mixed-trailing-refusal", _block([v1]) + b"\xa5", ["v1"], failure={"reference": ["source", "trailing-bytes"], "runtime": ["projection", "wire"]}),
        _case("mixed-late-malformed-refusal", malformed, ["v1", "v5"], failure=_negative_failure("mixed-late-malformed-refusal", ["projection", "wire"])),
        _case("mixed-v6-indexed-positive", _block([v1, v6_empty]), ["v1", "v6"],
              semantic={"replacedCapabilityRefusal": True, "v6Ordinal": 1}),
        _case("mixed-v6-malformed-refusal", malformed_v6, ["v1", "v6"],
              failure=_negative_failure("mixed-v6-malformed-refusal", ["projection", "wire"])),
        _case("mixed-v6-late-malformed-refusal", late_malformed_v6, ["v5", "v6", "v6"],
              failure=_negative_failure("mixed-v6-late-malformed-refusal", ["projection", "wire"])),
        _case("mixed-v6-unknown-group-refusal", unknown_v6_group, ["v1", "v6"],
              failure=_negative_failure("mixed-v6-unknown-group-refusal", ["projection", "wire"])),
        _case("mixed-v5-dto-refusal", _block([v1, _orchard_action(30, 31, 0x80)]), ["v1", "v5"],
              failure=_negative_failure("mixed-v5-dto-refusal", ["projection", "v5Admission", 1])),
        _case("mixed-v6-orchard-dto-refusal", _block([v5b, v6a, v6_bad_orchard]), ["v5", "v6", "v6"],
              failure=_negative_failure("mixed-v6-orchard-dto-refusal", ["projection", "v6Admission", 2])),
        _case("mixed-v6-ironwood-dto-refusal", _block([v5b, v6a, v6_bad_ironwood]), ["v5", "v6", "v6"],
              failure=_negative_failure("mixed-v6-ironwood-dto-refusal", ["projection", "v6Admission", 2])),
        {"id": "mixed-output-ordinal-refusal", "modelOnly": True,
         "expected": {"runtime": ["projection", "outputOrdinalRange", 0],
                      "reason": "u32 output ordinal cannot be materialized in bounded fixture memory"}},
        _case("mixed-auth-only-change-before", auth_before, ["v1", "v5"], semantic={"pair": "mixed-auth-only-change-after", "authorizationOnly": True, "effectTag": 19, "authorizationTag": 20}),
        _case("mixed-auth-only-change-after", auth_after, ["v1", "v5"], semantic={"pair": "mixed-auth-only-change-before", "authorizationOnly": True, "effectTag": 19, "authorizationTag": 21}),
        _case("mixed-v6-auth-only-change-before", _block([v6_auth_before, v6_empty]), ["v6", "v6"],
              semantic={"pair": "mixed-v6-auth-only-change-after", "authorizationOnly": True,
                        "changedPool": "orchard", "proofLength": 1, "laterOrdinal": 1}),
        _case("mixed-v6-auth-only-change-after", _block([v6_auth_after, v6_empty]), ["v6", "v6"],
              semantic={"pair": "mixed-v6-auth-only-change-before", "authorizationOnly": True,
                        "changedPool": "orchard", "proofLength": 4, "laterOrdinal": 1}),
        _case("mixed-parent-context-old", all_formats, ["v1", "effective-v2", "v3", "v4", "v5"], parent=PARENT_OLD, semantic={"pair": "mixed-parent-context-new", "parentRole": "old"}),
        _case("mixed-parent-context-new", all_formats, ["v1", "effective-v2", "v3", "v4", "v5"], parent=PARENT_NEW, semantic={"pair": "mixed-parent-context-old", "parentRole": "new"}),
        _case("mixed-nested-noncanonical-compact", NONCANONICAL_COMPACT_BLOCK, ["v1"],
              failure=_negative_failure("mixed-nested-noncanonical-compact", ["projection", "wire"])),
        _case("mixed-fingerprint-leading-zero", LEADING_ZERO_FINGERPRINT_BLOCK, ["v1"],
              semantic={"leadingZeroFingerprint": True, "nonpalindromicRawBytes": True,
                        "nonpalindromicRoleOutputs": True}),
    ]
    for row in rows:
        anchor = EXPECTED_ANCHORS.get(row["id"])
        if anchor is not None:
            row["expected"]["anchors"] = dict(zip(("rawSha256", "headerHash", "transactionRoot", "authorizationRoot", "combinedCommitment"), anchor, strict=True))
    return rows

def requests() -> list[Json]:
    """The strict wire requests in the exact required fixture order."""
    return [row["request"] for row in cases() if "request" in row]


def native_overlap_cases(root: Path) -> list[Json]:
    """Pinned public V5 vector, eligible only for native projection/root comparison."""
    path = root / "vendor/zebra/zebra-test/src/vectors/block-test-1-842-421.txt"
    text = path.read_text(encoding="utf-8")
    if hashlib.sha256(text.encode()).hexdigest() != "b17a74ab48373f511dec578ff474bfaf227c7b55a9afe91ad9c40595e7fb5ea4":
        raise ValueError("pinned Zebra 842421 text identity differs")
    raw = bytes.fromhex(text)
    if hashlib.sha256(raw).hexdigest() != "d0a3527c87773aaaa061320e5eb9ced29966cd1649e0eb0dce0b5365c41c70d1":
        raise ValueError("pinned Zebra 842421 raw identity differs")
    return [{"id": "mixed-native-zebra-test-842421", "request": _request("mixed-native-zebra-test-842421", raw),
             "expected": {"formats": ["v5", "v5"], "count": 2, "exact": True,
                          "native": {"expectation": "eligible", "pin": "534549fe6b4c851b4785515fd03380cbea9e1a23", "scope": "projection and roots only; not contextual admission"}},
             "rawSha256": hashlib.sha256(raw).hexdigest()}]


def validate_cases(rows: list[Json]) -> dict[str, Json]:
    """Individually check fixture semantics and return independent negative witnesses."""
    by_id = {row["id"]: row for row in rows}
    if tuple(row["id"] for row in rows) != CASE_IDS or len(by_id) != len(rows):
        raise ValueError("mixed fixture identity set/order differs")
    observed_counts = {row["expected"].get("count") for row in rows if "count" in row["expected"]}
    if observed_counts != set(BOUNDARIES["counts"]):
        raise ValueError("mixed structural count boundaries differ")
    all_formats = by_id["mixed-count-5-all-formats"]["expected"]
    if all_formats["formats"] != BOUNDARIES["formats"] or all_formats["semantic"].get("effectiveV2RawWord") != 5:
        raise ValueError("all-format/effective-V2 fixture changed")
    eight = by_id["mixed-count-8-repeated-v5"]["expected"]["semantic"]
    if eight.get("repeatedEqualOccurrence") != [4, 6] or eight.get("distinctV5Payloads") != [5, 7]:
        raise ValueError("V5 occurrence association controls changed")
    duplicate = by_id["mixed-duplicate-not-tail"]["expected"]["semantic"]
    if duplicate != {"duplicateTxids": True, "legacyTailMutated": False, "equalRealSibling": [0, 1]}:
        raise ValueError("non-tail duplicate authority fixture changed")
    singleton = by_id["mixed-count-1-v6"]["expected"]["semantic"]
    if singleton.get("nonemptyPools") != ["orchard", "ironwood"] or singleton.get("poolFlags") != {
            "orchard": 3, "ironwood": 7}:
        raise ValueError("singleton V6 pool coverage changed")
    v6_mix = by_id["mixed-v5-v6"]["expected"]
    legacy_v6 = by_id["mixed-legacy-v5-v6"]["expected"]
    if v6_mix["formats"] != ["v5", "v6"] or legacy_v6["formats"] != ["v1", "v5", "v6", "v6"]:
        raise ValueError("mixed V5/V6 structural formats changed")
    padded = by_id["mixed-v6-nonempty-pools"]["expected"]["semantic"]
    if padded != {"oddTransactionParity": True, "authorizationPadding": 1, "distinctPoolDTOs": [1, 2],
                  "nonemptyPools": ["orchard", "ironwood"]}:
        raise ValueError("V6 odd-parity pool fixture changed")
    repeated_v6 = by_id["mixed-count-8-repeated-v6"]["expected"]["semantic"]
    if (repeated_v6.get("effectiveV2RawWord"), repeated_v6.get("repeatedEqualOccurrence"),
            repeated_v6.get("distinctV6Payloads")) != (6, [5, 6], [5, 7]):
        raise ValueError("V6 occurrence association controls changed")
    v6_offset = by_id["mixed-v6-offset-exact"]["expected"]
    if v6_offset["formats"] != ["v1", "v5", "v6", "v6"] or v6_offset["semantic"].get(
            "distinctV6Payloads") != [2, 3]:
        raise ValueError("offset V6 source fixture changed")
    before, after = by_id["mixed-auth-only-change-before"], by_id["mixed-auth-only-change-after"]
    if before["expected"]["semantic"].get("effectTag") != after["expected"]["semantic"].get("effectTag") or before["request"]["sourceHex"] == after["request"]["sourceHex"]:
        raise ValueError("authorization-only fixture is not a distinct same-effect pair")
    v6_before, v6_after = by_id["mixed-v6-auth-only-change-before"], by_id["mixed-v6-auth-only-change-after"]
    if (v6_before["expected"]["semantic"].get("proofLength"), v6_after["expected"]["semantic"].get("proofLength"),
            v6_before["expected"]["semantic"].get("changedPool"), v6_before["request"]["sourceHex"] == v6_after["request"]["sourceHex"]) != (
            1, 4, "orchard", False):
        raise ValueError("V6 authorization-only fixture is not a shifted proof pair")
    old, new = by_id["mixed-parent-context-old"], by_id["mixed-parent-context-new"]
    if old["request"]["sourceHex"] != new["request"]["sourceHex"] or old["request"]["parentHistoryRoot"] == new["request"]["parentHistoryRoot"]:
        raise ValueError("parent-context fixture does not preserve candidate/change parent")
    if set(NEGATIVE_WITNESSES) != {
        "mixed-late-malformed-refusal", "mixed-v6-malformed-refusal", "mixed-v6-late-malformed-refusal",
        "mixed-v6-unknown-group-refusal", "mixed-v5-dto-refusal", "mixed-v6-orchard-dto-refusal",
        "mixed-v6-ironwood-dto-refusal", "mixed-nested-noncanonical-compact",
    }:
        raise ValueError("reviewed negative witness inventory differs")
    witnesses = {identifier: validate_negative_case(by_id[identifier]) for identifier in NEGATIVE_WITNESSES}
    leading = by_id["mixed-fingerprint-leading-zero"]
    if (leading["expected"]["anchors"]["rawSha256"][:2] != "00"
            or leading["expected"]["anchors"]["headerHash"] == leading["expected"]["anchors"]["rawSha256"]):
        raise ValueError("leading-zero raw fingerprint fixture changed")
    return witnesses


def validate_negative_case(case: Json) -> Json:
    """Bind a reviewed executable negative to its independent failure witness."""
    identifier = case.get("id")
    if identifier not in NEGATIVE_WITNESSES:
        raise ValueError("not a reviewed mixed negative")
    request = case.get("request")
    if not isinstance(request, dict):
        raise ValueError(f"{identifier}: request is absent")
    try:
        source = bytes.fromhex(request["sourceHex"])
        start, limit = request["start"], request["limit"]
    except (KeyError, TypeError, ValueError) as error:
        raise ValueError(f"{identifier}: source request is malformed") from error
    if type(start) is not int or type(limit) is not int or not 0 <= start <= limit <= len(source):
        raise ValueError(f"{identifier}: source interval is malformed")
    expected_hash, expected = NEGATIVE_RAW_SHA256[identifier], NEGATIVE_WITNESSES[identifier]
    import mixed_block_reference as reference
    try:
        observed = reference.refusal_witness(request)
    except (ValueError, reference.ReferenceError) as error:
        raise ValueError(f"{identifier}: original bytes do not refuse at the reviewed occurrence") from error
    if (observed["headerSpan"] != expected["headerSpan"] or observed["countSpan"] != expected["countSpan"]
            or observed["count"] != expected["count"]):
        raise ValueError(f"{identifier}: header/count framing differs")
    if observed["validOccurrences"] != expected["validOccurrences"]:
        raise ValueError(f"{identifier}: valid prefix differs")
    if observed["ordinal"] != expected["ordinal"]:
        raise ValueError(f"{identifier}: failing ordinal differs")
    if (observed["kind"], observed["code"], observed["failure"]) != (
            expected["kind"], expected["code"], expected["failure"]):
        raise ValueError(f"{identifier}: failed field or classification differs")
    if hashlib.sha256(source[start:limit]).hexdigest() != expected_hash:
        raise ValueError(f"{identifier}: original SHA-256 anchor differs")
    if case.get("rawSha256") != expected_hash:
        raise ValueError(f"{identifier}: candidate raw SHA-256 is not the reviewed anchor")
    failure = case.get("expected", {}).get("failure")
    if not isinstance(failure, dict) or failure.get("witness") != expected:
        raise ValueError(f"{identifier}: frozen witness metadata differs")
    return observed
