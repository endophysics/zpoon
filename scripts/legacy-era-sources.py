#!/usr/bin/env python3
"""Instrument the pinned legacy verifier without modifying the SDK checkout."""

import argparse
import hashlib
from pathlib import Path
import tarfile

PIN = "0512e9eb00f97172346e0fac854625d59771e4f7"
ARCHIVE_SHA256 = "715b82587097c760fb0d491bfe3e1f4717215ceadabe7598807d44fc9081119f"


def digest(path):
    # The legacy Linux SDK can be built in a Python 3.8 environment.
    sha256 = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            sha256.update(chunk)
    return sha256.hexdigest()


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"pinned source marker is not unique: {old!r}")
    return text.replace(old, new, 1)


def between(text, begin, end):
    first = text.index(begin)
    return text[first:text.index(end, first + len(begin))]


def write_source(path, text):
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def pinned_files(archive, sdk, names):
    if digest(archive) != ARCHIVE_SHA256:
        raise ValueError("unexpected pinned zcashd archive")
    with tarfile.open(archive, "r:gz") as source:
        for name in names:
            data = source.extractfile(f"zcash-{PIN}/src/{name}").read()
            if (sdk / "src" / name).read_bytes() != data:
                raise ValueError(f"changed pinned source: {name}")
            yield data.decode()


def generate(archive, sdk, work, primitives_only):
    names = ["zcash/JoinSplit.cpp", "zcash/circuit/gadget.tcc"]
    if primitives_only:
        names += ["zcash/circuit/utils.tcc", "zcash/IncrementalMerkleTree.cpp", "primitives/transaction.cpp", "main.cpp", "util.cpp"]
    join, gadget, *other = pinned_files(archive, sdk, names)
    join = once(join, "            return verifier.check(",
                "            historical_eras::ObservePhgrInputs(witness);\n            return verifier.check(")
    join = once(join, "    return output;\n}",
                "    historical_eras::ObservePhgrHsig(personalization, sizeof(personalization), block, output);\n"
                "    return output;\n}")
    gadget = once(gadget, "        auto verify_field_elements = pack_bit_vector_into_field_element_vector<FieldT>(verify_inputs);",
                  "        historical_eras::ObservePhgrPublicBits(verify_inputs);\n"
                  "        auto verify_field_elements = pack_bit_vector_into_field_element_vector<FieldT>(verify_inputs);")
    work.mkdir(parents=True, exist_ok=True)
    if not primitives_only:
        join = once(join, '#include "zcash/circuit/gadget.tcc"', '#include "legacy_observed_gadget.tcc"')
        join = once(join, "void loadFromFile(const std::string path, T& objIn)",
                    "void loadFromFile(const std::string path, T& objIn, bool verifying_key = false)")
        join = once(join, "    T obj;\n    ss >> obj;",
                    "    if (verifying_key) historical_eras::CheckLoadedPhgrKey(ss.str());\n    T obj;\n    ss >> obj;")
        join = once(join, "loadFromFile(vkPath, vk);", "loadFromFile(vkPath, vk, true);")
        write_source(work / "legacy_observed_gadget.tcc", gadget)
        write_source(work / "legacy_observed_joinsplit.cpp", '#include "legacy_phgr_observation.hpp"\n' + join)
        return

    utils, merkle, transaction, main, util = other
    # The same verifier body, packing, and byte conversions as the full SDK.
    # Exclude non-selected code; in particular instantiate no prover or Groth
    # or Sapling FFI. This is not an alternate proof or signature algorithm.
    verifier = (
        '#include "legacy_phgr_observation.hpp"\n'
        '#include "primitives/transaction.h"\n'
        '#include "zcash/util.h"\n'
        '#include <sodium.h>\n'
        '#include <libsnark/common/default_types/r1cs_ppzksnark_pp.hpp>\n'
        '#include <libsnark/zk_proof_systems/ppzksnark/r1cs_ppzksnark/r1cs_ppzksnark.hpp>\n'
        '#include <libsnark/algebra/fields/field_utils.hpp>\n'
        'namespace libzcash {\nusing namespace libsnark;\n'
        + between(utils, "std::vector<bool> trailing252", "template<typename T>\nT swap_endianness_u64")
        + "template<typename FieldT, size_t NumInputs, size_t NumOutputs> struct joinsplit_gadget {\n"
        + between(gadget, "    static r1cs_primary_input<FieldT> witness_map(", "    void alloc_uint256(")
        + "};\ntemplate<size_t NumInputs, size_t NumOutputs> struct VerifyOnlyJoinSplit {\n"
        + between(join, "    typedef default_r1cs_ppzksnark_pp ppzksnark_ppT;", "    std::string pkPath;")
        + once(between(join, "    bool verify(", "    SproutProof prove("), "this->h_sig(", "JoinSplit<NumInputs, NumOutputs>::h_sig(")
        + "};\n" + between(join, "template<size_t NumInputs, size_t NumOutputs>\nuint256 JoinSplit<NumInputs, NumOutputs>::h_sig(", "SproutNote JSOutput::note(")
        + "}\n"
        + """
static libzcash::VerifyOnlyJoinSplit<2, 2> params;

void LoadLegacyPhgr(const std::string& path) {
    auto strict = libzcash::ProofVerifier::Strict(); // initializes the pinned curve parameters
    (void)strict;
    libsnark::inhibit_profiling_info = true;
    libsnark::inhibit_profiling_counters = true;
    const auto key = historical_eras::ReadBytes(path);
    const std::string bytes(key.begin(), key.end());
    historical_eras::CheckLoadedPhgrKey(bytes);
    std::istringstream input(bytes);
    if (!(input >> params.vk) || input.peek() != std::char_traits<char>::eof())
        throw historical_eras::WireError("invalid PHGR verifying key encoding");
    params.vk_precomp = libsnark::r1cs_ppzksnark_verifier_process_vk(params.vk);
}

bool VerifyLegacyPhgr(const JSDescription& jsdesc, libzcash::ProofVerifier& verifier, const uint256& joinSplitPubKey) {
    const auto& proof = boost::get<libzcash::PHGRProof>(jsdesc.proof);
"""
        + between(transaction, "        return params.verify(", "    bool operator()(const libzcash::GrothProof&")
    )
    write_source(work / "legacy_observed_joinsplit.cpp", verifier)
    merkle = merkle[:merkle.index("PedersenHash PedersenHash::combine(")] + between(
        merkle, "SHA256Compress SHA256Compress::combine(",
        "template class IncrementalMerkleTree<SAPLING_INCREMENTAL_MERKLE_TREE_DEPTH, PedersenHash>;") + "}\n"
    write_source(work / "legacy_sprout_tree.cpp", once(merkle, '#include "librustzcash.h"\n', ""))
    # Keep wire decoding, hashing and all transparent transaction methods from
    # upstream. The omitted methods construct or verify other proof systems.
    transaction = transaction[:transaction.index("JSDescription::JSDescription(")] + transaction[
        transaction.index("std::string COutPoint::ToString() const"):]
    write_source(work / "legacy_transaction.cpp", once(transaction, '#include "librustzcash.h"\n', ""))
    write_source(work / "legacy_sigops.cpp", '#include "primitives/transaction.h"\n#include <boost/foreach.hpp>\n' +
        between(main, "unsigned int GetLegacySigOpCount(", "unsigned int GetP2SHSigOpCount("))
    write_source(work / "legacy_allocation.cpp", '#include "util.h"\n#include <new>\n' +
        between(util, "[[noreturn]] void new_handler_terminate()", "static int FileWriteStr("))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("sdk", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--primitives-only", action="store_true")
    args = parser.parse_args()
    generate(args.archive, args.sdk, args.work, args.primitives_only)
