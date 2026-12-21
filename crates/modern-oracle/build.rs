//! Instrument only three boundary decisions. No VM, signature or transaction input.
use std::{env, fs, path::PathBuf};

fn lines(text: &str, first: usize, last: usize) -> String {
    text.lines()
        .skip(first - 1)
        .take(last + 1 - first)
        .collect::<Vec<_>>()
        .join("\n")
}

fn main() {
    // The qualification runner checks both full source exports, the registry
    // archive and every unpacked file before executing this build script.
    let zebra = include_str!("../../artifacts/modern-zebra/zebra-script/src/lib.rs");
    let sdk = PathBuf::from(env::var_os("CARGO_HOME").expect("provisioned Cargo home"))
        .join("registry/src/index.crates.io-1949cf8c6b5b557f/zcash_script-0.7.0/src");
    let checker = fs::read_to_string(sdk.join("interpreter.rs")).unwrap();
    let opcode = fs::read_to_string(sdk.join("opcode/mod.rs")).unwrap();
    // Substitute projections, not the comparisons or the None-to-bool mapping.
    let guard = lines(zebra, 440, 463)
        .replace("self.transaction.version()", "event.version")
        .replace("hash_type.raw_bits()", "tag")
        .replace(
            "hash_type.signed_outputs() == zcash_script::signature::SignedOutputs::Single",
            "single",
        )
        .replace("input_index >= self.vout_len()", "missing");
    let version = lines(zebra, 431, 431)
        .replace("self.transaction.tx_version()", "event.version")
        .replace("zcash_primitives::transaction::TxVersion::V7", "7");
    let flags = lines(zebra, 506, 510).replace("Flags::SigHashAllOnly", "true");
    let preflight = lines(&opcode, 625, 629)
        .replace(
            "flags.contains(interpreter::Flags::SigHashAllOnly)",
            "flags",
        )
        .replace("vch_sig.last()", "Some(&tag)")
        .replace("interpreter::Error::SigHashNotAll", "() ");
    let check = lines(&checker, 606, 609)
        .replace("pubkey.is_valid()", "event.demand")
        .replace(
            "(self.sighash)(script_code, sig.sighash_type())",
            "calculate()",
        )
        .replace("pubkey.verify(&sighash, sig.sig())", "verify(sighash)");
    let body = format!(
        r#"
        fn contract(event: &Input, tag: u8, single: bool, missing: bool,
                    called: &mut bool, verified: &mut bool) -> Result<bool, ()> {{
            {version}
            let flags = false;
            {flags}
            const SIGHASH_ALL: u8 = 1;
            {preflight}
            let mut calculate = || {{
                *called = true;
                let tag = i32::from(tag);
                {guard}
                Some(())
            }};
            let mut verify = |()| {{ *verified = true; event.primitive }};
            Ok({check})
        }}
    "#
    );
    fs::write(
        PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("callback.rs"),
        body,
    )
    .unwrap();
}
