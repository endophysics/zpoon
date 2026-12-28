//! Fixture-only driver for the locked zcash_proofs Sprout prover. No validator entry point.
use std::io::{self, BufReader, Read, Write};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let path = args.next().ok_or("expected pinned sprout-groth16.params")?;
    if args.next().is_some() {
        return Err("unexpected arguments".into());
    }
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input)?;
    const ROW: usize = 13 * 32 + 272;
    if input.len() != 3 * ROW {
        return Err("expected exactly three case-only Sprout witness rows".into());
    }
    // The launcher authenticates the complete file before invoking us. As in
    // the pinned SDK prover, read the parameter encoding without rechecking each
    // point; this fixture does not establish anything about setup security.
    let file = std::fs::File::open(path)?;
    let params = groth16::Parameters::read(BufReader::new(file), false)?;
    let verifying_key = groth16::prepare_verifying_key(&params.vk);
    let mut auth = [0; zcash_proofs::sprout::WITNESS_PATH_SIZE];
    auth[0] = 29;
    for i in 0..29 {
        auth[1 + 33 * i] = 32;
    }
    let mut output = io::stdout().lock();
    for (index, row) in input.chunks_exact(ROW).enumerate() {
        let word = |n: usize| row[32 * n..32 * (n + 1)].try_into().unwrap();
        let (phi, rt, h_sig) = (word(0), word(1), word(2));
        let mut proof = Vec::with_capacity(192);
        zcash_proofs::sprout::create_proof(
            rand::rng(), phi, rt, h_sig,
            word(3), 0, word(4), word(5), &auth,
            word(6), 0, word(7), word(8), &auth,
            word(9), 0, word(10),
            word(11), 0, word(12),
            0, 0, &params,
        ).write(&mut proof)?;
        let public = &row[13 * 32..];
        let field = |n: usize| public[32 * n..32 * (n + 1)].try_into().unwrap();
        if !zcash_proofs::sprout::verify_proof(
            proof.as_slice().try_into()?, &rt, &h_sig,
            field(3), field(5), field(2), field(4), field(6), field(7), 0, 0, &verifying_key,
        ) {
            return Err(format!("Sprout proof {index} did not verify against independent public fields").into());
        }
        output.write_all(&proof)?;
        output.flush()?;
        eprintln!("JoinSplit {index}: pinned prover and proof verification completed");
    }
    Ok(())
}
