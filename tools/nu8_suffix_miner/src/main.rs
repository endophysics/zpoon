//! Test-only Equihash 200,9 header miner; never a consensus validator.
use sha2::{Digest, Sha256};
use std::{env, sync::{atomic::{AtomicBool, Ordering}, mpsc}, thread};

fn target(bits: u32) -> Result<[u8; 32], &'static str> {
    let exponent = (bits >> 24) as usize;
    let mantissa = bits & 0x007f_ffff;
    if bits & 0x0080_0000 != 0 || mantissa == 0 || exponent > 32 {
        return Err("invalid compact target");
    }
    let mut out = [0u8; 32];
    if exponent <= 3 {
        let shifted = mantissa >> (8 * (3 - exponent));
        out[..4].copy_from_slice(&shifted.to_le_bytes());
    } else {
        let offset = exponent - 3;
        let bytes = mantissa.to_le_bytes();
        out[offset..offset + 3].copy_from_slice(&bytes[..3]);
    }
    if out.iter().all(|b| *b == 0) { return Err("zero target"); }
    Ok(out)
}

fn advance(nonce: &mut [u8; 32]) {
    for byte in nonce.iter_mut().rev() {
        let (next, overflow) = byte.overflowing_add(1);
        *byte = next;
        if !overflow { return; }
    }
}

fn mine(input: [u8; 108], bits: u32, workers: usize) -> Result<Vec<u8>, String> {
    let target = target(bits).map_err(str::to_owned)?;
    let done = AtomicBool::new(false);
    let (sender, receiver) = mpsc::channel();
    thread::scope(|scope| {
        for shard in 0..workers {
            let sender = sender.clone();
            let done = &done;
            scope.spawn(move || {
                let mut nonce = [0u8; 32];
                nonce[0] = shard as u8;
                while !done.load(Ordering::Relaxed) {
                    let solutions = equihash::tromp::solve_200_9(&input, || {
                        if done.load(Ordering::Relaxed) { return None; }
                        advance(&mut nonce);
                        Some(nonce)
                    });
                    for solution in solutions {
                        if solution.len() != 1344 ||
                            equihash::is_valid_solution(200, 9, &input, &nonce, &solution).is_err() {
                            continue;
                        }
                        let mut header = Vec::with_capacity(1487);
                        header.extend_from_slice(&input);
                        header.extend_from_slice(&nonce);
                        header.extend_from_slice(&[0xfd, 0x40, 0x05]);
                        header.extend_from_slice(&solution);
                        let hash = Sha256::digest(Sha256::digest(&header));
                        if hash.iter().rev().cmp(target.iter().rev()).is_le() {
                            if !done.swap(true, Ordering::Relaxed) {
                                let _ = sender.send(header);
                            }
                            return;
                        }
                    }
                }
            });
        }
        drop(sender);
        receiver.recv().map_err(|_| "all solver threads ended without a solution".to_owned())
    })
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    if !(args.len() == 2 || args.len() == 3) {
        return Err("usage: nu8-suffix-miner HEADER_HEX [WORKERS]".into());
    }
    let bytes = hex::decode(&args[1]).map_err(|e| e.to_string())?;
    if bytes.len() < 140 { return Err("header template must contain at least 140 bytes".into()); }
    let input: [u8; 108] = bytes[..108].try_into().unwrap();
    let bits = u32::from_le_bytes(input[104..108].try_into().unwrap());
    let workers = if args.len() == 3 { args[2].parse::<usize>().map_err(|e| e.to_string())? } else { 2 };
    if !(1..=6).contains(&workers) { return Err("workers must be between 1 and 6".into()); }
    println!("{}", hex::encode(mine(input, bits, workers)?));
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}
