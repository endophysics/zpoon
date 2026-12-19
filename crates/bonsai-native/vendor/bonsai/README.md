# Bonsai

<img src="docs/bonsai.svg" alt="Bonsai tree" width="96">

Bonsai (`ZPQ-B2SB-160`) is a hash-based post-quantum signature scheme proposed for Zcash transparent outputs. Public keys are **40 bytes** and signatures are **7,812 bytes**. A regular signer prepares 512 one-time keys. A custody signer prepares 65,536 for a longer signing lifetime. Both modes use the same verifier.

**Security status.** The BLAKE2s parent hash, personalized message digest, randomizer, derived siblings and WOTS digit hash, and revised parameter block require review.

## Use

Verify a checked-in signature from the repository root with Rust 1.87 or later:

```sh
cargo run --quiet --locked --bin verify -- vectors/pk.bin vectors/130.msg vectors/130.sig
```

The command prints `Signature verified.` The library verifier takes byte slices and needs no allocator or standard library. Disable default features for a verifier-only build. The following example uses the unreleased API in this checkout and signs with a public test key:

```rust
use zpq_blake2_160::{KeyMode, SigningKey};

let (secret, pk_seed) = ([1; 40], [3; 20]); // Public example only.
let key = SigningKey::from_seed(KeyMode::Regular, secret, pk_seed);
// The context separates uses of one key, as in FIPS 205. It may be empty.
let signature = key.sign(b"message", b"example context").unwrap();
assert!(zpq_blake2_160::verify(&key.public_key(), b"message", b"example context", &signature));
```

## Compatibility

To restore an existing key or verify its signatures, select the revision that created the key. For a key created with 0.4.0-rc.1, pin `zpq-blake2-160 = "=0.4.0-rc.1"`. For a 0.3.0 key, pin `zpq-blake2-160 = "=0.3.0"`. The wire format carries no revision, so retain it with the key’s recovery information. This checkout derives different signing secrets from the same inputs. Passing an empty context still uses the revised signature construction. For a new key on this revision, choose a fresh public seed or derive it on a path unique to the revision, mode and key index. [Key generation](docs/spec.md#4-key-generation)

## Tests

```sh
cargo test --locked
(cd host && python3 -m unittest test_vectors test_transport test_fors_keys)
```

## Documentation

- [Specification](docs/spec.md) for parameters, algorithms, and signature layout.
- [Security notes](docs/security.md) for signing budgets, proof assumptions, and device risks.
- [Ledger test signer](docs/ledger.md) for firmware builds and emulator checks.
- [Measurements](docs/measurements.md) for the current Ledger comparison and raw timings.
- [Sources and licenses](docs/credits.md) for upstream attribution.
- [Parameter study](https://bonsai.valargroup.dev/) for the design tradeoffs.
