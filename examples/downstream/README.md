# Downstream Lean examples

Run `lake build` from this directory to build the examples as a separate package against Zpoon's public library.

## Legacy V1 transaction bytes

[`LegacyV1.lean`](LegacyV1.lean) decodes a bounded slice, proves that re-encoding recovers the original bytes, and derives the historical transaction fields. Run `lake build LegacyV1` to check just this example.

- Import `Zcash.Transaction.V1.{Spec,Exec,Proofs}` for parsing and grammar proofs, and the sibling `SourceBytesProofs` and `ValueReadbackProofs` modules for the round trips.
- `decodeExact` requires one transaction to fill the slice. `decodePrefix` returns a cursor at the first unconsumed byte. Unsupported versions retain the original word and are not consensus rejections.
- `Zcash.Validation.Historical.V1Projection{Spec,Exec,Proofs}` derives fields from the supplied slice. Block framing and the digest implementation remain caller responsibilities.
