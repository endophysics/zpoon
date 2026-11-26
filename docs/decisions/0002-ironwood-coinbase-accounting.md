# ADR 0002: Retain the resolved Ironwood coinbase subtraction

- **Status:** Accepted; upstream source wording resolved.
- **Date observed:** 2026-11-23
- **Structured record:** `decisions/ironwood-coinbase-accounting.json`

## Context

The previous source pin `4699a8d518c4c409db3f486c7917e649369c41c9`
(v2026.8.0) left the separate Ironwood subtraction ambiguous. Released
`v2026.9.1 [NU6.3]` is pinned at `1c3631b99d521c45e5fac7eb2c9acb8621d2b525`.
Its protocol expression subtracts Ironwood; ZIP 229 enumerates #1443 and says
the term is zero for v4/v5 coinbase transactions. Issue
[zcash/zips#1456](https://github.com/zcash/zips/issues/1456) is closed through
the #1467 release integration.

Zebra `534549fe6b4c851b4785515fd03380cbea9e1a23` and Lean accounting already
make the subtraction. The source refresh resolves wording, not an executable
semantic discrepancy.

## Decision

Preserve existing helper behavior and record `resolved_upstream`. The helper
remains supplied-context accounting, not public-network schedule selection,
transaction parsing, pool activation validation, authorization verification, or
full network support. Only this correction is adopted: unrelated source-release
changes, drafts, and retroactive corrections are not silently blessed.

## Verification boundary

The retained regression cases cover nonzero/absent Ironwood, over/underclaims,
deferred values, staged overflow, and the named NU6/NU7 boundaries. They do
not assert an execution result, source authentication, or complete validation.
