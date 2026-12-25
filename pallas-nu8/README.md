# Concrete Pallas on NU8

This opt-in package requires the same `../pallas` source as the historical
route and the NU8 branch's `../lean`. From here:

```sh
lake build +ZpoonPallasNU8:olean +ZpoonPallasNU8.Transition:olean +ZpoonPallasNU8.Qualify:olean +Zcash.Meta.CompilerLowering:olean
lake env python3 -B ../pallas/qualification/inventory.py --nu8 "$OUT/audit"
lake env lean --run ZpoonPallasNU8/Qualify.lean "$WITNESSES" "$SHIELDED_NATIVE" > "$OUT/run.jsonl"
python3 -B qualification/read.py "$WITNESSES" "$OUT/run.jsonl"
```

`WITNESSES` is the `qualification/capture.py` output for the retained
transition-query campaign, and `SHIELDED_NATIVE` is the real pinned
`shielded-native` executable. The scoped comparison recomputes the plan from
original bytes and conditional parents. Default and concrete finishers use the
same fresh native replies. It checks V7's distinct site messages and the older
common digest without translating between them. The case runner does not
publish state or rerun the entire chain.

Import `ZpoonPallasNU8`. Use `prepareResolved` and `finish` for a resolved
shielded plan; `resolvedBindingFold_at` applies at its actual job and reply
index. For full transitions use `withConcrete native` with `validateM`; the
`ZpoonPallasNU8/Transition.lean` entry takes the existing NU8 acceptance
arguments. Local preparation precedes native collection. Mismatched keys or
calls are provider errors. Only the original authorization and publication
barrier can commit. `validateConcrete_sound` retains the prior state, exact
native proof and signature meanings, hashes, header, recovery and tree
assumptions. See `../pallas/README.md` for the mathematical interpretation and
fixed-base limitation.
