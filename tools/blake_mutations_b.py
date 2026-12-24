"""Trusted BLAKE2b probe, reference driver and ordered changes for blake_mutations."""

P = "EthLib/Cryptography/Hash/Blake2b/Digest.lean"
C = "EthLib/Cryptography/Hash/Blake2b.lean"
M = "EthLib/Cryptography/Proofs/Hash/Blake2b/Model.lean"
D = "EthLib/Cryptography/Proofs/Hash/Blake2b/Digest.lean"
probe = r"""import Zcash.Primitives.Blake2b256.Exec
open EthLib.Cryptography.Hash.Blake2b
open Zcash.Primitives.Blake2b256

def p : Vector UInt8 16 := #v[0,128,255,1,2,3,4,5,6,7,8,9,10,11,12,13]
def msg (n : Nat) : ByteArray := ⟨((List.range n).map UInt8.ofNat).toArray⟩
def hex (a : Array UInt8) : String := String.join <| a.toList.map fun b =>
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length = 1 then "0" ++ s else s
#eval do
  for n in [0,1,3,7,8,127,128,129,255,256,257,513] do
    for z in ([false,true] : List Bool) do
      let q := if z == true then Vector.replicate 16 0 else p
      let key := if z == true then "zero" else "binary"
      IO.println s!"h256:{key}:{n}:{hex (hash256 q (msg n)).toArray}"
      IO.println s!"h512:{key}:{n}:{hex (hash512 q (msg n)).toArray}"
      let fp := Zcash.Primitives.Blake2b.ofVector q
      IO.println s!"facade:{key}:{n}:{hex (hash fp (msg n)).val.data}"
  for n in [0,1,15,16,17,32] do
    let b := msg n
    IO.println s!"parse:{n}:{(parsePersonalization b).isSome}"
  for n in [18446744073709551615,18446744073709551616,18446744073709551623,340282366920938463463374607431768211455] do
    let v := Exec.compression (initialState 32 p) (blockWords (msg 128) 0) n false
    IO.println s!"counter:{n}:{hex (serialize 64 (by decide) v).toArray}"
"""
cdriver = r"""#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "blake2b-ref.c"
static void out(unsigned char *p, int n) { for(int i=0;i<n;i++) printf("%02x",p[i]); puts(""); }
int main(void) {
 uint8_t msg[513],p[16]={0,128,255,1,2,3,4,5,6,7,8,9,10,11,12,13},zero[16]={0},o[64];
 int ns[]={0,1,3,7,8,127,128,129,255,256,257,513};
 for(int i=0;i<513;i++) msg[i]=i;
 for(int j=0;j<12;j++) for(int z=0;z<2;z++) for(int n=32;n<=64;n+=32) {
  blake2b_state s; blake2b_param a={0}; a.digest_length=n;a.fanout=1;a.depth=1;memcpy(a.personal,z?zero:p,16);
  blake2b_init_param(&s,&a); blake2b_update(&s,msg,ns[j]);blake2b_final(&s,o,n);
  printf("h%d:%s:%d:",n*8,z?"zero":"binary",ns[j]);out(o,n);
 }
 uint64_t lo[]={UINT64_MAX,0,7,UINT64_MAX},hi[]={0,1,1,UINT64_MAX};
 for(int k=0;k<4;k++) { blake2b_state s; blake2b_param a={0};a.digest_length=32;a.fanout=1;a.depth=1;memcpy(a.personal,p,16);blake2b_init_param(&s,&a);s.t[0]=lo[k];s.t[1]=hi[k];blake2b_compress(&s,msg);for(int i=0;i<8;i++) store64(o+8*i,s.h[i]);
  const char *names[]={"18446744073709551615","18446744073709551616","18446744073709551623","340282366920938463463374607431768211455"};printf("counter:%s:",names[k]);out(o,64);
 } return 0;
}"""
# Each mutant is applied only to the copied source; build errors are not kills.
mut = []


def add(name, path, old, new, witness, width=32):
    mut.append((name, path, old, new, witness, width))


for n in (32, 24, 16, 63):
    a, b = ("d", "a") if n in (32, 16) else ("b", "c")
    add(
        "rotation-" + str(n),
        C,
        f"rotr (v[{a}] ^^^ v[{b}]) {n}",
        f"rotr (v[{a}] ^^^ v[{b}]) {n - 1}",
        "h256:binary:3",
    )
add(
    "eleven-rounds",
    P,
    "compress 12 h (blockWords msg (count * 128))",
    "compress 11 h (blockWords msg (count * 128))",
    "h256:binary:3",
)
add(
    "personal-swapped-words",
    P,
    "wordLE pbyte 0)\n  h.set 7 (h[7] ^^^ wordLE pbyte 8)",
    "wordLE pbyte 8)\n  h.set 7 (h[7] ^^^ wordLE pbyte 0)",
    "h256:binary:3",
)
add(
    "personal-wrong-offset",
    P,
    "let h := h.set 6 (h[6] ^^^ wordLE pbyte 0)\n  h.set 7 (h[7] ^^^ wordLE pbyte 8)",
    "let h := h.set 4 (h[4] ^^^ wordLE pbyte 0)\n  h.set 5 (h[5] ^^^ wordLE pbyte 8)",
    "h256:binary:3",
)
add(
    "personal-prefix",
    P,
    "  let count := (msg.size - 1) / 128\n  let h := compressPrefix msg count (initialState outBytes personal)",
    "  let msg : ByteArray := ⟨personal.toArray ++ msg.data⟩\n  let personal := Vector.replicate 16 0\n  let count := (msg.size - 1) / 128\n  let h := compressPrefix msg count (initialState outBytes personal)",
    "h256:binary:3",
)
add(
    "truncated-512",
    P,
    "serialize 32 (by decide) (finalState 32 personal msg)",
    "serialize 32 (by decide) (finalState 64 personal msg)",
    "h256:binary:3",
)
add(
    "twenty-byte-init",
    P,
    "serialize 64 (by decide) (finalState 64 personal msg)",
    "serialize 64 (by decide) (finalState 20 personal msg)",
    "h512:binary:3",
    20,
)
add("extra-final", P, "let count := (msg.size - 1) / 128", "let count := msg.size / 128", "h256:binary:128")
add(
    "omitted-partial-final",
    P,
    "let count := (msg.size - 1) / 128",
    "let count := (msg.size / 128) - 1",
    "h256:binary:129",
)
add(
    "counts-padding",
    P,
    "(UInt64.ofNat msg.size) (UInt64.ofNat (msg.size / 2^64)) true",
    "(UInt64.ofNat ((count + 1) * 128)) (UInt64.ofNat (msg.size / 2^64)) true",
    "h256:binary:3",
)
add("wrong-output-endian", P, "2^(8 * (i.val % 8))", "2^(8 * (7 - i.val % 8))", "h256:binary:3")
add(
    "lost-counter-low",
    C,
    "v.set 12 (v[12] ^^^ t0)",
    "v.set 12 (v[12] ^^^ 0)",
    "counter:18446744073709551623",
    64,
)
add(
    "lost-counter-high",
    C,
    "v.set 13 (v[13] ^^^ t1)",
    "v.set 13 (v[13] ^^^ 0)",
    "counter:18446744073709551616",
    64,
)
add(
    "swapped-counter",
    C,
    "v.set 12 (v[12] ^^^ t0)",
    "v.set 12 (v[12] ^^^ t1)",
    "counter:18446744073709551623",
    64,
)
add(
    "coupled-256-as-512",
    P,
    "serialize 32 (by decide) (finalState 32 personal msg)",
    "serialize 32 (by decide) (finalState 64 personal msg)",
    "h256:binary:3",
)
