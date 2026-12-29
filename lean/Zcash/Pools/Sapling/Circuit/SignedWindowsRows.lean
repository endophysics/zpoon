module

public import Zcash.Pools.Sapling.Circuit.GadgetFixed
public import Zcash.Pools.Sapling.Circuit.MontgomeryMapChart

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.SignedWindows

open Statement Statement.Jubjub R1CS GadgetRows

/-- The selected hash uses positive allocated bits, personalization constants,
    and constant-false padding. Other literal placements need no special case. -/
abbrev Port := Selector

/-- A Bellman `Num` is an ordered LC, not necessarily an allocated wire. -/
structure PointLC where
  x : LC
  y : LC

def PointLC.eval (p : PointLC) (σ : Var → Fr) : MontgomeryGadget.Coord :=
  ⟨p.x.eval σ, p.y.eval σ⟩

def PointLC.ofXY (p : XY) : PointLC := ⟨wire p.x, wire p.y⟩

def scaledLC (c : Fr) (l : LC) : LC := l.map fun t => ⟨t.var, t.coeff * c⟩

def negativeLC (l : LC) : LC := l.map fun t => ⟨t.var, -t.coeff⟩

/-- `synth(2, ...)` computes the four Möbius coefficients. In the signed
    lookup the y-LC is emitted in the reverse order of the x-LC. -/
def windowY (a b ab : Port) (t0 t1 t2 t3 : Fr) : LC :=
  ab.lc (t3 - t2 - t1 + t0) ++ b.lc (t2 - t0) ++ a.lc (t1 - t0) ++ [term one t0]

structure Lookup where
  rows : List Constraint
  out : PointLC
  next : Nat

/-- Bellman allocates y even for a fully constant triple, then allocates
    `precomp` only for two allocated magnitude bits. In particular a false
    sign omits the B terms but does not omit the sign row. -/
def lookup (table : Fin 4 → MontgomeryGadget.Coord) (a b sign : Port) (aux : Nat) : Lookup :=
  let y := Var.aux aux
  let (ab, rows) := lookupAnd a b (.aux (aux + 1))
  let x := windowLC a b ab (table 0).x (table 1).x (table 2).x (table 3).x
  let yLC := windowY a b ab (table 0).y (table 1).y (table 2).y (table 3).y
  ⟨rows ++ [⟨yLC ++ yLC, sign.lc 1, yLC ++ [term y (-1)]⟩], ⟨x, wire y⟩,
    aux + 1 + rows.length⟩

/-- `tmp.add(accumulator)` takes the latest table point first. -/
def addRows (a b : PointLC) (lambda : Var) (out : XY) : List Constraint := [
  ⟨b.x ++ negativeLC a.x, wire lambda, b.y ++ negativeLC a.y⟩,
  ⟨wire lambda, wire lambda, [term one MontgomeryGadget.coefficient] ++ a.x ++ b.x ++ wire out.x⟩,
  ⟨a.x ++ [term out.x (-1)], wire lambda, wire out.y ++ a.y⟩]

def conversionRows (p : PointLC) (out : XY) : List Constraint := [
  ⟨p.y, wire out.x, scaledLC MontgomeryGadget.scale p.x⟩,
  ⟨p.x ++ wire one, wire out.y, p.x ++ [term one (-1)]⟩]

/-- Generate the SDK table, beginning at the current positional base and
    taking the first four positive multiples before applying the chart. -/
def windowTable (base : Affine) : Vector MontgomeryGadget.Coord 4 :=
  let twice := base + base
  #v[MontgomeryGadget.image base, MontgomeryGadget.image twice,
    MontgomeryGadget.image (twice + base), MontgomeryGadget.image (twice + twice)]

/-- Four SDK doublings advance the table by one signed window. -/
def nextBase (base : Affine) : Affine :=
  let a := base + base
  let b := a + a
  let c := b + b
  c + c

def windowAt (base : Affine) (ports : Nat → Port) (chunk aux : Nat) : Lookup :=
  let t := windowTable base
  lookup (fun i => t[i.val]) (ports (3 * chunk)) (ports (3 * chunk + 1))
    (ports (3 * chunk + 2)) aux

structure Compiled where
  rows : List Constraint
  out : XY
  next : Nat

/-- The tail consumes `remaining` windows, then immediately converts the
    final Montgomery accumulator. Each window emits lookup, lambda, x′,
    y′ in source order. The conversion allocates and emits u, then v. -/
def compileTail (ports : Nat → Port) : Nat → Affine → Nat → Nat → PointLC → Compiled
  | 0, _, _, aux, acc =>
    let out := adjacentPair aux
    ⟨conversionRows acc out, out, aux + 2⟩
  | n+1, base, chunk, aux, acc =>
    let w := windowAt base ports chunk aux
    let out := adjacentPair (w.next + 1)
    let tail := compileTail ports n (nextBase base) (chunk + 1) (w.next + 3) (.ofXY out)
    ⟨w.rows ++ addRows w.out acc (.aux w.next) out ++ tail.rows, tail.out, tail.next⟩

/-- One nonempty Pedersen segment. `first` is the global chunk offset,
    `len` is the number of triples (1 through 63), and the accessor supplies
    globally indexed little-endian bit ports, including explicit padding. -/
def compile (base : Affine) (ports : Nat → Port) (first len aux : Nat) : Compiled :=
  let w := windowAt base ports first aux
  let t := compileTail ports (len - 1) (nextBase base) (first + 1) w.next w.out
  ⟨w.rows ++ t.rows, t.out, t.next⟩

end Zcash.Pools.Sapling.Circuit.SignedWindows
