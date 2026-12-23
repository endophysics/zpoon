module

public import Std

@[expose] public section

namespace Zcash.Primitives.Blake2b

/-- The wrapper and the vector share the original array, including embedded zeros. -/
def toVector {n : Nat} (bytes : {b : ByteArray // b.size = n}) : Vector UInt8 n :=
  ⟨bytes.val.data, bytes.property⟩

def ofVector {n : Nat} (v : Vector UInt8 n) : {b : ByteArray // b.size = n} :=
  ⟨⟨v.toArray⟩, v.size_toArray⟩

@[simp] theorem to_of {n : Nat} (v : Vector UInt8 n) : toVector (ofVector v) = v := rfl

@[simp] theorem of_to {n : Nat} (b : {b : ByteArray // b.size = n}) : ofVector (toVector b) = b := rfl

theorem bytes {n : Nat} (v : Vector UInt8 n) : (ofVector v).val.data.toList = v.toList := rfl

def parsePersonalization (b : ByteArray) : Option {b : ByteArray // b.size = 16} :=
  if h : b.size = 16 then some ⟨b, h⟩ else none

theorem parse_iff (b : ByteArray) (p : {b : ByteArray // b.size = 16}) :
    parsePersonalization b = some p ↔ b = p.val := by
  unfold parsePersonalization
  split
  · simp [Subtype.ext_iff]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun e => h (e.symm ▸ p.property)

def zeroPersonalization : {b : ByteArray // b.size = 16} := ofVector (Vector.replicate 16 0)

end Zcash.Primitives.Blake2b
