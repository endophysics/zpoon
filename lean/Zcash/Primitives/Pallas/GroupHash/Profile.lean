module

public import Zcash.Primitives.Pallas.GroupHash.Spec
public import Zcash.Primitives.Pallas.GroupHash.Ledger

public section

namespace Zcash.Primitives.Pallas.GroupHash

private theorem tag_eq (d : List UInt8) : dstPrime (domainTag d) = Input.tag d := by
  unfold dstPrime domainTag Input.tag Input.dst Input.octets
  rw [dstSuffix_ascii]

theorem frames (d m : List UInt8) (b₀ b₁ : Blake2b512.Digest) :
    Input.Frames d m b₀ b₁ (b0Message m (dstPrime (domainTag d))).data.toList
      (b1Message b₀ (dstPrime (domainTag d))).data.toList
      (b2Message b₀ b₁ (dstPrime (domainTag d))).data.toList := by
  rw [tag_eq]
  exact ⟨b0Message_bytes _ _, b1Message_bytes _ _, b2Message_bytes _ _ _⟩

/-- Refusal at the public byte API is precisely overflow of a source counter. -/
theorem fits_iff (d m : List UInt8) : Input.Fits d m ↔ (hash d m).isSome = true := by
  have h : Input.Fits d m ↔ Admitted d m := by
    rw [admitted_iff, ← ByteArray.size_data, ← Array.length_toList, b0Message_bytes, tag_eq]
    unfold Input.Fits Input.initial domainTag
    rw [dstSuffix_ascii]
    rfl
  rw [h, hash]
  split <;> simp_all

/-- Forgetting the expected point loses no prescribed input and adds no call.
    Together with `fixed`, each row selects its unique represented result. -/
theorem registered_iff {d m : List UInt8} : Input.Registered d m ↔ ∃ p, Site d m p := by
  constructor
  · intro call
    cases call with
    | value => exact ⟨_, .value⟩
    | randomness => exact ⟨_, .randomness⟩
    | spend => exact ⟨_, .spend⟩
    | k => exact ⟨_, .k⟩
    | noteR => exact ⟨_, .noteR⟩
    | ivkR => exact ⟨_, .ivkR⟩
    | merkle => exact ⟨_, .merkle⟩
    | note => exact ⟨_, .note⟩
    | ivk => exact ⟨_, .ivk⟩
    | chunk j => rw [← Generators.le32_eq]; exact ⟨_, .chunk j⟩
  · rintro ⟨p, site⟩
    cases site with
    | value => exact .value
    | randomness => exact .randomness
    | spend => exact .spend
    | k => exact .k
    | noteR => exact .noteR
    | ivkR => exact .ivkR
    | merkle => exact .merkle
    | note => exact .note
    | ivk => exact .ivk
    | chunk j => rw [Generators.le32_eq]; exact .chunk j

end Zcash.Primitives.Pallas.GroupHash
