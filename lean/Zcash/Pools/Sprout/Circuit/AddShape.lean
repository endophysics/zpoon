module

public import Zcash.Pools.Sprout.Circuit.Add

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.UInt32

theorem addmany_shape (xs : List UInt32) (hmin : 2 ≤ xs.length) (hmax : xs.length ≤ 10) :
    MultiEq.ShapeEq (addmany xs hmin hmax) (addmany xs hmin hmax) := by
  have shape (n : Nat) (hn : 32 ≤ n) : MultiEq.ShapeEq (addBits xs n hn) (addBits xs n hn) := by
    have hc : Program.ShapeEq (carries xs n) (carries xs n) := by
      unfold carries
      exact Bit.ofFnM_shape fun _ => Bit.alloc_shape _ _
    exact (MultiEq.ShapeEq.lift hc).bind fun v =>
      (MultiEq.ShapeEq.admit (sumLane xs v)).bind fun _ => MultiEq.ShapeEq.pure (lowWord v hn)
  unfold addmany
  split
  · exact MultiEq.ShapeEq.pure _
  · exact shape _ _

theorem addmany_primaryCount (s : Build) (q : MultiEq) (xs : List UInt32)
    (hmin : 2 ≤ xs.length) (hmax : xs.length ≤ 10) :
    (MultiEq.exec (addmany xs hmin hmax) s q).2.primaryCount = s.primaryCount := by
  have primary (n : Nat) (hn : 32 ≤ n) :
      (MultiEq.exec (addBits xs n hn) s q).2.primaryCount = s.primaryCount := by
    simp only [addBits, MultiEq.exec_bind, MultiEq.exec_pure, MultiEq.exec_lift, MultiEq.admit_primaryCount]
    exact Bit.ofFnM_primaryCount (fun _ t => Bit.alloc_primaryCount t _) s
  unfold addmany
  split
  · rfl
  · exact primary _ _

end Zcash.Pools.Sprout.Circuit.UInt32
