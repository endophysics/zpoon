module

public import Zcash.Experimental.NU8.Resources.WalkSizes
public import Zcash.Experimental.NU8.Resources.WalkConsume

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.LookupWork
open Zcash.Types Zcash.Network.Historical

/-- Count actual visited key comparators during the parent duplicate tests,
both transaction identity guards, and UTXO spends. Price *key width* at
each comparator, not each map operation. No assertion about rotations,
update paths, instruction count or the number of bits the CPU examined. -/
structure Run (α : Type) where
  result : Except Coins.ResolverError α
  bits : Nat

def load (co : Consensus) (cut : Fees.Cut) : List (OutPoint × Coins.Coin) → Run Coins.Table
  | [] => ⟨.ok ∅,0⟩
  | (key,coin) :: xs =>
    if Coins.LocalEntry co cut key coin then
      let r := load co cut xs
      match r.result with
      | .error e => ⟨.error e,r.bits⟩
      | .ok table =>
        let tested := WalkTree.lookupMap table key
        ⟨if tested.result = none then .ok (table.insert key coin) else .error .parent,
          r.bits + 288 * tested.comparisons⟩
    else ⟨.error .parent,0⟩

theorem load_result (co : Consensus) (cut : Fees.Cut) (xs) :
    (load co cut xs).result = Coins.load co cut xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨key,c⟩ := x
    simp only [load,Coins.load,ih,WalkTree.lookupMap_result]
    split
    · cases Coins.load co cut xs <;> rfl
    · rfl

theorem load_bound (co : Consensus) (cut : Fees.Cut) (xs) :
    (load co cut xs).bits ≤ xs.length * (288 * xs.length) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨key,c⟩ := x
    rw [load,List.length_cons,Nat.succ_mul xs.length]
    have base := Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 288 (Nat.le_succ xs.length)))
    split
    · dsimp only
      split
      · exact Nat.le_trans base (Nat.le_add_right ..)
      · rename_i table reached
        rw [load_result] at reached
        have lim := Nat.le_trans (WalkTree.lookupMap_bound table key) (WalkSizes.load_size _ _ _ _ reached)
        exact Nat.add_le_add base (Nat.mul_le_mul_left _ (Nat.le_trans lim (Nat.le_succ _)))
    · exact Nat.zero_le _

def frame (co : Consensus) (h i : Nat) (parent seen : Coins.Ids) (t : Coins.Table)
    (f : Coins.Frame) : Run (Coins.Resolved × Coins.Table) :=
  let first := 256 * (WalkTree.containsSet seen f.txid).comparisons
  if f.txid ∈ seen then ⟨.error (.rule (.transaction i .duplicate)),first⟩ else
  let keys := first + 256 * (WalkTree.containsSet parent f.txid).comparisons
  if f.txid ∈ parent then ⟨.error (.rule (.transaction i .overwrite)),keys⟩
  else if ¬ Coins.Shape i f then ⟨.error (.rule (.transaction i .shape)),keys⟩
  else if ¬ Coins.OutputDomain co f then ⟨.error (.rule (.output i none)),keys⟩
  else
    let r := WalkConsume.consume co h i 0 t f.inputs
    let bits := keys + 288 * r.comparisons
    match r.result with
    | .error e => ⟨.error e,bits⟩
    | .ok (mid,cs) =>
      let row : Coins.Resolved := ⟨f,cs⟩
      if ¬ Coins.SpendPolicy co row then ⟨.error (.rule (.transaction i .coinbaseSpend)),bits⟩ else
      ⟨(Coins.install h f 0 f.outputs mid).map (fun u => (row,u)),bits⟩

private theorem frame_bound (co h i parent seen t f) :
    (frame co h i parent seen t f).bits ≤
      256 * seen.size + 256 * parent.size + 288 * (f.inputs.length * t.size) ∧
    ∀ r u, (frame co h i parent seen t f).result = .ok (r,u) → u.size ≤ t.size + f.outputs.length := by
  have p := WalkTree.containsSet_bound seen f.txid
  have q := WalkTree.containsSet_bound parent f.txid
  have k := WalkConsume.consume_bound co h i 0 t f.inputs
  simp only [frame]
  split
  · exact ⟨by dsimp; omega,by intros; contradiction⟩
  split
  · exact ⟨by dsimp; omega,by intros; contradiction⟩
  split
  · exact ⟨by dsimp; omega,by intros; contradiction⟩
  split
  · exact ⟨by dsimp; omega,by intros; contradiction⟩
  cases hc : (WalkConsume.consume co h i 0 t f.inputs).result with
  | error => exact ⟨by dsimp; omega,by intros; contradiction⟩
  | ok pair =>
    obtain ⟨mid,cs⟩ := pair
    rw [WalkConsume.consume_result] at hc
    have midSize := WalkSizes.consume_size co h i 0 f.inputs t mid cs hc
    dsimp only
    split
    · exact ⟨by dsimp; omega,by intros; contradiction⟩
    refine ⟨by dsimp; omega,?_⟩
    cases hi : Coins.install h f 0 f.outputs mid with
    | error => intro r u eq; cases eq
    | ok next =>
      have hn := WalkSizes.install_size h f 0 f.outputs mid next hi
      intro r u eq
      cases eq
      omega

abbrev Reader := Coins.Occurrence → Except Coins.FrameError Coins.Frame

def walk (co : Consensus) (h : Nat) (read : Reader) (parent : Coins.Ids) :
    Nat → Coins.Ids → Coins.Table → List Coins.Occurrence → Run (List Coins.Resolved × Coins.Table)
  | _,_,t,[] => ⟨.ok ([],t),0⟩
  | i,seen,t,x :: xs =>
    if x.ordinal ≠ i then ⟨.error (.order i x.ordinal),0⟩ else
    match read x with
    | .error e => ⟨.error (.frame i e),0⟩
    | .ok f =>
      let step := frame co h i parent seen t f
      match step.result with
      | .error e => ⟨.error e,step.bits⟩
      | .ok (r,u) =>
        let tail := walk co h read parent (i+1) (seen.insert f.txid) u xs
        ⟨tail.result.map (fun (rows,last) => (r :: rows,last)),step.bits + tail.bits⟩

theorem walk_result (co h read parent i seen t xs) :
    (walk co h read parent i seen t xs).result = Coins.walk co h read parent i seen t xs := by
  induction xs generalizing i seen t with
  | nil => rfl
  | cons x xs ih =>
    simp only [walk,Coins.walk,frame,WalkConsume.consume_result,Fees.enforce,bind,Except.bind,
      Except.mapError]
    by_cases ord : x.ordinal = i <;> simp only [ne_eq,ord,not_true_eq_false,not_false_eq_true,↓reduceIte]
    · cases read x with
      | error => rfl
      | ok f =>
        by_cases a : f.txid ∈ seen
        · simp [a]
        by_cases b : f.txid ∈ parent
        · simp [a,b]
        by_cases c : Coins.Shape i f
        · by_cases d : Coins.OutputDomain co f
          · simp only [a,b,c,d,not_false_eq_true,not_true_eq_false,↓reduceIte]
            cases Coins.consume co h i 0 t f.inputs with
            | error => rfl
            | ok pair =>
              obtain ⟨mid,coins⟩ := pair
              by_cases p : Coins.SpendPolicy co ⟨f,coins⟩
              · simp only [p,not_true_eq_false,↓reduceIte]
                cases Coins.install h f 0 f.outputs mid with
                | error => rfl
                | ok next =>
                  simp only [Except.map,ih]
                  cases Coins.walk co h read parent (i+1) (seen.insert f.txid) next xs <;> rfl
              · simp [p]
          · simp [a,b,c,d]
        · simp [a,b,c]

/-- Limit on live keys uses all output slots, before knowing spend success.
An insert over a duplicate key grows neither tree by more than one. -/
def capacity (depth slots entries : Nat) := (2 * entries + slots) * (288 * depth)

theorem walk_bound (co h read parent i seen t xs depth)
    (space : t.size + seen.size + parent.size + xs.length + WalkCoins.slots read xs ≤ depth) :
    (walk co h read parent i seen t xs).bits ≤ capacity depth (WalkCoins.slots read xs) xs.length := by
  induction xs generalizing i seen t with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [walk]
    split
    · exact Nat.zero_le _
    cases src : read x with
    | error => exact Nat.zero_le _
    | ok f =>
      have step := frame_bound co h i parent seen t f
      simp only [WalkCoins.slots,src,List.length_cons] at space ⊢
      change t.size + seen.size + parent.size + (xs.length + 1) +
        (2 * f.inputs.length + f.outputs.length + WalkCoins.slots read xs) ≤ depth at space
      have cmp := Nat.mul_le_mul_left (288 * f.inputs.length) (show t.size ≤ depth by omega)
      have head : (frame co h i parent seen t f).bits ≤ (2 + 2 * f.inputs.length + f.outputs.length) * (288 * depth) := by
        rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 f.inputs.length,Nat.mul_left_comm f.inputs.length 288]
        simp only [Nat.mul_assoc] at cmp
        omega
      have sum : capacity depth (2 * f.inputs.length + f.outputs.length + WalkCoins.slots read xs) (xs.length + 1) =
          (2 + 2 * f.inputs.length + f.outputs.length) * (288 * depth) + capacity depth (WalkCoins.slots read xs) xs.length := by
        unfold capacity
        rw [← Nat.add_mul]
        congr 1
        omega
      rw [sum]
      split
      · exact Nat.le_trans head (Nat.le_add_right ..)
      · rename_i r u ok
        have hu := step.2 r u ok
        have hs := Std.TreeSet.size_insert_le (t := seen) (k := f.txid)
        exact Nat.add_le_add head (ih _ _ _ (by omega))

def budget (q : Coins.Request) :=
  let n := q.parent.entries.length
  let slots := WalkCoins.slots (Coins.readFrame q.parameters) q.transactions
  let depth := n + (Coins.retainedIds q.parent).size + q.transactions.length + slots
  n * (288 * n) + capacity depth slots q.transactions.length

def run (co : Consensus) (q : Coins.Request) : Run (List Coins.Resolved × Coins.Table) :=
  let cut := q.parent.economics.cut
  let r := load co cut q.parent.entries
  match r.result with
  | .error e => ⟨.error e,r.bits⟩
  | .ok t =>
    let x := walk co cut.height (Coins.readFrame q.parameters) (Coins.retainedIds q.parent) 0 ∅ t q.transactions
    ⟨x.result,r.bits + x.bits⟩

theorem bound (co q) :
    (run co q).result = (WalkCoins.loaded co q.parent.economics.cut (Coins.readFrame q.parameters)
      q.parent q.transactions).result ∧ (run co q).bits ≤ budget q := by
  have h := load_bound co q.parent.economics.cut q.parent.entries
  simp only [run,budget,WalkCoins.loaded_result,← load_result,bind,Except.bind]
  cases eq : (load co q.parent.economics.cut q.parent.entries).result with
  | error => exact ⟨rfl,Nat.le_trans h (Nat.le_add_right ..)⟩
  | ok t =>
    rw [load_result] at eq
    have sz := WalkSizes.load_size _ _ _ _ eq
    exact ⟨walk_result ..,Nat.add_le_add h (walk_bound _ _ _ _ _ _ _ _ _ (by simp; omega))⟩

end Zcash.Experimental.NU8.Resources.LookupWork
