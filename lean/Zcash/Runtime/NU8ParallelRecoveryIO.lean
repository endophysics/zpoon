module

import all Init.System.ST
import all Init.System.IO
import all Zcash.Runtime.NU8Recovery
import all Zcash.Runtime.NU8ParallelWire
public import Zcash.Runtime.NU8ParallelWireIO

@[expose] public section
namespace Zcash.Runtime.NU8ParallelRecoveryIO
open Lean Zcash.Experimental.NU8 Acceptance Economics NU8ParallelPool NU8ParallelWire
open NU8ParallelWireIO (thenIO)

abbrev Raw := Except IO.Error IO.Process.Output
abbrev Result := Except Failure Replies
abbrev Row := Entry (Result × List Json)

@[no_expose] def worker (exe : String) (j : RecoveryJob) : IO Row :=
  NU8ParallelWire.recover exe j

def exchange (exe : String) (j : RecoveryJob) : IO Raw :=
  (IO.Process.output {cmd := "python3", args := #["-I", "-S", "tools/nu8_recovery_exchange.py",exe]}
    (some ((NU8Recovery.request j).compress ++ "\n"))).toBaseIO

/-- Only the subprocess result on the single original request is fixed.
The worker may return any refusal; allocation and logging must be available. -/
structure Native (exe : String) (j : RecoveryJob) (raw : Raw) : Prop where
  reply : ∀ s v t, exchange exe j s = .ok v t → v = raw
  available : ∀ s e t, worker exe j s ≠ .error e t

def interpret (j : RecoveryJob) (raw : Raw) : Result := do
  unless j.ready do throw (.operational "recovery source")
  if j.actions.isEmpty then return ⟨j,[],[]⟩
  if ((NU8Recovery.request j).compress ++ "\n").utf8ByteSize > 64 * 1024 * 1024 then
    throw (.operational "limit")
  let .ok run := raw | throw (.operational "capability")
  if run.exitCode != 0 || !run.stderr.isEmpty then
    throw (match run.exitCode.toNat with
      | 11 => .operational "capability" | 12 => .operational "timeout"
      | 14 => .operational "limit" | 16 => .provider "malformed recovery"
      | _ => .provider "recovery process")
  let .ok reply := Json.parse run.stdout | throw (.provider "malformed recovery")
  NU8Recovery.decode j reply

theorem reference {exe j raw log s r t} (law : Native exe j raw)
    (ran : NU8Recovery.collect exe j log s = .ok r t) : r = interpret j raw := by
  unfold NU8Recovery.collect at ran
  unfold interpret
  split at ran <;> rename_i ready
  · simp only [ready,↓reduceIte]
    split at ran <;> rename_i nonempty
    · cases ran; rw [ite_eq_left nonempty]; rfl
    simp only [nonempty]
    dsimp only at ran
    split at ran <;> rename_i fits
    · cases ran; rw [ite_eq_left fits]; rfl
    simp only [fits,↓reduceIte]
    obtain ⟨v,u,h,ran⟩ := thenIO ran
    rw [← law.reply _ _ _ h]
    cases v with
    | error => cases ran; rfl
    | ok run =>
      obtain ⟨_,_,_,ran⟩ := thenIO ran
      simp only [Bool.false_eq_true,↓reduceIte]
      split at ran <;> rename_i exit
      · cases ran; rw [ite_eq_left exit]; rfl
      rw [ite_eq_right exit]
      cases parsed : Json.parse run.stdout <;> simp only [parsed] at ran <;> cases ran <;> rfl
  · cases ran; simp only [ready]; rfl

private theorem task {exe j raw s r t} (law : Native exe j raw)
    (ran : (NU8ParallelWire.recover exe j).toBaseIO s = ⟨r,t⟩) :
    ∃ row : Row, r = .ok row ∧ row.value.1 = interpret j raw ∧
      row.operations = if (interpret j raw).isOk then j.actions.length else 0 := by
  cases h : NU8ParallelWire.recover exe j s with
  | error e w => exact False.elim (law.available _ _ _ h)
  | ok row w =>
    simp only [EIO.toBaseIO,h] at ran
    cases ran
    unfold NU8ParallelWire.recover NU8ParallelWire.recoverUsing at h
    obtain ⟨_,_,_,h⟩ := thenIO h
    obtain ⟨v,_,call,h⟩ := thenIO h
    obtain ⟨_,_,_,h⟩ := thenIO h
    cases h
    exact ⟨_,rfl,reference law call,by rw [← reference law call]⟩

/-- Absent and unsupported jobs bypass the pool. Otherwise a single issued
slot is joined, including an operational process refusal. -/
inductive Entered (pool : Pool) (exe : String) (j : RecoveryJob) (raw : Raw) : List Row → Prop where
  | absent (skip : (!j.ready || j.actions.isEmpty) = true) : Entered pool exe j raw []
  | one {row : Row} (live : (!j.ready || j.actions.isEmpty) = false)
      (actual : Produced pool "recovery" [j] (worker exe) (16 * 1024 * 1024) (.ok [row.value]) [.ok row])
      (wave : NU8ParallelResults.Recorded pool "recovery" [j] (worker exe) (16 * 1024 * 1024) [row])
      (value : row.value.1 = interpret j raw)
      (ops : row.operations = if (interpret j raw).isOk then j.actions.length else 0) :
    Entered pool exe j raw [row]

theorem scheduled {pool : Pool} {exe j raw log s r t} (law : Native exe j raw)
    (handles : Handles) (positive : 0 < pool.plan.owner.limits.workers)
    (ran : recovery pool exe j log s = .ok r t) :
    r = interpret j raw ∧ ∃ rows, Entered pool exe j raw rows := by
  unfold recovery recoveryUsing at ran
  obtain ⟨_,_,_,ran⟩ := thenIO ran
  cases skip : (!j.ready || j.actions.isEmpty) with
  | true =>
    simp only [skip,↓reduceIte] at ran
    exact ⟨reference law ran,[],.absent skip⟩
  | false =>
    simp only [skip,Bool.false_eq_true,↓reduceIte] at ran
    obtain ⟨out,_,loop,ran⟩ := thenIO ran
    obtain ⟨waves,final,ledger,summary,done⟩ := run_with_ledger handles positive loop
    generalize rowsEq : waves.flatten.map (fun e => e.reply.reply) = raws at done
    cases raws with
    | nil => rcases done.drained with h|h <;> contradiction
    | cons val tail =>
      have size := done.size
      have empty : tail = [] := by simpa using size
      subst tail
      obtain ⟨j',hj,u,w,exec⟩ := done.slot 0 val rfl
      cases hj
      obtain ⟨row,rfl,good,ops⟩ := task law exec
      have eq : out = .ok [row.value] := done.result
      subst out
      obtain ⟨_,_,_,ran⟩ := thenIO ran
      cases ran
      exact ⟨good,[row],.one skip done ⟨_,_,_,_,_,ledger,summary,rowsEq⟩ good ops⟩

end Zcash.Runtime.NU8ParallelRecoveryIO
