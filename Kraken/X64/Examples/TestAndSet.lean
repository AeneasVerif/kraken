module

public import Kraken.X64.Semantics
import Kraken.X64.Parser
import all Kraken.Mem

/-!
Two threads run the same test-and-set on one lock word, and a schedule interleaves them. Mutual
exclusion holds if no schedule lets both threads take the lock.

Neither thread owns the lock word, so each access to it is a request, and the schedule serves one
request per turn. `xchg` with a memory operand is one `nonmem_rmw` request: no turn falls between
its read and its write. A load and then a store are two requests, with turns between them.
-/

open Kraken (Labels)
open Kraken.X64 Kraken.X64.Parser

public section

namespace Examples.X64.TestAndSet

/-- The address of the lock word, in neither thread's data memory. `0` means free. -/
def LOCK_ADDR : BitVec 64 := 0x1000

/-- A thread, stopped at its next request or finished. -/
abbrev Thread := Effects

/-- Serve a thread's next request to the lock word: the new lock word, and the thread stopped at
its following request. A finished thread has no request to serve. -/
def serve (lock : BitVec 64) : Thread → Option (BitVec 64 × Thread)
  | .require_read_access _ k | .require_write_access _ k | .require_exec_access _ k =>
    serve lock (k ())
  | .nonmem_load dmem addr 8 k =>
    if addr = LOCK_ADDR then some (lock, k (Int.toBytes 8 lock.toInt) dmem) else none
  | .nonmem_store dmem addr bs k =>
    if addr = LOCK_ADDR && bs.length == 8 then some (.ofInt 64 (Int.ofBytes bs), k dmem) else none
  | .nonmem_rmw dmem addr 64 op k =>
    if addr = LOCK_ADDR then some ((op lock).getD lock, k lock dmem) else none
  | _ => none

/-- Whether a finished thread took the lock: its test-and-set left the old lock word in `rax`. -/
def tookLock : Thread → Option Bool
  | .done s => some (s.data.regs.rax == 0)
  | _ => none

inductive ThreadId | A | B

/-- Run threads `a` and `b`: each entry of the schedule serves one request of the thread it
names. Whether each took the lock, if the schedule runs both to their end. -/
def interleave (lock : BitVec 64) (a b : Thread) : List ThreadId → Option (Bool × Bool)
  | [] => do return (← tookLock a, ← tookLock b)
  | .A :: schedule => (serve lock a).bind fun (lock, a) => interleave lock a b schedule
  | .B :: schedule => (serve lock b).bind fun (lock, b) => interleave lock a b schedule

local instance : Labels := ⟨fun _ => none⟩

/-- A thread about to run `prog`: `rdi` points at the lock word, and it owns no memory. -/
def thread (prog : Program) : Thread :=
  Directives.interp (prog.map (⟨·, 1⟩)) { regs := { rdi := .ofBitVec LOCK_ADDR } } 0
    fun pc s => .done ⟨s, pc⟩

/-- Both threads run `prog` under `schedule`, starting with the lock free. -/
def race (prog : Program) (schedule : List ThreadId) : Option (Bool × Bool) :=
  interleave 0 (thread prog) (thread prog) schedule

def xchgProg : Program := ⸨prog|
  movq $1, %rax
  xchgq %rax, (%rdi)⸩

def loadStoreProg : Program := ⸨prog|
  movq (%rdi), %rax
  movq $1, (%rdi)⸩

private theorem loadBytes_empty (a : BitVec 64) (n : Nat) (h : 0 < n) :
    Mem.loadBytes (∅ : DataMem) a n = none := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Mem.loadBytes, List.range_succ_eq_map, List.mapM_cons]

private theorem loadInt_empty (a : BitVec 64) (n : Nat) (h : 0 < n) :
    Mem.loadInt (∅ : DataMem) a n = none := by
  simp [Mem.loadInt, loadBytes_empty a n h]

attribute [local simp] race interleave serve thread Directives.interp Directive.interp Instr.interp
  Operation.interp MachineData.rmw MachineData.load MachineData.loadBytes MachineData.store
  MachineData.storeBytes MachineData.set MachineData.setReg RegOrMem.interp Operand.interp
  Kraken.Effects.rmw Kraken.Effects.loadBytes Kraken.Effects.storeBytes Kraken.require_access
  loadBytes_empty loadInt_empty Int.toBytes_length

/-- With `xchg`, the thread scheduled first takes the lock and the other does not. -/
theorem xchg_first_takes : race xchgProg [.A, .B] = some (true, false) := by
  simp +decide [xchgProg]

/-- With `xchg`, no schedule lets both threads take the lock. -/
theorem xchg_excludes (schedule : List ThreadId) : race xchgProg schedule ≠ some (true, true) := by
  rcases schedule with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> simp +decide [xchgProg]

/-- With a load and a store, both threads take the lock if both load before either stores. -/
theorem loadStore_does_not_exclude : race loadStoreProg [.A, .B, .A, .B] = some (true, true) := by
  simp +decide [loadStoreProg]

end Examples.X64.TestAndSet

end
