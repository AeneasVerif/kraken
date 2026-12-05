/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.FrameLemmas
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Concrete VM Refinement & Lock-Step Simulation (`LeanQbe.T.FastInterp.VMLemmas`)

Proofs (`<= std3`, zero FFI, strict module imports, never assuming `USize.size = 2^64`):
- `Prog.closed`: decidable check that no function falls through past `[entry, entry + codeLen)`.
- `StackRel`, `StateRel`: lock-step simulation invariant relating `AVM.State` and `VM.State`
  (`MemRefines` at `base = 0`, `FrameRel`, `StackRel`, `mem.size < USize.size`, `Prog.closed`).
- `stepSafe_eq_dstep` and `stepSafe_sim` (factored by instruction family).
- `vm_refines`: total-correctness refinement from `AVM.run P n a = .done rs m'` to
  `∃ (hs : VM.SafeHalts P c), VM.runSafe ... hs = (rs', mem')` with `rs' = rs ∧ MemRefines mem' m'`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. Function Code-Range Closure (`Prog.closed`) & `Prog.wf` Helpers -/

/-- Instructions that never fall through to `pc + 1`. -/
@[expose] public def Instr.isTerminator : Instr → Bool
  | .jmp _ | .ret _ | .trap => true
  | _ => false

/-- Check that `fn`'s last instruction is a terminator (`jmp` / `ret` / `trap`), so sequential
execution cannot fall off the end of `[fn.entry, fn.entry + fn.codeLen)`. -/
@[expose] public def FnInfo.closed (code : Array Instr) (fn : FnInfo) : Bool :=
  match code[fn.entry.toNat + fn.codeLen.toNat - 1]? with
  | some ins => ins.isTerminator
  | none => false

/-- Decidable check that every function in `P` ends with a terminator. -/
@[expose] public def Prog.closed (P : Prog) : Bool :=
  P.fns.all (FnInfo.closed P.code)

private theorem array_all_mem {α : Type} {xs : Array α} {p : α → Bool}
    (h : xs.all p = true) {x : α} (hx : x ∈ xs.toList) : p x = true := by
  have hl : xs.toList.all p = true := by simpa [Array.all_toList] using h
  exact List.all_eq_true.mp hl x hx

private theorem prog_wf_fn_props {P : Prog} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) :
    P.code.size < 2 ^ 32 ∧
    0 < fn.codeLen.toNat ∧
    fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size ∧
    fn.arity.toNat ≤ fn.numSlots.toNat ∧
    wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true := by
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true] at hwf
  obtain ⟨⟨⟨⟨_, hcsz⟩, _⟩, _⟩, hall⟩ := hwf
  have hfn_wf := array_all_mem hall hfn
  simp only [Bool.and_eq_true] at hfn_wf
  obtain ⟨⟨⟨hlen, hbound⟩, har⟩, hwfr⟩ := hfn_wf
  exact ⟨decide_eq_true_eq.mp hcsz, decide_eq_true_eq.mp hlen,
    decide_eq_true_eq.mp hbound, decide_eq_true_eq.mp har, hwfr⟩

private theorem prog_closed_fn {P : Prog} {fn : FnInfo}
    (hclosed : P.closed = true) (hfn : fn ∈ P.fns.toList) :
    FnInfo.closed P.code fn = true :=
  array_all_mem hclosed hfn

private theorem wfRange_getElem {code : Array Instr} {fns : Array FnInfo} {fn : FnInfo} :
    ∀ (start count pc : Nat),
      wfRange code fns fn start count = true →
      start ≤ pc → pc < start + count →
      ∃ ins, code[pc]? = some ins ∧ ins.wf fns fn = true
  | _, 0, _, _, hle, hlt => by omega
  | start, k + 1, pc, hwfr, hle, hlt => by
    unfold wfRange at hwfr
    cases hget : code[start]? with
    | none => simp [hget] at hwfr
    | some ins =>
      simp only [hget, Bool.and_eq_true] at hwfr
      by_cases heq : pc = start
      · subst heq; exact ⟨ins, hget, hwfr.1⟩
      · exact wfRange_getElem (start + 1) k pc hwfr.2 (by omega) (by omega)

private theorem closed_next_in_range {P : Prog} {fn : FnInfo} {pc : Nat} {ins : Instr}
    (hclosed : FnInfo.closed P.code fn = true)
    (hlen : 0 < fn.codeLen.toNat)
    (_hle : fn.entry.toNat ≤ pc) (hlt : pc < fn.entry.toNat + fn.codeLen.toNat)
    (hget : P.code[pc]? = some ins) (hnot : ins.isTerminator = false) :
    pc + 1 < fn.entry.toNat + fn.codeLen.toNat := by
  by_cases hlt' : pc + 1 < fn.entry.toNat + fn.codeLen.toNat
  · exact hlt'
  · have heq : pc = fn.entry.toNat + fn.codeLen.toNat - 1 := by omega
    unfold FnInfo.closed at hclosed
    rw [← heq, hget] at hclosed
    simp [hnot] at hclosed

private theorem pc_add_one_toNat {P : Prog} {pc : USize}
    (hlt : pc.toNat < P.code.size) (hcsz : P.code.size < 2 ^ 32) :
    (pc + 1).toNat = pc.toNat + 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hlt1 : 1 < 2 ^ System.Platform.numBits := by omega
  have hltp : pc.toNat + 1 < 2 ^ System.Platform.numBits := by
    have hpc : pc.toNat < USize.size := pc.toBitVec.isLt
    omega
  have h1 : (1 : USize).toNat = 1 := by
    rw [USize.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt]
  simpa [USize.size] using hltp

/-! ## 2. `StackRel` and `StateRel` -/

/-- Lock-step relation between abstract call stack and concrete `VM.SavedFrame` stack,
indexed by the active callee's `retCount`. -/
@[expose] public def StackRel (P : Prog) : Nat → List AVM.SavedFrame → List VM.SavedFrame → Prop
  | _, [], [] => True
  | rCnt, as :: astk, cs :: cstk =>
    cs.pc.toNat = as.pc ∧
    cs.retCount.toNat = as.retCount ∧
    cs.retBase = as.retBase ∧
    ∃ fn ∈ P.fns.toList,
      FrameRel fn.numSlots as.frame cs.lo cs.hi ∧
      fn.entry.toNat ≤ as.pc ∧
      as.pc < fn.entry.toNat + fn.codeLen.toNat ∧
      as.retCount = fn.retCount.toNat ∧
      as.retBase.toNat + rCnt ≤ fn.numSlots.toNat ∧
      StackRel P as.retCount astk cstk
  | _, _, _ => False

/-- Lock-step state invariant relating `AVM.State` and `VM.State` at `base = 0`. -/
@[expose] public def StateRel (P : Prog) (a : AVM.State) (c : VM.State) : Prop :=
  P.closed = true ∧
  a.pc = c.pc.toNat ∧
  c.mem.size < USize.size ∧
  MemRefines c.mem a.mem ∧
  a.retCount = c.retCount.toNat ∧
  (∃ fn ∈ P.fns.toList,
    FrameRel fn.numSlots a.frame c.lo c.hi ∧
    fn.entry.toNat ≤ a.pc ∧
    a.pc < fn.entry.toNat + fn.codeLen.toNat ∧
    a.retCount = fn.retCount.toNat) ∧
  StackRel P a.retCount a.stk c.stk

/-! ## 3. Per-Family Step Simulation Helpers -/

private theorem stateRel_next_frame {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList)
    (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {d : Slot} (hd : d.toNat < fn.numSlots.toNat) (v : UInt64)
    (hslot : Frame.SlotOk c.hi d) (hhi : c.hi.size < USize.size) :
    let p := Frame.set c.lo c.hi d v hslot hhi
    StateRel P
      { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v }
      ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩ := by
  obtain ⟨hclosed, hapc, hmem, href, har, _, hstk⟩ := hrel
  have ⟨hcsz, hlen, hbound, _, _⟩ := prog_wf_fn_props hwf hfn
  have hpc_lt : c.pc.toNat < P.code.size := by omega
  have hpc1 := pc_add_one_toNat hpc_lt hcsz
  have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget hnot
  refine ⟨hclosed, ?_, hmem, href, har, ?_, hstk⟩
  · dsimp only; rw [hpc1, hapc]
  · refine ⟨fn, hfn, hfr.set hd v hslot hhi, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩

private theorem sim_const {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    (d : Slot) (imm : UInt64) (hget : P.code[a.pc]? = some (Instr.movI d imm))
    (hd : d.toNat < fn.numSlots.toNat) :
    ∃ hslot : Frame.SlotOk c.hi d,
      let p := Frame.set c.lo c.hi d imm hslot hfr.hi_lt_usize
      AVM.dstep P (Instr.movI d imm).sem a =
        .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d imm } ∧
      StateRel P
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d imm }
        ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩ := by
  have hslot := hfr.slotOk hd
  refine ⟨hslot, rfl, stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd imm hslot _⟩

private theorem sim_un {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {d slotA : Slot} {f : UInt64 → UInt64}
    (hsem : ins.sem = .un f d slotA)
    (hd : d.toNat < fn.numSlots.toNat) (ha : slotA.toNat < fn.numSlots.toNat) :
    ∃ (hdOk : Frame.SlotOk c.hi d) (haOk : Frame.SlotOk c.hi slotA),
      let va := Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize
      let p := Frame.set c.lo c.hi d (f va) hdOk hfr.hi_lt_usize
      AVM.dstep P ins.sem a =
        .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va) } ∧
      StateRel P
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va) }
        ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩ := by
  have hdOk := hfr.slotOk hd
  have haOk := hfr.slotOk ha
  refine ⟨hdOk, haOk, ?_, ?_⟩
  · rw [hsem]; unfold AVM.dstep; rw [hfr.get ha haOk hfr.hi_lt_usize]
  · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget hnot hd _ hdOk _

private theorem sim_bin {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {d slotA slotB : Slot} {f : UInt64 → UInt64 → UInt64}
    (hsem : ins.sem = .bin f d slotA slotB)
    (hd : d.toNat < fn.numSlots.toNat)
    (ha : slotA.toNat < fn.numSlots.toNat)
    (hb : slotB.toNat < fn.numSlots.toNat) :
    ∃ (hdOk : Frame.SlotOk c.hi d) (haOk : Frame.SlotOk c.hi slotA)
      (hbOk : Frame.SlotOk c.hi slotB),
      let va := Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize
      let vb := Frame.get c.lo c.hi slotB hbOk hfr.hi_lt_usize
      let p := Frame.set c.lo c.hi d (f va vb) hdOk hfr.hi_lt_usize
      AVM.dstep P ins.sem a =
        .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va vb) } ∧
      StateRel P
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va vb) }
        ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩ := by
  have hdOk := hfr.slotOk hd
  have haOk := hfr.slotOk ha
  have hbOk := hfr.slotOk hb
  refine ⟨hdOk, haOk, hbOk, ?_, ?_⟩
  · rw [hsem]; unfold AVM.dstep
    rw [hfr.get ha haOk hfr.hi_lt_usize, hfr.get hb hbOk hfr.hi_lt_usize]
  · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget hnot hd _ hdOk _

private theorem sim_binI {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {d slotA : Slot} {imm : UInt64} {f : UInt64 → UInt64 → UInt64}
    (hsem : ins.sem = .binI f d slotA imm)
    (hd : d.toNat < fn.numSlots.toNat) (ha : slotA.toNat < fn.numSlots.toNat) :
    ∃ (hdOk : Frame.SlotOk c.hi d) (haOk : Frame.SlotOk c.hi slotA),
      let va := Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize
      let p := Frame.set c.lo c.hi d (f va imm) hdOk hfr.hi_lt_usize
      AVM.dstep P ins.sem a =
        .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va imm) } ∧
      StateRel P
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va imm) }
        ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩ := by
  have hdOk := hfr.slotOk hd
  have haOk := hfr.slotOk ha
  refine ⟨hdOk, haOk, ?_, ?_⟩
  · rw [hsem]; unfold AVM.dstep; rw [hfr.get ha haOk hfr.hi_lt_usize]
  · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget hnot hd _ hdOk _

private theorem sim_bin2 {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {d0 d1 slotA slotB : Slot} {f : UInt64 → UInt64 → UInt64 × UInt64}
    (hsem : ins.sem = .bin2 f d0 d1 slotA slotB)
    (hd0 : d0.toNat < fn.numSlots.toNat) (hd1 : d1.toNat < fn.numSlots.toNat)
    (ha : slotA.toNat < fn.numSlots.toNat) (hb : slotB.toNat < fn.numSlots.toNat) :
    ∃ (hd0Ok : Frame.SlotOk c.hi d0) (hd1Ok : Frame.SlotOk c.hi d1)
      (haOk : Frame.SlotOk c.hi slotA) (hbOk : Frame.SlotOk c.hi slotB),
      let va := Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize
      let vb := Frame.get c.lo c.hi slotB hbOk hfr.hi_lt_usize
      let r := f va vb
      let p1 := Frame.set c.lo c.hi d0 r.1 hd0Ok hfr.hi_lt_usize
      let hd1' : Frame.SlotOk p1.2 d1 := fun hs =>
        (Frame.set_size c.lo c.hi d0 r.1 hd0Ok hfr.hi_lt_usize) ▸ hd1Ok hs
      let hhi1 : p1.2.size < USize.size :=
        (Frame.set_size c.lo c.hi d0 r.1 hd0Ok hfr.hi_lt_usize) ▸ hfr.hi_lt_usize
      let p2 := Frame.set p1.1 p1.2 d1 r.2 hd1' hhi1
      AVM.dstep P ins.sem a =
        .next { a with
          pc := a.pc + 1
          frame := AVM.frameSet (AVM.frameSet a.frame d0 r.1) d1 r.2 } ∧
      StateRel P
        { a with
          pc := a.pc + 1
          frame := AVM.frameSet (AVM.frameSet a.frame d0 r.1) d1 r.2 }
        ⟨c.pc + 1, p2.1, p2.2, c.mem, c.stk, c.retCount⟩ := by
  have hd0Ok := hfr.slotOk hd0
  have hd1Ok := hfr.slotOk hd1
  have haOk := hfr.slotOk ha
  have hbOk := hfr.slotOk hb
  refine ⟨hd0Ok, hd1Ok, haOk, hbOk, ?_, ?_⟩
  · rw [hsem]; unfold AVM.dstep
    rw [hfr.get ha haOk hfr.hi_lt_usize, hfr.get hb hbOk hfr.hi_lt_usize]
  · obtain ⟨hclosed, hapc, hmem, href, har, _, hstk⟩ := hrel
    have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
    have hpc_lt : c.pc.toNat < P.code.size := by omega
    have hpc1 := pc_add_one_toNat hpc_lt hcsz
    have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget hnot
    have hfr1 := hfr.set hd0 (f (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize)
      (Frame.get c.lo c.hi slotB hbOk hfr.hi_lt_usize)).1 hd0Ok hfr.hi_lt_usize
    have hfr2 := hfr1.set hd1 (f (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize)
      (Frame.get c.lo c.hi slotB hbOk hfr.hi_lt_usize)).2
      (fun hs => (Frame.set_size c.lo c.hi d0 _ hd0Ok hfr.hi_lt_usize) ▸ hd1Ok hs)
      ((Frame.set_size c.lo c.hi d0 _ hd0Ok hfr.hi_lt_usize) ▸ hfr.hi_lt_usize)
    refine ⟨hclosed, ?_, hmem, href, har, ?_, hstk⟩
    · dsimp only; rw [hpc1, hapc]
    · exact ⟨fn, hfn, hfr2, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩

private theorem sim_tern2 {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {d0 d1 slotA slotB slotC : Slot} {f : UInt64 → UInt64 → UInt64 → UInt64 × UInt64}
    (hsem : ins.sem = .tern2 f d0 d1 slotA slotB slotC)
    (hd0 : d0.toNat < fn.numSlots.toNat) (hd1 : d1.toNat < fn.numSlots.toNat)
    (ha : slotA.toNat < fn.numSlots.toNat) (hb : slotB.toNat < fn.numSlots.toNat)
    (hc : slotC.toNat < fn.numSlots.toNat) :
    ∃ (hd0Ok : Frame.SlotOk c.hi d0) (hd1Ok : Frame.SlotOk c.hi d1)
      (haOk : Frame.SlotOk c.hi slotA) (hbOk : Frame.SlotOk c.hi slotB)
      (hcOk : Frame.SlotOk c.hi slotC),
      let va := Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize
      let vb := Frame.get c.lo c.hi slotB hbOk hfr.hi_lt_usize
      let vc := Frame.get c.lo c.hi slotC hcOk hfr.hi_lt_usize
      let r := f va vb vc
      let p1 := Frame.set c.lo c.hi d0 r.1 hd0Ok hfr.hi_lt_usize
      let hd1' : Frame.SlotOk p1.2 d1 := fun hs =>
        (Frame.set_size c.lo c.hi d0 r.1 hd0Ok hfr.hi_lt_usize) ▸ hd1Ok hs
      let hhi1 : p1.2.size < USize.size :=
        (Frame.set_size c.lo c.hi d0 r.1 hd0Ok hfr.hi_lt_usize) ▸ hfr.hi_lt_usize
      let p2 := Frame.set p1.1 p1.2 d1 r.2 hd1' hhi1
      AVM.dstep P ins.sem a =
        .next { a with
          pc := a.pc + 1
          frame := AVM.frameSet (AVM.frameSet a.frame d0 r.1) d1 r.2 } ∧
      StateRel P
        { a with
          pc := a.pc + 1
          frame := AVM.frameSet (AVM.frameSet a.frame d0 r.1) d1 r.2 }
        ⟨c.pc + 1, p2.1, p2.2, c.mem, c.stk, c.retCount⟩ := by
  have hd0Ok := hfr.slotOk hd0
  have hd1Ok := hfr.slotOk hd1
  have haOk := hfr.slotOk ha
  have hbOk := hfr.slotOk hb
  have hcOk := hfr.slotOk hc
  refine ⟨hd0Ok, hd1Ok, haOk, hbOk, hcOk, ?_, ?_⟩
  · rw [hsem]; unfold AVM.dstep
    rw [hfr.get ha haOk hfr.hi_lt_usize, hfr.get hb hbOk hfr.hi_lt_usize,
      hfr.get hc hcOk hfr.hi_lt_usize]
  · obtain ⟨hclosed, hapc, hmem, href, har, _, hstk⟩ := hrel
    have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
    have hpc_lt : c.pc.toNat < P.code.size := by omega
    have hpc1 := pc_add_one_toNat hpc_lt hcsz
    have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget hnot
    let r := f (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize)
      (Frame.get c.lo c.hi slotB hbOk hfr.hi_lt_usize)
      (Frame.get c.lo c.hi slotC hcOk hfr.hi_lt_usize)
    have hfr1 := hfr.set hd0 r.1 hd0Ok hfr.hi_lt_usize
    have hfr2 := hfr1.set hd1 r.2
      (fun hs => (Frame.set_size c.lo c.hi d0 r.1 hd0Ok hfr.hi_lt_usize) ▸ hd1Ok hs)
      ((Frame.set_size c.lo c.hi d0 r.1 hd0Ok hfr.hi_lt_usize) ▸ hfr.hi_lt_usize)
    refine ⟨hclosed, ?_, hmem, href, har, ?_, hstk⟩
    · dsimp only; rw [hpc1, hapc]
    · exact ⟨fn, hfn, hfr2, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩

/-! ## 4. Memory Load / Store Simulation Helpers -/

private theorem addr_toUSize_toNat {addr : UInt64} {sz k : Nat}
    (hk : 1 ≤ k) (hfit : addr.toBitVec.toNat + k ≤ sz) (hsz : sz < USize.size) :
    addr.toUSize.toNat = addr.toBitVec.toNat ∧
    addr.toUSize.toNat + (k - 1) < sz := by
  have h1 : addr.toNat = addr.toBitVec.toNat := rfl
  have hlt : addr.toNat < USize.size := by omega
  have hto : addr.toUSize.toNat = addr.toNat := by
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hlt]
  exact ⟨hto.trans h1, by omega⟩

private theorem memLoad_bytes_spec {c_mem : ByteArray} {m : Mem 64} {k : Nat}
    {addr mask v : UInt64} (hk : 1 ≤ k) (hmem : c_mem.size < USize.size)
    (href : MemRefines c_mem m)
    (hload : AVM.memLoad m k false addr mask = some v) :
    ∃ bs, m.loadBytes addr.toBitVec k = some bs ∧
      addr.toBitVec.toNat + k ≤ c_mem.size ∧
      v = UInt64.ofNat (Nat.ofBytes bs) &&& mask := by
  unfold AVM.memLoad at hload
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at hload
  obtain ⟨i, hi, rfl⟩ := hload
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, rfl⟩ := hi
  have hfit := (memRefines_loadBytes href hmem hk hbs).1
  refine ⟨bs, hbs, hfit, ?_⟩
  rw [int_ofBytes_eq_nat_ofBytes]
  rfl

private theorem u64_ofBitVec_toBitVec (x : UInt64) : UInt64.ofBitVec x.toBitVec = x := rfl

private theorem sim_ld_k {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hrel : StateRel P a c) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    {k : Nat} (hk : 1 ≤ k) {d slotA : Slot} {mask : UInt64} {ins : Instr}
    (hsem : ins.sem = .ld k false d slotA mask)
    (hd : d.toNat < fn.numSlots.toNat) (ha : slotA.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P ins.sem a ≠ .trap) :
    ∃ (_hdOk : Frame.SlotOk c.hi d) (haOk : Frame.SlotOk c.hi slotA)
      (bs : List UInt8),
      let addr := Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize
      a.mem.loadBytes addr.toBitVec k = some bs ∧
      addr.toUSize.toNat + (k - 1) < c.mem.size ∧
      AVM.dstep P ins.sem a =
        .next { a with
          pc := a.pc + 1
          frame := AVM.frameSet a.frame d (UInt64.ofNat (Nat.ofBytes bs) &&& mask) } := by
  have hdOk := hfr.slotOk hd
  have haOk := hfr.slotOk ha
  have hmem := hrel.2.2.1
  have href := hrel.2.2.2.1
  rw [hsem] at hnottrap ⊢
  unfold AVM.dstep at hnottrap ⊢
  dsimp only at hnottrap ⊢
  rw [← hfr.get ha haOk hfr.hi_lt_usize] at hnottrap ⊢
  cases hm : AVM.memLoad a.mem k false (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize) mask with
  | none => simp [hm] at hnottrap
  | some v =>
    obtain ⟨bs, hbs, hfit, hv⟩ := memLoad_bytes_spec hk hmem href hm
    have hadr := addr_toUSize_toNat hk hfit hmem
    refine ⟨hdOk, haOk, bs, hbs, hadr.2, ?_⟩
    simp [hv]

private theorem sim_ldBool {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {d slotA : Slot} (hget : P.code[a.pc]? = some (Instr.ldBool d slotA))
    (hd : d.toNat < fn.numSlots.toNat) (ha : slotA.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P (Instr.ldBool d slotA).sem a ≠ .trap) :
    ∃ (hdOk : Frame.SlotOk c.hi d) (haOk : Frame.SlotOk c.hi slotA)
      (hoff : (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize).toUSize.toNat < c.mem.size),
      let v := ld1 c.mem (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize).toUSize hoff
      v ≤ 1 ∧
      AVM.dstep P (Instr.ldBool d slotA).sem a =
        .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v } ∧
      StateRel P
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v }
        (let p := Frame.set c.lo c.hi d v hdOk hfr.hi_lt_usize
         ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩) := by
  have hdOk := hfr.slotOk hd
  have haOk := hfr.slotOk ha
  have hmem := hrel.2.2.1
  have href := hrel.2.2.2.1
  unfold Instr.sem at hnottrap ⊢
  unfold AVM.dstep at hnottrap ⊢
  dsimp only at hnottrap ⊢
  rw [← hfr.get ha haOk hfr.hi_lt_usize] at hnottrap ⊢
  cases hm : AVM.memLoad a.mem 1 true (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize) 1 with
  | none => simp [hm] at hnottrap
  | some v =>
    unfold AVM.memLoad at hm
    simp only [Option.bind_eq_some_iff, ↓reduceIte] at hm
    obtain ⟨i, hi, hiv⟩ := hm
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
    obtain ⟨bs, hbs, rfl⟩ := hi
    have hfit := (memRefines_loadBytes href hmem (by decide) hbs).1
    have hadr := addr_toUSize_toNat (k := 1) (by decide) hfit hmem
    have hoff : (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize).toUSize.toNat < c.mem.size :=
      by omega
    have hld : ld1 c.mem (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize).toUSize hoff =
        UInt64.ofNat (Nat.ofBytes bs) := by
      simpa [u64_ofBitVec_toBitVec] using ld1_of_loadBytes href hmem hbs hoff
    have hv_eq : v = ld1 c.mem (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize).toUSize hoff ∧
        ld1 c.mem (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize).toUSize hoff ≤ 1 := by
      rw [int_ofBytes_eq_nat_ofBytes] at hiv
      rw [hld]
      split at hiv
      · next h01 =>
        simp only [Bool.or_eq_true, beq_iff_eq] at h01
        rcases h01 with h0 | h1
        · have hn0 : Nat.ofBytes bs = 0 := by omega
          simp [hn0] at hiv ⊢; subst hiv; rfl
        · have hn1 : Nat.ofBytes bs = 1 := by omega
          simp [hn1] at hiv ⊢; subst hiv; rfl
      · cases hiv
    refine ⟨hdOk, haOk, hoff, hv_eq.2, ?_, ?_⟩
    · simp [hv_eq.1]
    · rw [← hv_eq.1]
      exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd v hdOk _

private theorem int_toBytes_natCast' (n k : Nat) :
    Int.toBytes n (k : Int) = Nat.toBytes n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Int.toBytes, Nat.toBytes, Int.take, Nat.take]
    have hmod : ((k : Int) % (2 : Int) ^ 8).toNat = k % 2 ^ 8 := by
      rw [show (2 : Int) ^ 8 = ((2 ^ 8 : Nat) : Int) by decide, ← Int.natCast_emod]; rfl
    have hdiv : (k : Int) / 256 = ((k / 256 : Nat) : Int) := rfl
    rw [hmod, hdiv, ih (k / 256)]

private theorem sim_st_prep {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hrel : StateRel P a c) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    {k : Nat} (hk : 1 ≤ k) {slotV slotA : Slot}
    (hv : slotV.toNat < fn.numSlots.toNat) (ha : slotA.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P (.st k slotV slotA) a ≠ .trap) :
    ∃ (hvOk : Frame.SlotOk c.hi slotV) (haOk : Frame.SlotOk c.hi slotA)
      (oldBs : List UInt8),
      let vv := Frame.get c.lo c.hi slotV hvOk hfr.hi_lt_usize
      let addr := Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize
      a.mem.loadBytes addr.toBitVec k = some oldBs ∧
      addr.toUSize.toNat + (k - 1) < c.mem.size ∧
      AVM.dstep P (.st k slotV slotA) a =
        .next { a with
          pc := a.pc + 1
          mem := a.mem.storeBytes addr.toBitVec (Nat.toBytes k vv.toNat) } := by
  have hvOk := hfr.slotOk hv
  have haOk := hfr.slotOk ha
  have hmem := hrel.2.2.1
  have href := hrel.2.2.2.1
  unfold AVM.dstep at hnottrap ⊢
  dsimp only at hnottrap ⊢
  rw [← hfr.get hv hvOk hfr.hi_lt_usize, ← hfr.get ha haOk hfr.hi_lt_usize] at hnottrap ⊢
  unfold AVM.memStore at hnottrap ⊢
  cases hi : a.mem.loadInt (Frame.get c.lo c.hi slotA haOk hfr.hi_lt_usize).toBitVec k with
  | none => simp [hi] at hnottrap
  | some _ =>
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
    obtain ⟨oldBs, hload, -⟩ := hi
    have hfit := (memRefines_loadBytes href hmem hk hload).1
    have hadr := addr_toUSize_toNat hk hfit hmem
    refine ⟨hvOk, haOk, oldBs, hload, hadr.2, ?_⟩
    dsimp only
    rw [mem_storeInt_def, int_toBytes_natCast']

private theorem stateRel_next_store {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {k : Nat} (hk : 1 ≤ k) {addr vv : UInt64} {oldBs : List UInt8}
    (hload : a.mem.loadBytes addr.toBitVec k = some oldBs)
    {mem' : ByteArray}
    (hmem'_sz : mem'.size = c.mem.size)
    (hmem'_list : mem'.data.toList =
      c.mem.data.toList.take addr.toBitVec.toNat ++ Nat.toBytes k vv.toNat ++
        c.mem.data.toList.drop (addr.toBitVec.toNat + k)) :
    StateRel P
      { a with
        pc := a.pc + 1
        mem := a.mem.storeBytes addr.toBitVec (Nat.toBytes k vv.toNat) }
      ⟨c.pc + 1, c.lo, c.hi, mem', c.stk, c.retCount⟩ := by
  obtain ⟨hclosed, hapc, hmem, href, har, _, hstk⟩ := hrel
  have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
  have hpc_lt : c.pc.toNat < P.code.size := by omega
  have hpc1 := pc_add_one_toNat hpc_lt hcsz
  have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget hnot
  have href' :=
    memRefines_storeBytes href hmem hk hload (Nat.toBytes_length k _) hmem'_sz hmem'_list
  refine ⟨hclosed, ?_, hmem'_sz ▸ hmem, href', har, ?_, hstk⟩
  · dsimp only; rw [hpc1, hapc]
  · exact ⟨fn, hfn, hfr, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩

/-! ## 5. Control-Flow (`jmp`, `jnz`, `call`, `ret`) Simulation Helpers -/

private theorem sim_jmp {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hrel : StateRel P a c) (hfn : fn ∈ P.fns.toList)
    (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hr : a.retCount = fn.retCount.toNat)
    (tgt : UInt32) (htgt : tgtInRange fn tgt = true) :
    AVM.dstep P (Instr.jmp tgt).sem a = .next { a with pc := tgt.toNat } ∧
    StateRel P { a with pc := tgt.toNat }
      ⟨tgt.toUSize, c.lo, c.hi, c.mem, c.stk, c.retCount⟩ := by
  unfold tgtInRange at htgt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htgt
  obtain ⟨hclosed, _, hmem, href, har, _, hstk⟩ := hrel
  refine ⟨rfl, hclosed, ?_, hmem, href, har, ?_, hstk⟩
  · dsimp; exact (VM.u32_toUSize_toNat tgt).symm
  · exact ⟨fn, hfn, hfr, htgt.1, htgt.2, hr⟩

private theorem sim_jnz {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {slotC : Slot} {tgt : UInt32}
    (hget : P.code[a.pc]? = some (Instr.jnz slotC tgt))
    (hc : slotC.toNat < fn.numSlots.toNat) (htgt : tgtInRange fn tgt = true) :
    ∃ hcOk : Frame.SlotOk c.hi slotC,
      let vc := Frame.get c.lo c.hi slotC hcOk hfr.hi_lt_usize
      let pcA' := if vc != 0 then tgt.toNat else a.pc + 1
      let pcC' := if vc != 0 then tgt.toUSize else c.pc + 1
      AVM.dstep P (Instr.jnz slotC tgt).sem a = .next { a with pc := pcA' } ∧
      StateRel P { a with pc := pcA' } ⟨pcC', c.lo, c.hi, c.mem, c.stk, c.retCount⟩ := by
  have hcOk := hfr.slotOk hc
  refine ⟨hcOk, ?_, ?_⟩
  · unfold Instr.sem AVM.dstep; rw [hfr.get hc hcOk hfr.hi_lt_usize]
  · unfold tgtInRange at htgt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htgt
    obtain ⟨hclosed, hapc, hmem, href, har, _, hstk⟩ := hrel
    have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
    have hpc_lt : c.pc.toNat < P.code.size := by omega
    have hpc1 := pc_add_one_toNat hpc_lt hcsz
    have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget rfl
    by_cases hnz : Frame.get c.lo c.hi slotC hcOk hfr.hi_lt_usize != 0
    · simp only [hnz, ↓reduceIte]
      refine ⟨hclosed, (VM.u32_toUSize_toNat tgt).symm, hmem, href, har, ?_, hstk⟩
      exact ⟨fn, hfn, hfr, htgt.1, htgt.2, hr⟩
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hclosed, ?_, hmem, href, har, ?_, hstk⟩
      · dsimp only; rw [hpc1, hapc]
      · exact ⟨fn, hfn, hfr, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩

private theorem writeSlice_spec (base : Nat) (f xs : List UInt64)
    (hlen : base + xs.length ≤ f.length) :
    (AVM.writeSlice f base xs).length = f.length ∧
    ∀ j, j < f.length →
      (AVM.writeSlice f base xs)[j]? =
        if base ≤ j ∧ j < base + xs.length then xs[j - base]? else f[j]? := by
  induction xs generalizing base f with
  | nil =>
    refine ⟨rfl, fun j _ => ?_⟩
    simp only [AVM.writeSlice, List.length_nil, Nat.add_zero]
    simp [show ¬ (base ≤ j ∧ j < base) from by omega]
  | cons x xs ih =>
    simp only [AVM.writeSlice, List.length_cons] at hlen ⊢
    obtain ⟨hlen', hget⟩ := ih (base + 1) (f.set base x) (by rw [List.length_set]; omega)
    refine ⟨hlen'.trans (List.length_set), fun j hj => ?_⟩
    have hj_set : j < (f.set base x).length := by rw [List.length_set]; exact hj
    rw [hget j hj_set]
    by_cases hj_lo : j < base
    · have h1 : ¬ (base + 1 ≤ j ∧ j < base + 1 + xs.length) := by omega
      have h2 : ¬ (base ≤ j ∧ j < base + (xs.length + 1)) := by omega
      simp only [h1, h2, ↓reduceIte, List.getElem?_set_ne (by omega : base ≠ j)]
    · by_cases hj_eq : j = base
      · subst hj_eq
        have h1 : ¬ (j + 1 ≤ j ∧ j < j + 1 + xs.length) := by omega
        have h2 : j ≤ j ∧ j < j + (xs.length + 1) := by omega
        simp only [h1, h2, ↓reduceIte, List.getElem?_set_self hj]; simp
      · have hgt : base + 1 ≤ j := by omega
        by_cases hj_hi : j < base + (xs.length + 1)
        · have h1 : base + 1 ≤ j ∧ j < base + 1 + xs.length := by omega
          have h2 : base ≤ j ∧ j < base + (xs.length + 1) := by omega
          simp only [h1, h2, and_self, ↓reduceIte]
          have hsub : j - base = (j - (base + 1)) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
        · have h1 : ¬ (base + 1 ≤ j ∧ j < base + 1 + xs.length) := by omega
          have h2 : ¬ (base ≤ j ∧ j < base + (xs.length + 1)) := by omega
          simp only [h1, h2, ↓reduceIte, List.getElem?_set_ne (by omega : base ≠ j)]

private theorem readSlice_length (f : List UInt64) (base count : Nat) :
    (AVM.readSlice f base count).length = count := by
  induction count generalizing base with
  | zero => rfl
  | succ k ih => simp [AVM.readSlice, ih]

private theorem initFrame_eq_writeSlice_zero (numSlots : Nat) (args : List UInt64)
    (hle : args.length ≤ numSlots) :
    AVM.initFrame numSlots args = AVM.writeSlice (AVM.initFrame numSlots []) 0 args := by
  have hinit0_len : (AVM.initFrame numSlots []).length = numSlots := by
    unfold AVM.initFrame; simp
  obtain ⟨hwlen, hwget⟩ := writeSlice_spec 0 (AVM.initFrame numSlots []) args (by omega)
  have hinit_len : (AVM.initFrame numSlots args).length = numSlots := by
    unfold AVM.initFrame
    rw [List.length_append, List.length_take, List.length_replicate]
    omega
  apply List.ext_getElem (by rw [hinit_len, hwlen, hinit0_len])
  intro j hj1 hj2
  have hj : j < numSlots := by omega
  have hg := hwget j (by omega)
  rw [← Option.some.injEq, ← List.getElem?_eq_getElem hj1, ← List.getElem?_eq_getElem hj2, hg]
  unfold AVM.initFrame
  simp only [List.take_nil, Nat.sub_zero, List.nil_append, Nat.zero_le, true_and,
    Nat.zero_add, List.getElem?_append, List.length_take]
  by_cases hj_args : j < args.length
  · have hmin : j < min numSlots args.length := by omega
    simp only [hj_args, hmin, ↓reduceIte, List.getElem?_take_of_lt hj]
  · have hmin : ¬ j < min numSlots args.length := by omega
    simp only [hj_args, hmin, ↓reduceIte]
    have hlt_sub : j - min numSlots args.length < numSlots - args.length := by omega
    simp [hj, hlt_sub]

private theorem sim_call {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {fnIdx : UInt32} {argBase retBase : Slot}
    (hget : P.code[a.pc]? = some (Instr.call fnIdx argBase retBase))
    (hcall_wf : (Instr.call fnIdx argBase retBase).wf P.fns fn = true) :
    ∃ (hfnIdx : fnIdx.toNat < P.fns.size)
      (harg : Frame.SliceOk c.hi argBase (P.fns[fnIdx.toNat]).arity)
      (har : (P.fns[fnIdx.toNat]).arity.toNat ≤ (P.fns[fnIdx.toNat]).numSlots.toNat),
      AVM.dstep P (Instr.call fnIdx argBase retBase).sem a =
        .next {
          pc := (P.fns[fnIdx.toNat]).entry.toNat
          frame := AVM.initFrame (P.fns[fnIdx.toNat]).numSlots.toNat
            (AVM.readSlice a.frame argBase.toNat (P.fns[fnIdx.toNat]).arity.toNat)
          retCount := (P.fns[fnIdx.toNat]).retCount.toNat
          mem := a.mem
          stk := ⟨a.pc + 1, a.frame, a.retCount, retBase⟩ :: a.stk
        } ∧
      ∃ c', VM.execCall P c.pc c.lo c.hi c.mem c.stk c.retCount fnIdx argBase retBase
          hfr.hi_lt_usize hfnIdx harg har = .next c' ∧
        StateRel P
          {
            pc := (P.fns[fnIdx.toNat]).entry.toNat
            frame := AVM.initFrame (P.fns[fnIdx.toNat]).numSlots.toNat
              (AVM.readSlice a.frame argBase.toNat (P.fns[fnIdx.toNat]).arity.toNat)
            retCount := (P.fns[fnIdx.toNat]).retCount.toNat
            mem := a.mem
            stk := ⟨a.pc + 1, a.frame, a.retCount, retBase⟩ :: a.stk
          } c' := by
  unfold Instr.wf at hcall_wf
  cases hlookup : P.fns[fnIdx.toNat]? with
  | none => simp [hlookup] at hcall_wf
  | some callee =>
    simp only [hlookup, Bool.and_eq_true, decide_eq_true_eq] at hcall_wf
    have hfnIdx : fnIdx.toNat < P.fns.size := (Array.getElem?_eq_some_iff.mp hlookup).1
    have hcallee_eq : P.fns[fnIdx.toNat] = callee := (Array.getElem?_eq_some_iff.mp hlookup).2
    have hcallee_mem : callee ∈ P.fns.toList :=
      Array.mem_toList_iff.mpr (hcallee_eq ▸ Array.getElem_mem hfnIdx)
    have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
    have ⟨_, hclen, _, hcar, _⟩ := prog_wf_fn_props hwf hcallee_mem
    have harg : Frame.SliceOk c.hi argBase (P.fns[fnIdx.toNat]).arity := by
      rw [hcallee_eq]; exact hfr.sliceOk hcall_wf.1
    have har : (P.fns[fnIdx.toNat]).arity.toNat ≤ (P.fns[fnIdx.toNat]).numSlots.toNat := by
      rw [hcallee_eq]; exact hcar
    refine ⟨hfnIdx, harg, har, ?_, ?_⟩
    · unfold Instr.sem AVM.dstep; simp [hlookup, hcallee_eq]
    · unfold VM.execCall
      refine ⟨_, rfl, ?_⟩
      obtain ⟨hclosed, hapc, hmem, href, har_eq, _, hstk⟩ := hrel
      have hpc_lt : c.pc.toNat < P.code.size := by omega
      have hpc1 := pc_add_one_toNat hpc_lt hcsz
      have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget rfl
      have hcallee' : P.fns.uget fnIdx.toUSize (by rw [VM.u32_toUSize_toNat]; exact hfnIdx) =
          P.fns[fnIdx.toNat] := by
        change P.fns[fnIdx.toUSize.toNat] = P.fns[fnIdx.toNat]
        congr 1
      have hcopy := Frame.copySlice_rel (srcBase := argBase) (dstBase := 0)
        (count := (P.fns[fnIdx.toNat]).arity)
        hfr (FrameRel.initZero (P.fns[fnIdx.toNat]).numSlots)
        harg
        (VM.callee_slice_ok _ har)
        hfr.hi_lt_usize
        (Frame.initSpill_lt_usize _)
        (by rw [hcallee_eq]; exact hcall_wf.1)
        (by rw [show (0 : UInt16).toNat = 0 from rfl, Nat.zero_add]; exact har)
      have hzero_nat : (0 : UInt16).toNat = 0 := rfl
      rw [hzero_nat] at hcopy
      have hinit_eq := initFrame_eq_writeSlice_zero (P.fns[fnIdx.toNat]).numSlots.toNat
        (AVM.readSlice a.frame argBase.toNat (P.fns[fnIdx.toNat]).arity.toNat)
        (by rw [readSlice_length]; exact har)
      rw [← hinit_eq] at hcopy
      refine ⟨hclosed, ?_, hmem, href, ?_, ?_, ?_⟩
      · dsimp only; rw [hcallee']; exact (VM.u32_toUSize_toNat _).symm
      · dsimp only; rw [hcallee']
      · refine ⟨P.fns[fnIdx.toNat], hcallee_eq ▸ hcallee_mem, ?_, ?_, ?_, ?_⟩
        · dsimp only; simp only [hcallee'] at hcopy ⊢; exact hcopy
        · dsimp only; omega
        · dsimp only; rw [hcallee_eq]; omega
        · rfl
      · refine ⟨by rw [hpc1, hapc], har_eq.symm, rfl, fn, hfn, hfr,
            Nat.le_trans hle (Nat.le_succ _), hnext, hr, ?_, hstk⟩
        · rw [hcallee_eq]; exact hcall_wf.2

private theorem sim_ret {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (_hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (_hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hr : a.retCount = fn.retCount.toNat)
    {resBase : Slot}
    (hret_wf : (Instr.ret resBase).wf P.fns fn = true) :
    ∃ (hres : Frame.SliceOk c.hi resBase c.retCount)
      (hstk : match c.stk with
        | [] => True
        | saved :: _ => saved.hi.size < USize.size ∧
            Frame.SliceOk saved.hi saved.retBase c.retCount),
      match AVM.dstep P (Instr.ret resBase).sem a,
            VM.execRet c.lo c.hi c.mem c.stk c.retCount resBase hfr.hi_lt_usize hres hstk with
      | .done rs m', .done rs' mem' => rs' = rs ∧ MemRefines mem' m'
      | .next a', .next c' => StateRel P a' c'
      | _, _ => False := by
  unfold Instr.wf at hret_wf
  simp only [decide_eq_true_eq] at hret_wf
  obtain ⟨hclosed, _, hmem, href, har, _, hstkRel⟩ := hrel
  have hres : Frame.SliceOk c.hi resBase c.retCount :=
    hfr.sliceOk (by rw [← har, hr]; exact hret_wf)
  cases ha_stk : a.stk with
  | nil =>
    cases hc_stk : c.stk with
    | cons _ _ => rw [ha_stk, hc_stk] at hstkRel; cases hstkRel
    | nil =>
      refine ⟨hres, trivial, ?_⟩
      unfold Instr.sem AVM.dstep VM.execRet
      simp only [ha_stk]
      refine ⟨?_, href⟩
      rw [Frame.readSlice_eq hfr resBase c.retCount hres hfr.hi_lt_usize
        (by rw [← har, hr]; exact hret_wf), ← har]
  | cons as restA =>
    cases hc_stk : c.stk with
    | nil => rw [ha_stk, hc_stk] at hstkRel; cases hstkRel
    | cons cs restC =>
      rw [ha_stk, hc_stk] at hstkRel
      obtain ⟨hspc, hsrc, hsrb, fnC, hfnC, hfrC, hleC, hltC, hrC, hrb_le, hrest⟩ := hstkRel
      have hs_ok : cs.hi.size < USize.size ∧ Frame.SliceOk cs.hi cs.retBase c.retCount :=
        ⟨hfrC.hi_lt_usize, hfrC.sliceOk (by rw [← har, hsrb]; exact hrb_le)⟩
      refine ⟨hres, by simp [hs_ok], ?_⟩
      unfold Instr.sem AVM.dstep VM.execRet
      simp only [ha_stk]
      have hcopy := Frame.copySlice_rel (srcBase := resBase) (dstBase := cs.retBase)
        (count := c.retCount) hfr hfrC hres hs_ok.2 hfr.hi_lt_usize hs_ok.1
        (by rw [← har, hr]; exact hret_wf) (by rw [← har, hsrb]; exact hrb_le)
      have hsrb_nat : cs.retBase.toNat = as.retBase.toNat := congrArg UInt16.toNat hsrb
      rw [← har, hsrb_nat] at hcopy
      refine ⟨hclosed, hspc.symm, hmem, href, hsrc.symm, ?_, ?_⟩
      · exact ⟨fnC, hfnC, hcopy, hleC, hltC, hrC⟩
      · simpa [hrC] using hrest

/-! ## 6. Instruction-Family Dispatch (`stepSafe_eq_dstep` & `stepSafe_sim`) -/

private theorem stepSafe_at {P : Prog} {s : VM.State} {hs : VM.SafeStep P s}
    {ins : Instr} (h : P.code.uget s.pc hs.hpc = ins) :
    VM.stepSafe P s hs = VM.stepSafeAux P s hs.hmem hs.hhi ins (h ▸ hs.hins) := by
  have helper : ∀ (x : Instr) (hx : VM.InstrSafe P s x) (hx_eq : x = ins),
      VM.stepSafeAux P s hs.hmem hs.hhi x hx =
        VM.stepSafeAux P s hs.hmem hs.hhi ins (hx_eq ▸ hx) := by
    rintro _ _ rfl; rfl
  exact helper _ hs.hins h

private theorem stepSafe_eq_dstep_alu1 {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    (ins : Instr)
    (hget : P.code[a.pc]? = some ins) (hins_wf : ins.wf P.fns fn = true)
    (hcase : match ins with
      | .addM .. | .subM .. | .mulM .. | .negM .. | .and .. | .or .. | .xor .. | .notM ..
      | .shlM .. | .lshr .. | .ashr .. | .rotl .. | .rotr ..
      | .addI .. | .subI .. | .mulI .. | .andI .. | .orI .. | .xorI ..
      | .shlI .. | .lshrI .. | .ashrI .. | .rotlI .. | .rotrI ..
      | .mov .. | .movI .. | .cmp .. | .cmpI .. | .zext .. | .sext .. | .trunc .. => True
      | _ => False) :
    ∃ (hs : VM.SafeStep P c),
      P.code.uget c.pc hs.hpc = ins ∧
      ∃ a' c',
        AVM.dstep P (P.code.uget c.pc hs.hpc).sem a = .next a' ∧
        VM.stepSafe P c hs = .next c' ∧
        StateRel P a' c' := by
  have ⟨_, _, hbound, _, _⟩ := prog_wf_fn_props hwf hfn
  have hpc : c.pc.toNat < P.code.size := by have := hrel.2.1; omega
  have h_uget : P.code.uget c.pc hpc = ins := by
    have := Array.getElem?_eq_some_iff.mp hget
    simpa [Array.uget, ← hrel.2.1] using this.2
  have hmem := hrel.2.2.1
  have hhi := hfr.hi_lt_usize
  cases ins <;> (simp only at hcase hins_wf; try exact False.elim hcase)
  all_goals
    unfold Instr.wf at hins_wf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hins_wf
  case addM | subM | mulM | and | or | xor =>
    obtain ⟨hd, ha, hb, hstep, hrel'⟩ := sim_bin hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1 hins_wf.1.2 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha, hb⟩⟩, h_uget, _, _, by rw [h_uget]; exact hstep,
      ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [Frame.withSet_eq]
  case shlM | lshr | ashr | rotl | rotr =>
    obtain ⟨hd, ha, hb, hstep, hrel'⟩ := sim_bin hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1.1 hins_wf.1.1.2 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha, hb⟩⟩, h_uget, _, _, by rw [h_uget]; exact hstep,
      ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
    rw [Frame.withSetCold_eq, Frame.withSet_eq]
  case negM | notM | mov | zext | trunc =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux
    simp only [Frame.withSetCold_eq, Frame.withSet_eq]; try rfl
  case addI | subI | mulI | andI | orI | xorI =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_binI hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux
    simp only [Frame.withSetCold_eq, Frame.withSet_eq]
  case shlI | lshrI | ashrI =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
    rw [Frame.withSetCold_eq, Frame.withSet_eq]
  case rotlI | rotrI =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1.1 hins_wf.1.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
    rw [Frame.withSetCold_eq, Frame.withSet_eq]
  case movI d imm =>
    obtain ⟨hd, hstep, hrel'⟩ := sim_const hwf hrel hfn hfr hle hlt hr _ _ hget hins_wf
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ hd⟩, h_uget, _, _, by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux Frame.set Frame.withSet; dsimp only
    by_cases hs : d < 16 <;> simp [hs]
  case cmp =>
    obtain ⟨hd, ha, hb, hstep, hrel'⟩ := sim_bin hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1.1.1 hins_wf.1.1.1.2 hins_wf.1.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha, hb⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [Frame.withSet_eq]
  case cmpI =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_binI hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1.1 hins_wf.1.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [Frame.withSet_eq]
  case sext =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
    rw [Frame.withSetCold_eq, Frame.withSet_eq]

private theorem stepSafe_eq_dstep_alu2 {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat) (ins : Instr)
    (hget : P.code[a.pc]? = some ins) (hins_wf : ins.wf P.fns fn = true)
    (hnottrap : AVM.dstep P ins.sem a ≠ .trap)
    (hcase : match ins with
      | .select .. | .addc .. | .subb .. | .umulw .. | .smulw ..
      | .udiv .. | .sdiv .. | .urem .. | .srem .. | .udiv0 .. | .sdiv0 ..
      | .clz .. | .ctz .. | .popcnt .. | .bswap .. => True
      | _ => False) :
    ∃ (hs : VM.SafeStep P c), P.code.uget c.pc hs.hpc = ins ∧ ∃ a' c',
      AVM.dstep P (P.code.uget c.pc hs.hpc).sem a = .next a' ∧
      VM.stepSafe P c hs = .next c' ∧ StateRel P a' c' := by
  have ⟨_, _, hbound, _, _⟩ := prog_wf_fn_props hwf hfn
  have hpc : c.pc.toNat < P.code.size := by have := hrel.2.1; omega
  have h_uget : P.code.uget c.pc hpc = ins := by
    have := Array.getElem?_eq_some_iff.mp hget
    simpa [Array.uget, ← hrel.2.1] using this.2
  have hmem := hrel.2.2.1; have href := hrel.2.2.2.1; have hhi := hfr.hi_lt_usize
  cases ins <;> (simp only at hcase hins_wf; try exact False.elim hcase)
  all_goals unfold Instr.wf at hins_wf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hins_wf
  case select d sc sa sb =>
    have hdOk := hfr.slotOk hins_wf.1.1.1; have hcOk := hfr.slotOk hins_wf.1.1.2
    have haOk := hfr.slotOk hins_wf.1.2; have hbOk := hfr.slotOk hins_wf.2
    let vv := if Frame.get c.lo c.hi sc hcOk hhi != 0 then
      Frame.get c.lo c.hi sa haOk hhi else Frame.get c.lo c.hi sb hbOk hhi
    let p := Frame.set c.lo c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, hcOk, haOk, hbOk⟩⟩, h_uget,
      { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d vv },
      ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩, ?_, ?_, ?_⟩
    · rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
      rw [← hfr.get hins_wf.1.1.2 hcOk hhi, ← hfr.get hins_wf.1.2 haOk hhi,
        ← hfr.get hins_wf.2 hbOk hhi]
    · rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only [p, vv]
      unfold Frame.withSetCold Frame.set Frame.withSet R16.setCold; dsimp only
      by_cases hs : d < 16 <;> simp [hs]
    · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1.1 vv hdOk hhi
  case addc d0 d1 _ _ _ _ _ =>
    obtain ⟨hd0Ok, hd1Ok, haOk, hbOk, hcOk, hstep, hrel'⟩ :=
      sim_tern2 hwf hrel hfn hfr hle hlt hr hget rfl rfl
        hins_wf.1.1.1.1.1 hins_wf.1.1.1.1.2 hins_wf.1.1.1.2 hins_wf.1.1.2 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd0Ok, hd1Ok, haOk, hbOk, hcOk⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux
    unfold Frame.withSetCold Frame.set Frame.withSet R16.setCold; dsimp only
    by_cases h0 : d0 < 16 <;> by_cases h1 : d1 < 16 <;> simp [h0, h1]
  case subb d0 d1 _ _ _ _ =>
    obtain ⟨hd0Ok, hd1Ok, haOk, hbOk, hcOk, hstep, hrel'⟩ :=
      sim_tern2 hwf hrel hfn hfr hle hlt hr hget rfl rfl
        hins_wf.1.1.1.1 hins_wf.1.1.1.2 hins_wf.1.1.2 hins_wf.1.2 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd0Ok, hd1Ok, haOk, hbOk, hcOk⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux
    unfold Frame.withSetCold Frame.set Frame.withSet R16.setCold; dsimp only
    by_cases h0 : d0 < 16 <;> by_cases h1 : d1 < 16 <;> simp [h0, h1]
  case umulw d0 d1 _ _ _ _ =>
    obtain ⟨hd0Ok, hd1Ok, haOk, hbOk, hstep, hrel'⟩ :=
      sim_bin2 hwf hrel hfn hfr hle hlt hr hget rfl rfl
        hins_wf.1.1.1.1 hins_wf.1.1.1.2 hins_wf.1.1.2 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd0Ok, hd1Ok, haOk, hbOk⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux
    unfold Frame.withSetCold Frame.set Frame.withSet R16.setCold; dsimp only
    by_cases h0 : d0 < 16 <;> by_cases h1 : d1 < 16 <;> simp [h0, h1]
  case smulw d0 d1 _ _ _ _ _ =>
    obtain ⟨hd0Ok, hd1Ok, haOk, hbOk, hstep, hrel'⟩ :=
      sim_bin2 hwf hrel hfn hfr hle hlt hr hget rfl rfl
        hins_wf.1.1.1.1.1 hins_wf.1.1.1.1.2 hins_wf.1.1.1.2 hins_wf.1.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd0Ok, hd1Ok, haOk, hbOk⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux
    unfold Frame.withSetCold Frame.set Frame.withSet R16.setCold; dsimp only
    by_cases h0 : d0 < 16 <;> by_cases h1 : d1 < 16 <;> simp [h0, h1]
  case udiv d sa sb =>
    have hdOk := hfr.slotOk hins_wf.1.1; have haOk := hfr.slotOk hins_wf.1.2
    have hbOk := hfr.slotOk hins_wf.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.2 haOk hhi, ← hfr.get hins_wf.2 hbOk hhi] at hnottrap
    have hnz : ∀ hhi' hb', Frame.get c.lo c.hi sb hb' hhi' ≠ 0 := fun _ _ hz => by
      have h0 : Frame.get c.lo c.hi sb hbOk hhi = 0 := hz; simp [h0] at hnottrap
    let vv := Frame.get c.lo c.hi sa haOk hhi / Frame.get c.lo c.hi sb hbOk hhi
    let p := Frame.set c.lo c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, hbOk, hnz⟩⟩, h_uget,
      { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d vv },
      ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩, ?_, ?_, ?_⟩
    · have hnz0 := hnz hhi hbOk
      rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
      rw [← hfr.get hins_wf.1.2 haOk hhi, ← hfr.get hins_wf.2 hbOk hhi]
      simp [beq_false_of_ne hnz0]; rfl
    · rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only [p, vv]
      unfold Frame.withSetCold Frame.set Frame.withSet R16.setCold; dsimp only
      by_cases hs : d < 16 <;> simp [hs]
    · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1 vv hdOk hhi
  case sdiv d sa sb sh m =>
    have hdOk := hfr.slotOk hins_wf.1.1.1; have haOk := hfr.slotOk hins_wf.1.1.2
    have hbOk := hfr.slotOk hins_wf.1.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.1.2 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi] at hnottrap
    have hsome : ∀ hhi' ha' hb',
        (evalSdiv sh m (Frame.get c.lo c.hi sa ha' hhi')
          (Frame.get c.lo c.hi sb hb' hhi')).isSome := fun _ _ _ => by
      cases hs_eq : evalSdiv sh m (Frame.get c.lo c.hi sa haOk hhi)
          (Frame.get c.lo c.hi sb hbOk hhi) with
      | none => simp [hs_eq] at hnottrap
      | some _ => exact rfl
    cases hs_eq : evalSdiv sh m (Frame.get c.lo c.hi sa haOk hhi)
        (Frame.get c.lo c.hi sb hbOk hhi) with
    | none => simp [hs_eq] at hnottrap
    | some v =>
      have hv_eq : v = ((sext64 sh (Frame.get c.lo c.hi sa haOk hhi) /
          sext64 sh (Frame.get c.lo c.hi sb hbOk hhi)).toUInt64) &&& m := by
        simp only [evalSdiv] at hs_eq; split at hs_eq <;> cases hs_eq; rfl
      let p := Frame.set c.lo c.hi d v hdOk hhi
      refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, hbOk, hsome⟩⟩, h_uget,
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v },
        ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩, ?_, ?_, ?_⟩
      · rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
        rw [← hfr.get hins_wf.1.1.2 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi, hs_eq]
      · rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
        rw [Frame.withSetCold_eq, Frame.withSet_eq, ← hv_eq]
      · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1.1 v hdOk hhi
  case urem d sa sb =>
    have hdOk := hfr.slotOk hins_wf.1.1; have haOk := hfr.slotOk hins_wf.1.2
    have hbOk := hfr.slotOk hins_wf.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.2 haOk hhi, ← hfr.get hins_wf.2 hbOk hhi] at hnottrap
    have hnz : ∀ hhi' hb', Frame.get c.lo c.hi sb hb' hhi' ≠ 0 := fun _ _ hz => by
      have h0 : Frame.get c.lo c.hi sb hbOk hhi = 0 := hz; simp [h0] at hnottrap
    let vv := Frame.get c.lo c.hi sa haOk hhi % Frame.get c.lo c.hi sb hbOk hhi
    let p := Frame.set c.lo c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, hbOk, hnz⟩⟩, h_uget,
      { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d vv },
      ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩, ?_, ?_, ?_⟩
    · have hnz0 := hnz hhi hbOk
      rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
      rw [← hfr.get hins_wf.1.2 haOk hhi, ← hfr.get hins_wf.2 hbOk hhi]
      simp [beq_false_of_ne hnz0]; rfl
    · rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only [p, vv]
      unfold Frame.withSetCold Frame.set Frame.withSet R16.setCold; dsimp only
      by_cases hs : d < 16 <;> simp [hs]
    · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1 vv hdOk hhi
  case srem d sa sb sh m =>
    have hdOk := hfr.slotOk hins_wf.1.1.1; have haOk := hfr.slotOk hins_wf.1.1.2
    have hbOk := hfr.slotOk hins_wf.1.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.1.2 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi] at hnottrap
    have hsome : ∀ hhi' ha' hb',
        (evalSrem sh m (Frame.get c.lo c.hi sa ha' hhi')
          (Frame.get c.lo c.hi sb hb' hhi')).isSome := fun _ _ _ => by
      cases hs_eq : evalSrem sh m (Frame.get c.lo c.hi sa haOk hhi)
          (Frame.get c.lo c.hi sb hbOk hhi) with
      | none => simp [hs_eq] at hnottrap
      | some _ => exact rfl
    cases hs_eq : evalSrem sh m (Frame.get c.lo c.hi sa haOk hhi)
        (Frame.get c.lo c.hi sb hbOk hhi) with
    | none => simp [hs_eq] at hnottrap
    | some v =>
      have hv_eq : v = ((sext64 sh (Frame.get c.lo c.hi sa haOk hhi) %
          sext64 sh (Frame.get c.lo c.hi sb hbOk hhi)).toUInt64) &&& m := by
        simp only [evalSrem] at hs_eq; split at hs_eq <;> cases hs_eq; rfl
      let p := Frame.set c.lo c.hi d v hdOk hhi
      refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, hbOk, hsome⟩⟩, h_uget,
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v },
        ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩, ?_, ?_, ?_⟩
      · rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
        rw [← hfr.get hins_wf.1.1.2 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi, hs_eq]
      · rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
        rw [Frame.withSetCold_eq, Frame.withSet_eq, ← hv_eq]
      · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1.1 v hdOk hhi
  case udiv0 =>
    obtain ⟨hd, ha, hb, hstep, hrel'⟩ := sim_bin hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1 hins_wf.1.2 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha, hb⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
      rw [Frame.withSetCold_eq, Frame.withSet_eq], hrel'⟩
  case sdiv0 =>
    obtain ⟨hd, ha, hb, hstep, hrel'⟩ := sim_bin hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1.1 hins_wf.1.1.2 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha, hb⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
      rw [Frame.withSetCold_eq, Frame.withSet_eq], hrel'⟩
  case clz | ctz | bswap =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
      rw [Frame.withSetCold_eq, Frame.withSet_eq], hrel'⟩
  case popcnt =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
      rw [Frame.withSetCold_eq, Frame.withSet_eq], hrel'⟩

private theorem sim_st_finish {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {k : Nat} (hk : 1 ≤ k) {addr vv : UInt64} {oldBs : List UInt8}
    (hload : a.mem.loadBytes addr.toBitVec k = some oldBs)
    {mem' : ByteArray} (hspec : mem' = stKSpec k c.mem addr.toUSize.toNat vv) :
    StateRel P
      { a with
        pc := a.pc + 1
        mem := a.mem.storeBytes addr.toBitVec (Nat.toBytes k vv.toNat) }
      ⟨c.pc + 1, c.lo, c.hi, mem', c.stk, c.retCount⟩ := by
  have hmem := hrel.2.2.1; have href := hrel.2.2.2.1
  have hadr := addr_toUSize_toNat hk (memRefines_loadBytes href hmem hk hload).1 hmem
  rw [hadr.1] at hspec
  have hsz : mem'.size = c.mem.size := by rw [hspec]; exact writeBytesNatIn_size ..
  have hlist : mem'.data.toList =
      c.mem.data.toList.take addr.toBitVec.toNat ++ Nat.toBytes k vv.toNat ++
        c.mem.data.toList.drop (addr.toBitVec.toNat + k) := by
    rw [hspec]
    exact writeBytesNatIn_data_toList c.mem addr.toBitVec.toNat k vv.toNat
      (memRefines_loadBytes href hmem hk hload).1
  exact stateRel_next_store hwf hrel hfn hfr hle hlt hr hget hnot hk hload hsz hlist

private theorem stepSafe_eq_dstep_mem {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat) (ins : Instr)
    (hget : P.code[a.pc]? = some ins) (hins_wf : ins.wf P.fns fn = true)
    (hnottrap : AVM.dstep P ins.sem a ≠ .trap)
    (hcase : match ins with
      | .ld1 .. | .ld2 .. | .ld4 .. | .ld8 .. | .ldBool ..
      | .st1 .. | .st2 .. | .st4 .. | .st8 .. => True
      | _ => False) :
    ∃ (hs : VM.SafeStep P c), P.code.uget c.pc hs.hpc = ins ∧ ∃ a' c',
      AVM.dstep P (P.code.uget c.pc hs.hpc).sem a = .next a' ∧
      VM.stepSafe P c hs = .next c' ∧ StateRel P a' c' := by
  have ⟨_, _, hbound, _, _⟩ := prog_wf_fn_props hwf hfn
  have hpc : c.pc.toNat < P.code.size := by have := hrel.2.1; omega
  have h_uget : P.code.uget c.pc hpc = ins := by
    have := Array.getElem?_eq_some_iff.mp hget
    simpa [Array.uget, ← hrel.2.1] using this.2
  have hmem := hrel.2.2.1; have href := hrel.2.2.2.1; have hhi := hfr.hi_lt_usize
  cases ins <;> (simp only at hcase hins_wf; try exact False.elim hcase)
  all_goals unfold Instr.wf at hins_wf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hins_wf
  case ld1 d sa m =>
    obtain ⟨hdOk, haOk, bs, hbs, hfit, hstep⟩ :=
      sim_ld_k hrel hfr (by decide) rfl hins_wf.1 hins_wf.2 hnottrap
    have hld := ld1_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hfit)
    simp only [u64_ofBitVec_toBitVec] at hld
    let vv := ld1 c.mem (Frame.get c.lo c.hi sa haOk hhi).toUSize hfit &&& m
    let p := Frame.set c.lo c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _,
      ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩, by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [Frame.withSet_eq],
      by rw [← hld]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1
           vv hdOk hhi⟩
  case ld2 d sa m =>
    obtain ⟨hdOk, haOk, bs, hbs, hfit, hstep⟩ :=
      sim_ld_k hrel hfr (by decide) rfl hins_wf.1 hins_wf.2 hnottrap
    have hld := ld2_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hfit)
    simp only [u64_ofBitVec_toBitVec] at hld
    let vv := ld2 c.mem (Frame.get c.lo c.hi sa haOk hhi).toUSize hfit hmem &&& m
    let p := Frame.set c.lo c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _,
      ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩, by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
         rw [Frame.withSetCold_eq, Frame.withSet_eq],
      by rw [← hld]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1
           vv hdOk hhi⟩
  case ld4 d sa m =>
    obtain ⟨hdOk, haOk, bs, hbs, hfit, hstep⟩ :=
      sim_ld_k hrel hfr (by decide) rfl hins_wf.1 hins_wf.2 hnottrap
    have hld := ld4_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hfit)
    simp only [u64_ofBitVec_toBitVec] at hld
    let vv := ld4 c.mem (Frame.get c.lo c.hi sa haOk hhi).toUSize hfit hmem &&& m
    let p := Frame.set c.lo c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _,
      ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩, by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [Frame.withSet_eq],
      by rw [← hld]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1
           vv hdOk hhi⟩
  case ld8 d sa m =>
    obtain ⟨hdOk, haOk, bs, hbs, hfit, hstep⟩ :=
      sim_ld_k hrel hfr (by decide) rfl hins_wf.1 hins_wf.2 hnottrap
    have hld := ld8_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hfit)
    simp only [u64_ofBitVec_toBitVec] at hld
    let vv := ld8 c.mem (Frame.get c.lo c.hi sa haOk hhi).toUSize hfit hmem &&& m
    let p := Frame.set c.lo c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _,
      ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩, by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [Frame.withSet_eq],
      by rw [← hld]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1
           vv hdOk hhi⟩
  case ldBool =>
    obtain ⟨hdOk, haOk, hoff, hle1, hstep, hrel'⟩ :=
      sim_ldBool hwf hrel hfn hfr hle hlt hr hget hins_wf.1 hins_wf.2 hnottrap
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, fun _ _ => ⟨hoff, hle1⟩⟩⟩,
      h_uget, _, _, by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [Frame.withSet_eq], hrel'⟩
  case st1 =>
    obtain ⟨hvOk, haOk, oldBs, hload, hfit, hstep⟩ :=
      sim_st_prep hrel hfr (by decide) hins_wf.1 hins_wf.2 hnottrap
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hvOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      sim_st_finish hwf hrel hfn hfr hle hlt hr hget rfl (by decide) hload (st1_eq_spec ..)⟩
  case st2 =>
    obtain ⟨hvOk, haOk, oldBs, hload, hfit, hstep⟩ :=
      sim_st_prep hrel hfr (by decide) hins_wf.1 hins_wf.2 hnottrap
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hvOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      sim_st_finish hwf hrel hfn hfr hle hlt hr hget rfl (by decide) hload (st2_eq_spec ..)⟩
  case st4 =>
    obtain ⟨hvOk, haOk, oldBs, hload, hfit, hstep⟩ :=
      sim_st_prep hrel hfr (by decide) hins_wf.1 hins_wf.2 hnottrap
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hvOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      sim_st_finish hwf hrel hfn hfr hle hlt hr hget rfl (by decide) hload (st4_eq_spec ..)⟩
  case st8 =>
    obtain ⟨hvOk, haOk, oldBs, hload, hfit, hstep⟩ :=
      sim_st_prep hrel hfr (by decide) hins_wf.1 hins_wf.2 hnottrap
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hvOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      sim_st_finish hwf hrel hfn hfr hle hlt hr hget rfl (by decide) hload (st8_eq_spec ..)⟩

/-- Bridge between `VM.stepSafe` and `AVM.dstep` via `Instr.sem`. -/
public theorem stepSafe_eq_dstep {P : Prog} {a : AVM.State} {c : VM.State}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c) (hnottrap : AVM.step P a ≠ .trap) :
    ∃ (hs : VM.SafeStep P c),
      match AVM.dstep P (P.code.uget c.pc hs.hpc).sem a, VM.stepSafe P c hs with
      | .done rs m', .done rs' mem' => rs' = rs ∧ MemRefines mem' m'
      | .next a', .next c' => StateRel P a' c'
      | _, _ => False := by
  have ⟨_, hapc, hmem, _, _, ⟨fn, hfn, hfr, hle, hlt, hr⟩, _⟩ := hrel
  have ⟨_, _, hbound, _, hwfr⟩ := prog_wf_fn_props hwf hfn
  obtain ⟨ins, hget, hins_wf⟩ := wfRange_getElem fn.entry.toNat fn.codeLen.toNat a.pc hwfr hle hlt
  have hpc : c.pc.toNat < P.code.size := by omega
  have h_uget : P.code.uget c.pc hpc = ins := by
    have := Array.getElem?_eq_some_iff.mp hget
    simpa [Array.uget, ← hapc] using this.2
  have hnottrap' : AVM.dstep P ins.sem a ≠ .trap := by
    unfold AVM.step at hnottrap; rw [hget] at hnottrap; exact hnottrap
  have hhi := hfr.hi_lt_usize
  cases ins
  case jmp tgt =>
    obtain ⟨hd, hrel'⟩ := sim_jmp hrel hfn hfr hr tgt (by simpa [Instr.wf] using hins_wf)
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ trivial⟩, ?_⟩
    have hstep : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ trivial⟩ =
        .next ⟨tgt.toUSize, c.lo, c.hi, c.mem, c.stk, c.retCount⟩ := by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl
    rw [hstep, h_uget, hd]; exact hrel'
  case jnz slotC tgt =>
    unfold Instr.wf at hins_wf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hins_wf
    obtain ⟨hcOk, hd, hrel'⟩ := sim_jnz hwf hrel hfn hfr hle hlt hr hget hins_wf.1 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ hcOk⟩, ?_⟩
    have hstep : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ hcOk⟩ =
        .next ⟨if Frame.get c.lo c.hi slotC hcOk hhi != 0 then tgt.toUSize else c.pc + 1,
          c.lo, c.hi, c.mem, c.stk, c.retCount⟩ := by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl
    rw [hstep, h_uget, hd]; exact hrel'
  case call fnIdx argBase retBase =>
    obtain ⟨hfnIdx, harg, har, hd, c', hexec, hrel'⟩ :=
      sim_call hwf hrel hfn hfr hle hlt hr hget hins_wf
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hfnIdx, fun _ => ⟨harg, har⟩⟩⟩, ?_⟩
    have hstep : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ ⟨hfnIdx, fun _ => ⟨harg, har⟩⟩⟩ =
        .next c' := by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; exact hexec
    rw [hstep, h_uget, hd]; exact hrel'
  case ret resBase =>
    obtain ⟨hres, hstk, hmatch⟩ := sim_ret hwf hrel hfn hfr hr hins_wf
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hres, hstk⟩⟩, ?_⟩
    have hstep : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ ⟨hres, hstk⟩⟩ =
        VM.execRet c.lo c.hi c.mem c.stk c.retCount resBase hhi hres hstk := by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl
    rw [hstep, h_uget]; exact hmatch
  case trap =>
    exact absurd (by simp [Instr.sem, AVM.dstep]) hnottrap'
  case ld1 | ld2 | ld4 | ld8 | ldBool | st1 | st2 | st4 | st8 =>
    obtain ⟨hs, h_ug, a', c', hd, hstep, hrel'⟩ :=
      stepSafe_eq_dstep_mem hwf hrel hfn hfr hle hlt hr _ hget hins_wf hnottrap' trivial
    refine ⟨hs, ?_⟩; rw [hd, hstep]; exact hrel'
  case select | addc | subb | umulw | smulw | udiv | sdiv | urem | srem
     | udiv0 | sdiv0 | clz | ctz | popcnt | bswap =>
    obtain ⟨hs, h_ug, a', c', hd, hstep, hrel'⟩ :=
      stepSafe_eq_dstep_alu2 hwf hrel hfn hfr hle hlt hr _ hget hins_wf hnottrap' trivial
    refine ⟨hs, by rw [hd, hstep]; exact hrel'⟩
  all_goals
    obtain ⟨hs, h_ug, a', c', hd, hstep, hrel'⟩ :=
      stepSafe_eq_dstep_alu1 hwf hrel hfn hfr hle hlt hr _ hget hins_wf trivial
    refine ⟨hs, by rw [hd, hstep]; exact hrel'⟩

/-- Single-step lock-step simulation between `AVM.step` and `VM.stepSafe`. -/
public theorem stepSafe_sim {P : Prog} {a : AVM.State} {c : VM.State}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c) (hnottrap : AVM.step P a ≠ .trap) :
    ∃ (hs : VM.SafeStep P c),
      match AVM.step P a, VM.stepSafe P c hs with
      | .done rs m', .done rs' mem' => rs' = rs ∧ MemRefines mem' m'
      | .next a', .next c' => StateRel P a' c'
      | _, _ => False := by
  obtain ⟨hs, hmatch⟩ := stepSafe_eq_dstep hwf hrel hnottrap
  obtain ⟨_, hapc, _, _, _, ⟨fn, hfn, _, hle, hlt, _⟩, _⟩ := hrel
  have ⟨_, _, hbound, _, hwfr⟩ := prog_wf_fn_props hwf hfn
  obtain ⟨ins, hget, _⟩ := wfRange_getElem fn.entry.toNat fn.codeLen.toNat a.pc hwfr hle hlt
  have h_uget : P.code.uget c.pc hs.hpc = ins := by
    have := Array.getElem?_eq_some_iff.mp hget
    simpa [Array.uget, ← hapc] using this.2
  refine ⟨hs, ?_⟩
  unfold AVM.step; rw [hget, ← h_uget]; exact hmatch

/-! ## 7. Main Refinement Theorem (`vm_refines`) & Entry Init Helper -/

private theorem vm_refines_halts {P : Prog} {n : Nat} {a : AVM.State} {c : VM.State}
    {rs : List UInt64} {m' : Mem 64} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hrun : AVM.run P n a = .done rs m') :
    ∃ (hs : VM.SafeHalts P c),
      let res := VM.runSafe P c.pc c.lo c.hi c.mem c.stk c.retCount hs
      res.1 = rs ∧ MemRefines res.2 m' := by
  induction n generalizing a c with
  | zero => cases hrun
  | succ k ih =>
    unfold AVM.run at hrun
    cases hstep : AVM.step P a with
    | trap => simp [hstep] at hrun
    | done rsA mA =>
      rw [hstep] at hrun; cases hrun
      obtain ⟨hs_step, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs_step with
      | next _ => simp [hvm] at hmatch
      | done rs' mem' =>
        simp only [hvm] at hmatch
        have hhalts : VM.SafeHalts P c := ⟨0, .zero hs_step ⟨rs', mem', hvm⟩⟩
        refine ⟨hhalts, ?_⟩; dsimp only
        have hres : VM.stepSafe P ⟨c.pc, c.lo, c.hi, c.mem, c.stk, c.retCount⟩ hhalts.safeStep =
            .done rs' mem' := hvm
        rw [VM.runSafe]; split
        · next rs1 mem1 heq => cases heq.symm.trans hres; exact hmatch
        · next pc1 lo1 hi1 mem1 stk1 rc1 heq => cases heq.symm.trans hres
    | next a' =>
      rw [hstep] at hrun
      obtain ⟨hs_step, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs_step with
      | done _ _ => simp [hvm] at hmatch
      | next c' =>
        simp only [hvm] at hmatch
        obtain ⟨hhalts', hres'⟩ := ih hmatch hrun
        obtain ⟨m_steps, hm⟩ := hhalts'
        have hhalts : VM.SafeHalts P c :=
          ⟨m_steps + 1, .succ hs_step fun s' hs' => by
            have heq : s' = c' := by cases hs'.symm.trans hvm; rfl
            subst heq; exact hm⟩
        refine ⟨hhalts, ?_⟩
        dsimp only
        have hres : VM.stepSafe P ⟨c.pc, c.lo, c.hi, c.mem, c.stk, c.retCount⟩ hhalts.safeStep =
            .next c' := hvm
        rw [VM.runSafe]; split
        · next rs1 mem1 heq =>
          have : VM.StepOut.done rs1 mem1 = .next c' := heq.symm.trans hres
          cases this
        · next pc1 lo1 hi1 mem1 stk1 rc1 heq =>
          have heq' : VM.StepOut.next ⟨pc1, lo1, hi1, mem1, stk1, rc1⟩ = .next c' :=
            heq.symm.trans hres
          cases heq'; exact hres'

/-- **Lock-step refinement theorem (`vm_refines`)**:
For any well-formed program `P`, related states `StateRel P a c`, and terminating abstract run
`AVM.run P n a = .done rs m'`, there exists a constructive `VM.SafeHalts P c` certificate
such that fuel-free `VM.runSafe` returns the exact same result words `rs` and a `ByteArray`
memory refining `m'` at `base = 0`. -/
public theorem vm_refines {P : Prog} {n : Nat} {a : AVM.State} {c : VM.State}
    {rs : List UInt64} {m' : Mem 64}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hrun : AVM.run P n a = .done rs m') :
    ∃ (hs : VM.SafeHalts P c),
      let (rs', mem') := VM.runSafe P c.pc c.lo c.hi c.mem c.stk c.retCount hs
      rs' = rs ∧ MemRefines mem' m' :=
  vm_refines_halts hwf hrel hrun

/-! ## 8. Concrete Entry Initialization Helper (for Tests & Entry Bridge) -/

@[expose] public def writeArgListAux (lo : R16) (hi : ByteArray) (numSlots i : UInt16)
    (hhi : hi.size = (numSlots.toNat - 16) * 8) (hsz : hi.size < USize.size) :
    List UInt64 → R16 × ByteArray
  | [] => (lo, hi)
  | v :: vs =>
    if hlt : i.toNat < numSlots.toNat then
      have hslot : Frame.SlotOk hi i := fun h16 => by rw [hhi]; omega
      let p := Frame.set lo hi i v hslot hsz
      have hhi' : p.2.size = (numSlots.toNat - 16) * 8 := (Frame.set_size ..).trans hhi
      have hsz' : p.2.size < USize.size := by rw [Frame.set_size]; exact hsz
      writeArgListAux p.1 p.2 numSlots (i + 1) hhi' hsz' vs
    else
      (lo, hi)

/-- Initialize a concrete `VM.State` for function `fn` with encoded `args` and `mem`. -/
@[expose] public def initVMState (fn : FnInfo) (args : List UInt64) (mem : ByteArray) : VM.State :=
  let hi0 := Frame.initSpill fn.numSlots
  let p := writeArgListAux R16.zero hi0 fn.numSlots 0
    (Frame.initSpill_size fn.numSlots) (Frame.initSpill_lt_usize fn.numSlots) args
  ⟨fn.entry.toUSize, p.1, p.2, mem, [], fn.retCount⟩

private theorem writeArgListAux_rel (lo : R16) (hi : ByteArray) (af : List UInt64)
    (numSlots i : UInt16) (args : List UInt64)
    (hfr : FrameRel numSlots af lo hi)
    (hle : i.toNat + args.length ≤ numSlots.toNat) :
    let p := writeArgListAux lo hi numSlots i hfr.2.1 hfr.hi_lt_usize args
    FrameRel numSlots (AVM.writeSlice af i.toNat args) p.1 p.2 := by
  induction args generalizing lo hi af i with
  | nil => exact hfr
  | cons v vs ih =>
    unfold writeArgListAux
    have hlt : i.toNat < numSlots.toNat := by simp at hle; omega
    simp only [hlt, ↓reduceDIte]
    have hslot : Frame.SlotOk hi i := hfr.slotOk hlt
    have hfr' := hfr.set hlt v hslot hfr.hi_lt_usize
    have hns : numSlots.toNat < 65536 := numSlots.toBitVec.isLt
    have h1 : (1 : UInt16).toNat = 1 := rfl
    have hi1 : (i + 1).toNat = i.toNat + 1 := Frame.u16_add_toNat (by omega)
    have hih := ih _ _ (AVM.frameSet af i v) (i + 1) hfr'
      (by simp only [List.length_cons] at hle; omega)
    simpa [AVM.writeSlice, AVM.frameSet, hi1] using hih

/-- Entry initialization lemma establishing `StateRel` for `initVMState` against `AVM.init`. -/
public theorem stateRel_of_init {P : Prog} {entry : String} {idx : Nat} {fn : FnInfo}
    {args : List UInt64} {m : Mem 64} {mem : ByteArray}
    (hwf : Prog.wf P = true) (hclosed : P.closed = true)
    (hfind : P.findFn entry = some idx) (hfn : P.fns[idx]? = some fn)
    (hargs : args.length ≤ fn.arity.toNat)
    (hmem : mem.size < USize.size) (href : MemRefines mem m) :
    StateRel P (AVM.init P entry args m) (initVMState fn args mem) := by
  have hfn_lt : idx < P.fns.size := (Array.getElem?_eq_some_iff.mp hfn).1
  have hfn_mem : fn ∈ P.fns.toList :=
    Array.mem_toList_iff.mpr ((Array.getElem?_eq_some_iff.mp hfn).2 ▸ Array.getElem_mem hfn_lt)
  have ⟨_, hlen, _, har, _⟩ := prog_wf_fn_props hwf hfn_mem
  have hle : args.length ≤ fn.numSlots.toNat := Nat.le_trans hargs har
  have hfr0 := FrameRel.initZero fn.numSlots
  have h0 : (0 : UInt16).toNat = 0 := rfl
  have hfr := writeArgListAux_rel R16.zero (Frame.initSpill fn.numSlots)
    (AVM.initFrame fn.numSlots.toNat []) fn.numSlots 0 args hfr0
    (by rw [h0, Nat.zero_add]; exact hle)
  rw [h0, ← initFrame_eq_writeSlice_zero fn.numSlots.toNat args hle] at hfr
  unfold AVM.init initVMState
  simp only [hfind, hfn]
  refine ⟨hclosed, ?_, hmem, href, rfl, ?_, by simp [StackRel]⟩
  · exact (VM.u32_toUSize_toNat fn.entry).symm
  · exact ⟨fn, hfn_mem, hfr, le_refl _, Nat.lt_add_of_pos_right hlen, rfl⟩

end LeanQbe.T.FastInterp
