/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.VMSuperLemmas
public import LeanQbe.T.FastInterp.FrameLemmas
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.AVMFrameLemmas
public import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Concrete VM Refinement & Lock-Step Simulation (`LeanQbe.T.FastInterp.VMLemmas`)

Proofs (`<= std3`, zero FFI, strict module imports, never assuming `USize.size = 2^64`):
- Re-exports `Prog.closed`, `StackRel`, `StateRel` from `VMSuperLemmas`.
- `stepSafe_eq_dstep` and `stepSafe_sim` (factored by family + `stepSafe_eq_dstep_super`).
- `vm_refines`: total-correctness refinement from `AVM.run P n a = .done rs m'` to
  `∃ (hs : VM.SafeHalts P c), VM.runSafe ... hs = (rs', mem')` with `rs' = rs ∧ MemRefines mem' m'`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. Per-Family Step Simulation Helpers -/

private theorem sim_const {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    (d : Slot) (imm : UInt64) (hget : P.code[a.pc]? = some (Instr.movI d imm))
    (hd : d.toNat < fn.numSlots.toNat) :
    ∃ hslot : Frame.SlotOk c.hi d,
      let hi' := Frame.set c.hi d imm hslot hfr.hi_lt_usize
      AVM.dstep P (Instr.movI d imm).sem a =
        .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d imm } ∧
      StateRel P
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d imm }
        ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩ := by
  have hslot := hfr.slotOk hd
  refine ⟨hslot, rfl, stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd imm hslot _⟩

private theorem sim_un {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {d slotA : Slot} {f : UInt64 → UInt64}
    (hsem : ins.sem = .un f d slotA)
    (hd : d.toNat < fn.numSlots.toNat) (ha : slotA.toNat < fn.numSlots.toNat) :
    ∃ (hdOk : Frame.SlotOk c.hi d) (haOk : Frame.SlotOk c.hi slotA),
      let va := Frame.get c.hi slotA haOk hfr.hi_lt_usize
      let hi' := Frame.set c.hi d (f va) hdOk hfr.hi_lt_usize
      AVM.dstep P ins.sem a =
        .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va) } ∧
      StateRel P
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va) }
        ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩ := by
  have hdOk := hfr.slotOk hd
  have haOk := hfr.slotOk ha
  refine ⟨hdOk, haOk, ?_, ?_⟩
  · rw [hsem]; unfold AVM.dstep; rw [hfr.get ha haOk hfr.hi_lt_usize]
  · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget hnot hd _ hdOk _

private theorem sim_bin {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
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
      let va := Frame.get c.hi slotA haOk hfr.hi_lt_usize
      let vb := Frame.get c.hi slotB hbOk hfr.hi_lt_usize
      let hi' := Frame.set c.hi d (f va vb) hdOk hfr.hi_lt_usize
      AVM.dstep P ins.sem a =
        .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va vb) } ∧
      StateRel P
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va vb) }
        ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩ := by
  have hdOk := hfr.slotOk hd
  have haOk := hfr.slotOk ha
  have hbOk := hfr.slotOk hb
  refine ⟨hdOk, haOk, hbOk, ?_, ?_⟩
  · rw [hsem]; unfold AVM.dstep
    rw [hfr.get ha haOk hfr.hi_lt_usize, hfr.get hb hbOk hfr.hi_lt_usize]
  · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget hnot hd _ hdOk _

private theorem sim_binI {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {d slotA : Slot} {imm : UInt64} {f : UInt64 → UInt64 → UInt64}
    (hsem : ins.sem = .binI f d slotA imm)
    (hd : d.toNat < fn.numSlots.toNat) (ha : slotA.toNat < fn.numSlots.toNat) :
    ∃ (hdOk : Frame.SlotOk c.hi d) (haOk : Frame.SlotOk c.hi slotA),
      let va := Frame.get c.hi slotA haOk hfr.hi_lt_usize
      let hi' := Frame.set c.hi d (f va imm) hdOk hfr.hi_lt_usize
      AVM.dstep P ins.sem a =
        .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va imm) } ∧
      StateRel P
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d (f va imm) }
        ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩ := by
  have hdOk := hfr.slotOk hd
  have haOk := hfr.slotOk ha
  refine ⟨hdOk, haOk, ?_, ?_⟩
  · rw [hsem]; unfold AVM.dstep; rw [hfr.get ha haOk hfr.hi_lt_usize]
  · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget hnot hd _ hdOk _

private theorem sim_bin2 {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {d0 d1 slotA slotB : Slot} {f : UInt64 → UInt64 → UInt64 × UInt64}
    (hsem : ins.sem = .bin2 f d0 d1 slotA slotB)
    (hd0 : d0.toNat < fn.numSlots.toNat) (hd1 : d1.toNat < fn.numSlots.toNat)
    (ha : slotA.toNat < fn.numSlots.toNat) (hb : slotB.toNat < fn.numSlots.toNat) :
    ∃ (hd0Ok : Frame.SlotOk c.hi d0) (hd1Ok : Frame.SlotOk c.hi d1)
      (haOk : Frame.SlotOk c.hi slotA) (hbOk : Frame.SlotOk c.hi slotB),
      let va := Frame.get c.hi slotA haOk hfr.hi_lt_usize
      let vb := Frame.get c.hi slotB hbOk hfr.hi_lt_usize
      let r := f va vb
      let hi1 := Frame.set c.hi d0 r.1 hd0Ok hfr.hi_lt_usize
      let hd1' : Frame.SlotOk hi1 d1 := by
        unfold Frame.SlotOk; rw [Frame.set_size]; exact hd1Ok
      let hhi1 : hi1.size < USize.size :=
        (Frame.set_size c.hi d0 r.1 hd0Ok hfr.hi_lt_usize) ▸ hfr.hi_lt_usize
      let hi2 := Frame.set hi1 d1 r.2 hd1' hhi1
      AVM.dstep P ins.sem a =
        .next { a with
          pc := a.pc + 1
          frame := AVM.frameSet (AVM.frameSet a.frame d0 r.1) d1 r.2 } ∧
      StateRel P
        { a with
          pc := a.pc + 1
          frame := AVM.frameSet (AVM.frameSet a.frame d0 r.1) d1 r.2 }
        ⟨c.pc + 1, hi2, c.mem, c.stk, c.retCount⟩ := by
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
    have hfr1 := hfr.set hd0 (f (Frame.get c.hi slotA haOk hfr.hi_lt_usize)
      (Frame.get c.hi slotB hbOk hfr.hi_lt_usize)).1 hd0Ok hfr.hi_lt_usize
    have hfr2 := hfr1.set hd1 (f (Frame.get c.hi slotA haOk hfr.hi_lt_usize)
      (Frame.get c.hi slotB hbOk hfr.hi_lt_usize)).2
      (by unfold Frame.SlotOk; rw [Frame.set_size]; exact hd1Ok)
      ((Frame.set_size c.hi d0 _ hd0Ok hfr.hi_lt_usize) ▸ hfr.hi_lt_usize)
    refine ⟨hclosed, ?_, hmem, href, har, ?_, hstk⟩
    · dsimp only; rw [hpc1, hapc]
    · exact ⟨fn, hfn, hfr2, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩

private theorem sim_tern2 {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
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
      let va := Frame.get c.hi slotA haOk hfr.hi_lt_usize
      let vb := Frame.get c.hi slotB hbOk hfr.hi_lt_usize
      let vc := Frame.get c.hi slotC hcOk hfr.hi_lt_usize
      let r := f va vb vc
      let hi1 := Frame.set c.hi d0 r.1 hd0Ok hfr.hi_lt_usize
      let hd1' : Frame.SlotOk hi1 d1 := by
        unfold Frame.SlotOk; rw [Frame.set_size]; exact hd1Ok
      let hhi1 : hi1.size < USize.size :=
        (Frame.set_size c.hi d0 r.1 hd0Ok hfr.hi_lt_usize) ▸ hfr.hi_lt_usize
      let hi2 := Frame.set hi1 d1 r.2 hd1' hhi1
      AVM.dstep P ins.sem a =
        .next { a with
          pc := a.pc + 1
          frame := AVM.frameSet (AVM.frameSet a.frame d0 r.1) d1 r.2 } ∧
      StateRel P
        { a with
          pc := a.pc + 1
          frame := AVM.frameSet (AVM.frameSet a.frame d0 r.1) d1 r.2 }
        ⟨c.pc + 1, hi2, c.mem, c.stk, c.retCount⟩ := by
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
    let r := f (Frame.get c.hi slotA haOk hfr.hi_lt_usize)
      (Frame.get c.hi slotB hbOk hfr.hi_lt_usize)
      (Frame.get c.hi slotC hcOk hfr.hi_lt_usize)
    have hfr1 := hfr.set hd0 r.1 hd0Ok hfr.hi_lt_usize
    have hfr2 := hfr1.set hd1 r.2
      (by unfold Frame.SlotOk; rw [Frame.set_size]; exact hd1Ok)
      ((Frame.set_size c.hi d0 r.1 hd0Ok hfr.hi_lt_usize) ▸ hfr.hi_lt_usize)
    refine ⟨hclosed, ?_, hmem, href, har, ?_, hstk⟩
    · dsimp only; rw [hpc1, hapc]
    · exact ⟨fn, hfn, hfr2, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩

/-! ## 2. Memory Load / Store Simulation Helpers -/

private theorem sim_ld_k {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hrel : StateRel P a c) (hfr : FrameRel fn.numSlots a.frame c.hi)
    {k : Nat} (hk : 1 ≤ k) {d slotA : Slot} {mask : UInt64} {ins : Instr}
    (hsem : ins.sem = .ld k false d slotA mask)
    (hd : d.toNat < fn.numSlots.toNat) (ha : slotA.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P ins.sem a ≠ .trap) :
    ∃ (_hdOk : Frame.SlotOk c.hi d) (haOk : Frame.SlotOk c.hi slotA)
      (bs : List UInt8),
      let addr := Frame.get c.hi slotA haOk hfr.hi_lt_usize
      a.mem.loadBytes addr.toBitVec k = some bs ∧
      addr.toUSize.toNat + (k - 1) < c.mem.size ∧
      AVM.dstep P ins.sem a =
        .next { a with
          pc := a.pc + 1
          frame := AVM.frameSet a.frame d (UInt64.ofNat (Nat.ofBytes bs) &&& mask) } := by
  have hdOk := hfr.slotOk hd
  have haOk := hfr.slotOk ha
  have hmem := hrel.mem_sz
  have href := hrel.mem_ref
  rw [hsem] at hnottrap ⊢
  unfold AVM.dstep at hnottrap ⊢
  dsimp only at hnottrap ⊢
  rw [← hfr.get ha haOk hfr.hi_lt_usize] at hnottrap ⊢
  cases hm : AVM.memLoad a.mem k false (Frame.get c.hi slotA haOk hfr.hi_lt_usize) mask with
  | none => simp [hm] at hnottrap
  | some v =>
    obtain ⟨bs, hbs, hfit, hv⟩ := memLoad_bytes_spec hk hmem href hm
    have hadr := addr_toUSize_toNat hk hfit hmem
    refine ⟨hdOk, haOk, bs, hbs, hadr.2, ?_⟩
    simp [hv]

private theorem sim_ldBool {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {d slotA : Slot} (hget : P.code[a.pc]? = some (Instr.ldBool d slotA))
    (hd : d.toNat < fn.numSlots.toNat) (ha : slotA.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P (Instr.ldBool d slotA).sem a ≠ .trap) :
    ∃ (hdOk : Frame.SlotOk c.hi d) (haOk : Frame.SlotOk c.hi slotA)
      (hoff : (Frame.get c.hi slotA haOk hfr.hi_lt_usize).toUSize.toNat < c.mem.size),
      let v := ld1 c.mem (Frame.get c.hi slotA haOk hfr.hi_lt_usize).toUSize hoff
      v ≤ 1 ∧
      AVM.dstep P (Instr.ldBool d slotA).sem a =
        .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v } ∧
      StateRel P
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v }
        ⟨c.pc + 1, Frame.set c.hi d v hdOk hfr.hi_lt_usize, c.mem, c.stk, c.retCount⟩ := by
  have hdOk := hfr.slotOk hd
  have haOk := hfr.slotOk ha
  have hmem := hrel.mem_sz
  have href := hrel.mem_ref
  unfold Instr.sem at hnottrap ⊢
  unfold AVM.dstep at hnottrap ⊢
  dsimp only at hnottrap ⊢
  rw [← hfr.get ha haOk hfr.hi_lt_usize] at hnottrap ⊢
  cases hm : AVM.memLoad a.mem 1 true (Frame.get c.hi slotA haOk hfr.hi_lt_usize) 1 with
  | none => simp [hm] at hnottrap
  | some v =>
    unfold AVM.memLoad at hm
    simp only [Option.bind_eq_some_iff, ↓reduceIte] at hm
    obtain ⟨i, hi, hiv⟩ := hm
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
    obtain ⟨bs, hbs, rfl⟩ := hi
    have hfit := (memRefines_loadBytes href hmem (by decide) hbs).1
    have hadr := addr_toUSize_toNat (k := 1) (by decide) hfit hmem
    have hoff : (Frame.get c.hi slotA haOk hfr.hi_lt_usize).toUSize.toNat < c.mem.size :=
      by omega
    have hld : ld1 c.mem (Frame.get c.hi slotA haOk hfr.hi_lt_usize).toUSize hoff =
        UInt64.ofNat (Nat.ofBytes bs) := by
      simpa [u64_ofBitVec_toBitVec] using ld1_of_loadBytes href hmem hbs hoff
    have hv_eq : v = ld1 c.mem (Frame.get c.hi slotA haOk hfr.hi_lt_usize).toUSize hoff ∧
        ld1 c.mem (Frame.get c.hi slotA haOk hfr.hi_lt_usize).toUSize hoff ≤ 1 := by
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

private theorem sim_st_prep {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hrel : StateRel P a c) (hfr : FrameRel fn.numSlots a.frame c.hi)
    {k : Nat} (hk : 1 ≤ k) {slotV slotA : Slot}
    (hv : slotV.toNat < fn.numSlots.toNat) (ha : slotA.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P (.st k slotV slotA) a ≠ .trap) :
    ∃ (hvOk : Frame.SlotOk c.hi slotV) (haOk : Frame.SlotOk c.hi slotA)
      (oldBs : List UInt8),
      let vv := Frame.get c.hi slotV hvOk hfr.hi_lt_usize
      let addr := Frame.get c.hi slotA haOk hfr.hi_lt_usize
      a.mem.loadBytes addr.toBitVec k = some oldBs ∧
      addr.toUSize.toNat + (k - 1) < c.mem.size ∧
      AVM.dstep P (.st k slotV slotA) a =
        .next { a with
          pc := a.pc + 1
          mem := a.mem.storeBytes addr.toBitVec (Nat.toBytes k vv.toNat) } := by
  have hvOk := hfr.slotOk hv
  have haOk := hfr.slotOk ha
  have hmem := hrel.mem_sz
  have href := hrel.mem_ref
  unfold AVM.dstep at hnottrap ⊢
  dsimp only at hnottrap ⊢
  rw [← hfr.get hv hvOk hfr.hi_lt_usize, ← hfr.get ha haOk hfr.hi_lt_usize] at hnottrap ⊢
  unfold AVM.memStore at hnottrap ⊢
  cases hi : a.mem.loadInt (Frame.get c.hi slotA haOk hfr.hi_lt_usize).toBitVec k with
  | none => simp [hi] at hnottrap
  | some _ =>
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
    obtain ⟨oldBs, hload, -⟩ := hi
    have hfit := (memRefines_loadBytes href hmem hk hload).1
    have hadr := addr_toUSize_toNat hk hfit hmem
    refine ⟨hvOk, haOk, oldBs, hload, hadr.2, ?_⟩
    dsimp only
    rw [mem_storeInt_def, int_toBytes_natCast']

/-! ## 3. Control-Flow (`jmp`, `jnz`, `call`, `ret`) Simulation Helpers -/

private theorem sim_jmp {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hrel : StateRel P a c) (hfn : fn ∈ P.fns.toList)
    (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hr : a.retCount = fn.retCount.toNat)
    (tgt : UInt32) (htgt : tgtInRange fn tgt = true) :
    AVM.dstep P (Instr.jmp tgt).sem a = .next { a with pc := tgt.toNat } ∧
    StateRel P { a with pc := tgt.toNat }
      ⟨tgt.toUSize, c.hi, c.mem, c.stk, c.retCount⟩ := by
  unfold tgtInRange at htgt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htgt
  obtain ⟨hclosed, _, hmem, href, har, _, hstk⟩ := hrel
  refine ⟨rfl, hclosed, ?_, hmem, href, har, ?_, hstk⟩
  · dsimp; exact (VM.u32_toUSize_toNat tgt).symm
  · exact ⟨fn, hfn, hfr, htgt.1, htgt.2, hr⟩

private theorem sim_jnz {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {slotC : Slot} {tgt : UInt32}
    (hget : P.code[a.pc]? = some (Instr.jnz slotC tgt))
    (hc : slotC.toNat < fn.numSlots.toNat) (htgt : tgtInRange fn tgt = true) :
    ∃ hcOk : Frame.SlotOk c.hi slotC,
      let vc := Frame.get c.hi slotC hcOk hfr.hi_lt_usize
      let pcA' := if vc != 0 then tgt.toNat else a.pc + 1
      let pcC' := if vc != 0 then tgt.toUSize else c.pc + 1
      AVM.dstep P (Instr.jnz slotC tgt).sem a = .next { a with pc := pcA' } ∧
      StateRel P { a with pc := pcA' } ⟨pcC', c.hi, c.mem, c.stk, c.retCount⟩ := by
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
    by_cases hnz : Frame.get c.hi slotC hcOk hfr.hi_lt_usize != 0
    · simp only [hnz, ↓reduceIte]
      refine ⟨hclosed, (VM.u32_toUSize_toNat tgt).symm, hmem, href, har, ?_, hstk⟩
      exact ⟨fn, hfn, hfr, htgt.1, htgt.2, hr⟩
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hclosed, ?_, hmem, href, har, ?_, hstk⟩
      · dsimp only; rw [hpc1, hapc]
      · exact ⟨fn, hfn, hfr, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩

/-! ## 2. Frame & Program Initialization Lemmas -/

private theorem sim_call {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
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
      ∃ c', (VM.execCall P.fns c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩ fnIdx argBase retBase
          hfr.hi_lt_usize (fun _ hx => by cases hx) hfnIdx harg har).toStepOut = .next c' ∧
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
    · rw [VM.execCall_nil_toStepOut]
      refine ⟨_, rfl, ?_⟩
      obtain ⟨hclosed, hapc, hmem, href, har_eq, _, hstk⟩ := hrel
      have hpc_lt : c.pc.toNat < P.code.size := by omega
      have hpc1 := pc_add_one_toNat hpc_lt hcsz
      have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget rfl
      have hcopy := Frame.copySlice_rel (srcBase := argBase) (dstBase := 0)
        (count := (P.fns[fnIdx.toNat]).arity)
        hfr (FrameRel.initZero (P.fns[fnIdx.toNat]).numSlots)
        harg
        (VM.callee_slice_ok _ har)
        hfr.hi_lt_usize
        (Frame.initRegs_lt_usize _)
        (by rw [hcallee_eq]; exact hcall_wf.1)
        (by rw [show (0 : UInt16).toNat = 0 from rfl, Nat.zero_add]; exact har)
      have hzero_nat : (0 : UInt16).toNat = 0 := rfl
      rw [hzero_nat] at hcopy
      have hinit_eq := initFrame_eq_writeSlice_zero (P.fns[fnIdx.toNat]).numSlots.toNat
        (AVM.readSlice a.frame argBase.toNat (P.fns[fnIdx.toNat]).arity.toNat)
        (by rw [readSlice_length]; exact har)
      rw [← hinit_eq] at hcopy
      refine ⟨hclosed, ?_, hmem, href, ?_, ?_, ?_⟩
      · dsimp only; exact (VM.u32_toUSize_toNat _).symm
      · rfl
      · refine ⟨P.fns[fnIdx.toNat], hcallee_eq ▸ hcallee_mem, hcopy, by dsimp only; omega,
          by dsimp only; rw [hcallee_eq]; omega, rfl⟩
      · refine ⟨by rw [hpc1, hapc], har_eq.symm, rfl, fn, hfn, hfr,
            Nat.le_trans hle (Nat.le_succ _), hnext, hr, ?_, hstk⟩
        · rw [hcallee_eq]; exact hcall_wf.2

private theorem sim_callTable {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {tblIdx : UInt32} {idxSlot argBase retBase : Slot} {arity retCount : UInt16}
    (hget : P.code[a.pc]? = some (.callTable tblIdx idxSlot argBase retBase arity retCount))
    (hct_wf : (Instr.callTable tblIdx idxSlot argBase retBase arity retCount).wf P.fns fn = true)
    (hnottrap :
      AVM.dstep P (Instr.callTable tblIdx idxSlot argBase retBase arity retCount).sem a ≠ .trap) :
    ∃ (hsafe : VM.InstrSafe P c (.callTable tblIdx idxSlot argBase retBase arity retCount))
      (a' : AVM.State) (c' : VM.State),
      AVM.dstep P (Instr.callTable tblIdx idxSlot argBase retBase arity retCount).sem a = .next a' ∧
      (VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩
        hrel.mem_sz hfr.hi_lt_usize (fun _ hx => by cases hx) false
        (fun h => Bool.noConfusion h)
        (.callTable tblIdx idxSlot argBase retBase arity retCount) hsafe).toStepOut = .next c' ∧
      StateRel P a' c' := by
  unfold Instr.wf at hct_wf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hct_wf
  have hidxOk : Frame.SlotOk c.hi idxSlot := hfr.slotOk hct_wf.1.1
  have hhi := hfr.hi_lt_usize
  have hidxVal : AVM.frameGet a.frame idxSlot = Frame.get c.hi idxSlot hidxOk hhi :=
    (hfr.get hct_wf.1.1 hidxOk hhi).symm
  let vidx := Frame.get c.hi idxSlot hidxOk hhi
  have hnt := hnottrap
  unfold Instr.sem AVM.dstep at hnt
  dsimp only at hnt
  rw [hidxVal] at hnt
  split at hnt
  · next hv32' =>
    have hv32 : vidx.toNat < 2 ^ 32 := hv32'
    cases htblL : P.callTables[tblIdx.toNat]? with
    | none => simp [htblL] at hnt
    | some tbl =>
      simp only [htblL] at hnt
      have htblLt : tblIdx.toNat < P.callTables.size := (Array.getElem?_eq_some_iff.mp htblL).1
      have htblEq : P.callTables[tblIdx.toNat]'htblLt = tbl :=
        (Array.getElem?_eq_some_iff.mp htblL).2
      cases hfnE : tbl[(Frame.get c.hi idxSlot hidxOk hhi).toNat]? with
      | none => simp [hfnE] at hnt
      | some fnIdx =>
        simp only [hfnE] at hnt
        have hvLt : vidx.toNat < tbl.size := (Array.getElem?_eq_some_iff.mp hfnE).1
        have hfnIdxEq : tbl[vidx.toNat]'hvLt = fnIdx := (Array.getElem?_eq_some_iff.mp hfnE).2
        cases hfnL : P.fns[fnIdx.toNat]? with
        | none => simp [hfnL] at hnt
        | some callee =>
          simp only [hfnL] at hnt
          have hfnLt : fnIdx.toNat < P.fns.size := (Array.getElem?_eq_some_iff.mp hfnL).1
          have hcalleeEq : P.fns[fnIdx.toNat]'hfnLt = callee :=
            (Array.getElem?_eq_some_iff.mp hfnL).2
          by_cases hsig : (callee.arity == arity && callee.retCount == retCount) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at hsig
            have hcallee_mem : callee ∈ P.fns.toList :=
              Array.mem_toList_iff.mpr (hcalleeEq ▸ Array.getElem_mem hfnLt)
            have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
            have ⟨_, hclen, _, hcar, _⟩ := prog_wf_fn_props hwf hcallee_mem
            have harg : Frame.SliceOk c.hi argBase (P.fns[fnIdx.toNat]'hfnLt).arity := by
              rw [hcalleeEq, hsig.1]; exact hfr.sliceOk hct_wf.1.2
            have har :
                (P.fns[fnIdx.toNat]'hfnLt).arity.toNat ≤
                  (P.fns[fnIdx.toNat]'hfnLt).numSlots.toNat := by
              rw [hcalleeEq]; exact hcar
            have hfnIdxEq' :
                (P.callTables[tblIdx.toNat]'htblLt)[vidx.toNat]'(htblEq.symm ▸ hvLt) = fnIdx := by
              have hcongr : ∀ {a b : Array UInt32} (hab : a = b) (ha : vidx.toNat < a.size)
                  (hb : vidx.toNat < b.size), a[vidx.toNat]'ha = b[vidx.toNat]'hb := by
                intro a b hab ha hb; subst hab; rfl
              exact (hcongr htblEq _ hvLt).trans hfnIdxEq
            have hsafe : VM.InstrSafe P c
                (.callTable tblIdx idxSlot argBase retBase arity retCount) := by
              refine ⟨hidxOk, htblLt, fun hhi' hidx' htbl' => ?_⟩
              have hvEq : Frame.get c.hi idxSlot hidx' hhi' = vidx := rfl
              rw [hvEq]
              have hvLt' : vidx.toNat < (P.callTables[tblIdx.toNat]'htbl').size := by
                rw [htblEq]; exact hvLt
              refine ⟨hv32, hvLt', fun hv'' => ?_⟩
              have hfiEq : (P.callTables[tblIdx.toNat]'htbl')[vidx.toNat]'hv'' = fnIdx := hfnIdxEq'
              rw [hfiEq]
              refine ⟨hfnLt, fun hfn' => ?_⟩
              have hcEq : P.fns[fnIdx.toNat]'hfn' = callee := hcalleeEq
              exact ⟨hcEq ▸ hsig.1, hcEq ▸ hsig.2, harg, har⟩
            let fi := (P.callTables[tblIdx.toNat]'htblLt)[vidx.toNat]'(htblEq.symm ▸ hvLt)
            have hfiLt : fi.toNat < P.fns.size := by dsimp only [fi]; rw [hfnIdxEq']; exact hfnLt
            have hcalAt : P.fns[fi.toNat]'hfiLt = callee := by
              have h1 : P.fns[fi.toNat]'hfiLt = P.fns[fnIdx.toNat]'hfnLt := by
                congr 1; exact congrArg UInt32.toNat hfnIdxEq'
              exact h1.trans hcalleeEq
            have hargFi : Frame.SliceOk c.hi argBase (P.fns[fi.toNat]'hfiLt).arity := by
              rw [hcalAt, hsig.1]; exact hfr.sliceOk hct_wf.1.2
            have harFi :
                (P.fns[fi.toNat]'hfiLt).arity.toNat ≤ (P.fns[fi.toNat]'hfiLt).numSlots.toNat := by
              rw [hcalAt]; exact hcar
            let a' : AVM.State :=
              { pc := callee.entry.toNat
                frame := AVM.initFrame callee.numSlots.toNat
                  (AVM.readSlice a.frame argBase.toNat callee.arity.toNat)
                retCount := callee.retCount.toNat
                mem := a.mem
                stk := ⟨a.pc + 1, a.frame, a.retCount, retBase⟩ :: a.stk }
            let c' : VM.State :=
              ⟨(P.fns[fi.toNat]'hfiLt).entry.toUSize,
                Frame.copySlice c.hi argBase (Frame.initRegs (P.fns[fi.toNat]'hfiLt).numSlots) 0
                  (P.fns[fi.toNat]'hfiLt).arity hargFi (VM.callee_slice_ok _ harFi)
                  hhi (Frame.initRegs_lt_usize _),
                c.mem, ⟨c.pc + 1, c.hi, retBase, c.retCount⟩ :: c.stk,
                (P.fns[fi.toNat]'hfiLt).retCount⟩
            refine ⟨hsafe, a', c', ?_, ?_, ?_⟩
            · unfold Instr.sem AVM.dstep; dsimp only
              rw [hidxVal]
              simp only [hv32', ↓reduceIte, htblL, hfnE, hfnL, hsig.1, hsig.2,
                beq_self_eq_true, Bool.and_self]
              dsimp only [a']; rw [hsig.1, hsig.2]
            · dsimp only [VM.stepSafeAux]
              rw [VM.execCallTable_nil_toStepOut]
            · obtain ⟨hclosed, hapc, hmem, href, har_eq, _, hstk⟩ := hrel
              have hpc_lt : c.pc.toNat < P.code.size := by omega
              have hpc1 := pc_add_one_toNat hpc_lt hcsz
              have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget rfl
              have hcopy := Frame.copySlice_rel (srcBase := argBase) (dstBase := 0)
                (count := (P.fns[fi.toNat]'hfiLt).arity)
                hfr (FrameRel.initZero (P.fns[fi.toNat]'hfiLt).numSlots)
                hargFi (VM.callee_slice_ok _ harFi) hhi (Frame.initRegs_lt_usize _)
                (by rw [hcalAt, hsig.1]; exact hct_wf.1.2)
                (by rw [show (0 : UInt16).toNat = 0 from rfl, Nat.zero_add]; exact harFi)
              have hzero_nat : (0 : UInt16).toNat = 0 := rfl
              rw [hzero_nat] at hcopy
              have hinit_eq := initFrame_eq_writeSlice_zero (P.fns[fi.toNat]'hfiLt).numSlots.toNat
                (AVM.readSlice a.frame argBase.toNat (P.fns[fi.toNat]'hfiLt).arity.toNat)
                (by rw [readSlice_length]; exact harFi)
              rw [← hinit_eq] at hcopy
              refine ⟨hclosed, ?_, hmem, href, ?_, ?_, ?_⟩
              · dsimp only [a', c']; rw [← hcalAt]; exact (VM.u32_toUSize_toNat _).symm
              · dsimp only [a', c']; rw [← hcalAt]
              · refine ⟨P.fns[fi.toNat]'hfiLt, hcalAt.symm ▸ hcallee_mem, ?_,
                  by dsimp only [a']; rw [hcalAt]; omega,
                  by dsimp only [a']; rw [hcalAt]; omega, by dsimp only [a']; rw [hcalAt]⟩
                dsimp only [a', c']
                rw [← hcalAt]
                exact hcopy
              · refine ⟨by rw [hpc1, hapc], har_eq.symm, rfl, fn, hfn, hfr,
                  Nat.le_trans hle (Nat.le_succ _), hnext, hr, ?_, hstk⟩
                · dsimp only [a']; rw [hsig.2]; exact hct_wf.2
          · simp [hsig] at hnt
  · exact absurd rfl hnt

private theorem sim_callInd {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ptrSlot argBase retBase : Slot} {arity retCount : UInt16}
    (hget : P.code[a.pc]? = some (.callInd ptrSlot argBase retBase arity retCount))
    (hci_wf : (Instr.callInd ptrSlot argBase retBase arity retCount).wf P.fns fn = true)
    (hnottrap :
      AVM.dstep P (Instr.callInd ptrSlot argBase retBase arity retCount).sem a ≠ .trap) :
    ∃ (hsafe : VM.InstrSafe P c (.callInd ptrSlot argBase retBase arity retCount))
      (a' : AVM.State) (c' : VM.State),
      AVM.dstep P (Instr.callInd ptrSlot argBase retBase arity retCount).sem a = .next a' ∧
      (VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩
        hrel.mem_sz hfr.hi_lt_usize (fun _ hx => by cases hx) false
        (fun h => Bool.noConfusion h)
        (.callInd ptrSlot argBase retBase arity retCount) hsafe).toStepOut = .next c' ∧
      StateRel P a' c' := by
  unfold Instr.wf at hci_wf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hci_wf
  have hptrOk : Frame.SlotOk c.hi ptrSlot := hfr.slotOk hci_wf.1.1
  have hhi := hfr.hi_lt_usize
  have hptrVal : AVM.frameGet a.frame ptrSlot = Frame.get c.hi ptrSlot hptrOk hhi :=
    (hfr.get hci_wf.1.1 hptrOk hhi).symm
  let vptr := Frame.get c.hi ptrSlot hptrOk hhi
  have hnt := hnottrap
  unfold Instr.sem AVM.dstep at hnt
  dsimp only at hnt
  rw [hptrVal] at hnt
  change (match decodeFnHandle? vptr with
    | none => AVM.StepResult.trap
    | some fnIdx =>
      match P.fns[fnIdx.toNat]? with
      | none => AVM.StepResult.trap
      | some callee =>
        if (callee.arity == arity && callee.retCount == retCount) = true then
          AVM.StepResult.next
            { pc := callee.entry.toNat
              frame := AVM.initFrame callee.numSlots.toNat
                (AVM.readSlice a.frame argBase.toNat callee.arity.toNat)
              retCount := callee.retCount.toNat, mem := a.mem
              stk := ⟨a.pc + 1, a.frame, a.retCount, retBase⟩ :: a.stk }
        else AVM.StepResult.trap) ≠ AVM.StepResult.trap at hnt
  cases hdec : decodeFnHandle? vptr with
  | none => rw [hdec] at hnt; exact absurd rfl hnt
  | some fnIdx =>
    rw [hdec] at hnt; dsimp only at hnt
    have hfnIdxEq : fnIdx = (vptr >>> 3).toUInt32 := by
      unfold decodeFnHandle? at hdec
      split at hdec
      · exact (Option.some.inj hdec).symm
      · cases hdec
    cases hfnL : P.fns[fnIdx.toNat]? with
    | none => simp [hfnL] at hnt
    | some callee =>
      simp only [hfnL] at hnt
      have hfnLt : fnIdx.toNat < P.fns.size := (Array.getElem?_eq_some_iff.mp hfnL).1
      have hcalleeEq : P.fns[fnIdx.toNat]'hfnLt = callee := (Array.getElem?_eq_some_iff.mp hfnL).2
      by_cases hsig : (callee.arity == arity && callee.retCount == retCount) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hsig
        have hcallee_mem : callee ∈ P.fns.toList :=
          Array.mem_toList_iff.mpr (hcalleeEq ▸ Array.getElem_mem hfnLt)
        have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
        have ⟨_, hclen, _, hcar, _⟩ := prog_wf_fn_props hwf hcallee_mem
        subst hfnIdxEq
        have harg :
            Frame.SliceOk c.hi argBase (P.fns[((vptr >>> 3).toUInt32).toNat]'hfnLt).arity := by
          rw [hcalleeEq, hsig.1]; exact hfr.sliceOk hci_wf.1.2
        have har :
            (P.fns[((vptr >>> 3).toUInt32).toNat]'hfnLt).arity.toNat ≤
              (P.fns[((vptr >>> 3).toUInt32).toNat]'hfnLt).numSlots.toNat := by
          rw [hcalleeEq]; exact hcar
        have hsafe : VM.InstrSafe P c (.callInd ptrSlot argBase retBase arity retCount) := by
          refine ⟨hptrOk, fun hhi' hptr' => ?_⟩
          have hvEq : Frame.get c.hi ptrSlot hptr' hhi' = vptr := rfl
          rw [hvEq]
          refine ⟨hdec, hfnLt, fun hfn' => ?_⟩
          have hcEq : P.fns[((vptr >>> 3).toUInt32).toNat]'hfn' = callee := hcalleeEq
          exact ⟨hcEq ▸ hsig.1, hcEq ▸ hsig.2, harg, har⟩
        let fi := (vptr >>> 3).toUInt32
        let a' : AVM.State :=
          { pc := callee.entry.toNat
            frame := AVM.initFrame callee.numSlots.toNat
              (AVM.readSlice a.frame argBase.toNat callee.arity.toNat)
            retCount := callee.retCount.toNat
            mem := a.mem
            stk := ⟨a.pc + 1, a.frame, a.retCount, retBase⟩ :: a.stk }
        let c' : VM.State :=
          ⟨(P.fns[fi.toNat]'hfnLt).entry.toUSize,
            Frame.copySlice c.hi argBase (Frame.initRegs (P.fns[fi.toNat]'hfnLt).numSlots) 0
              (P.fns[fi.toNat]'hfnLt).arity harg (VM.callee_slice_ok _ har)
              hhi (Frame.initRegs_lt_usize _),
            c.mem, ⟨c.pc + 1, c.hi, retBase, c.retCount⟩ :: c.stk,
            (P.fns[fi.toNat]'hfnLt).retCount⟩
        refine ⟨hsafe, a', c', ?_, ?_, ?_⟩
        · unfold Instr.sem AVM.dstep; dsimp only
          rw [hptrVal]
          have hdec' : decodeFnHandle? (Frame.get c.hi ptrSlot hptrOk hhi) = some fi := hdec
          rw [hdec']; dsimp only; rw [hfnL]; dsimp only
          rw [show (callee.arity == arity && callee.retCount == retCount) = true by
            simp [hsig.1, hsig.2]]
          rfl
        · dsimp only [VM.stepSafeAux]
          rw [VM.execCall_nil_toStepOut]
        · obtain ⟨hclosed, hapc, hmem, href, har_eq, _, hstk⟩ := hrel
          have hpc_lt : c.pc.toNat < P.code.size := by omega
          have hpc1 := pc_add_one_toNat hpc_lt hcsz
          have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget rfl
          have hcopy := Frame.copySlice_rel (srcBase := argBase) (dstBase := 0)
            (count := (P.fns[fi.toNat]'hfnLt).arity)
            hfr (FrameRel.initZero (P.fns[fi.toNat]'hfnLt).numSlots)
            harg (VM.callee_slice_ok _ har) hhi (Frame.initRegs_lt_usize _)
            (by rw [hcalleeEq, hsig.1]; exact hci_wf.1.2)
            (by rw [show (0 : UInt16).toNat = 0 from rfl, Nat.zero_add]; exact har)
          have hzero_nat : (0 : UInt16).toNat = 0 := rfl
          rw [hzero_nat] at hcopy
          have hinit_eq := initFrame_eq_writeSlice_zero (P.fns[fi.toNat]'hfnLt).numSlots.toNat
            (AVM.readSlice a.frame argBase.toNat (P.fns[fi.toNat]'hfnLt).arity.toNat)
            (by rw [readSlice_length]; exact har)
          rw [← hinit_eq] at hcopy
          refine ⟨hclosed, ?_, hmem, href, ?_, ?_, ?_⟩
          · dsimp only [a', c']; rw [← hcalleeEq]; exact (VM.u32_toUSize_toNat _).symm
          · dsimp only [a', c']; rw [← hcalleeEq]
          · refine ⟨P.fns[fi.toNat]'hfnLt, hcalleeEq.symm ▸ hcallee_mem, ?_,
              by dsimp only [a']; rw [hcalleeEq]; omega,
              by dsimp only [a']; rw [hcalleeEq]; omega, by dsimp only [a']; rw [hcalleeEq]⟩
            dsimp only [a', c']
            rw [← hcalleeEq]
            exact hcopy
          · refine ⟨by rw [hpc1, hapc], har_eq.symm, rfl, fn, hfn, hfr,
              Nat.le_trans hle (Nat.le_succ _), hnext, hr, ?_, hstk⟩
            · dsimp only [a']; rw [hsig.2]; exact hci_wf.2
      · simp [hsig] at hnt

private theorem sim_ret {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (_hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (_hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hr : a.retCount = fn.retCount.toNat)
    {resBase : Slot}
    (hret_wf : (Instr.ret resBase).wf P.fns fn = true) :
    ∃ (hres : Frame.SliceOk c.hi resBase c.retCount)
      (hstk : match c.stk with
        | [] => True
        | saved :: _ => saved.hi.size < USize.size ∧
            Frame.SliceOk saved.hi saved.retBase c.retCount),
      match AVM.dstep P (Instr.ret resBase).sem a,
            (VM.execRet c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩ resBase hfr.hi_lt_usize
              (fun _ hx => by cases hx) hres hstk).toStepOut with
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
      rw [VM.execRet_nil_toStepOut]
      unfold Instr.sem AVM.dstep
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
      rw [VM.execRet_nil_toStepOut]
      unfold Instr.sem AVM.dstep
      simp only [ha_stk]
      have hcopy := Frame.copySlice_rel (srcBase := resBase) (dstBase := cs.retBase)
        (count := c.retCount) hfr hfrC hres hs_ok.2 hfr.hi_lt_usize hs_ok.1
        (by rw [← har, hr]; exact hret_wf) (by rw [← har, hsrb]; exact hrb_le)
      have hsrb_nat : cs.retBase.toNat = as.retBase.toNat := congrArg UInt16.toNat hsrb
      rw [← har, hsrb_nat] at hcopy
      refine ⟨hclosed, hspc.symm, hmem, href, hsrc.symm, ?_, ?_⟩
      · exact ⟨fnC, hfnC, hcopy, hleC, hltC, hrC⟩
      · simpa [hrC] using hrest

/-! ## 4. Instruction-Family Dispatch (`stepSafe_eq_dstep` & `stepSafe_sim`) -/

private theorem stepSafe_eq_dstep_alu1 {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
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
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl
  case shlM | lshr | ashr | rotl | rotr =>
    obtain ⟨hd, ha, hb, hstep, hrel'⟩ := sim_bin hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1.1 hins_wf.1.1.2 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha, hb⟩⟩, h_uget, _, _, by rw [h_uget]; exact hstep,
      ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux VM.stepCold; dsimp only; try rfl
  case negM | notM | mov | zext | trunc =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux VM.stepCold; dsimp only; try rfl
  case addI | subI | mulI | andI | orI | xorI =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_binI hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl
  case shlI | lshrI =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl
  case ashrI =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl
  case rotlI | rotrI =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1.1 hins_wf.1.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux VM.stepCold; dsimp only; try rfl
  case movI d imm =>
    obtain ⟨hd, hstep, hrel'⟩ := sim_const hwf hrel hfn hfr hle hlt hr _ _ hget hins_wf
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ hd⟩, h_uget, _, _, by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl
  case cmp =>
    obtain ⟨hd, ha, hb, hstep, hrel'⟩ := sim_bin hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1.1.1 hins_wf.1.1.1.2 hins_wf.1.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha, hb⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [VM.vmEvalCmp_eq]
  case cmpI =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_binI hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1.1 hins_wf.1.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [VM.vmEvalCmp_eq]
  case sext =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl

private theorem set2_congr {s : VM.State} {hhi : s.hi.size < USize.size}
    {d0 d1 : Slot} {hd0 : Frame.SlotOk s.hi d0}
    {v0 v1 w0 w1 : UInt64}
    {hd1' : Frame.SlotOk (Frame.set s.hi d0 v0 hd0 hhi) d1}
    {hhi1 : (Frame.set s.hi d0 v0 hd0 hhi).size < USize.size}
    {hd1'' : Frame.SlotOk (Frame.set s.hi d0 w0 hd0 hhi) d1}
    {hhi1' : (Frame.set s.hi d0 w0 hd0 hhi).size < USize.size}
    (h0 : v0 = w0) (h1 : v1 = w1) :
    VM.StepOut.next
      ⟨s.pc + 1, Frame.set (Frame.set s.hi d0 v0 hd0 hhi) d1 v1 hd1' hhi1,
        s.mem, s.stk, s.retCount⟩ =
    VM.StepOut.next
      ⟨s.pc + 1, Frame.set (Frame.set s.hi d0 w0 hd0 hhi) d1 w1 hd1'' hhi1',
        s.mem, s.stk, s.retCount⟩ := by
  subst h0; subst h1; rfl

private theorem u64_decide_toUInt64 (p : Prop) [Decidable p] :
    (decide p).toUInt64 = if p then 1 else 0 := by
  by_cases hp : p <;> simp [hp] <;> decide

private theorem u64_decide_or (p q : Prop) [Decidable p] [Decidable q] :
    (decide p).toUInt64 ||| (decide q).toUInt64 = if decide p || decide q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> decide

private theorem vm_addc_eq (n : UInt8) (m a b c : UInt64) :
    (let cin : UInt64 := (decide (c != 0)).toUInt64
     let s1 := a + b
     let s2 := s1 + cin
     let r0 := if n == 64 then s2 else s2 &&& m
     let r1 : UInt64 :=
       if n == 64 then
         (decide (s1 < a)).toUInt64 ||| (decide (s2 < s1)).toUInt64
       else
         (decide (m < s2)).toUInt64
     (r0, r1)) = evalAddc n m a b c := by
  unfold evalAddc
  have hcin : (decide (c != 0)).toUInt64 = if (c != 0) = true then 1 else 0 :=
    u64_decide_toUInt64 (c != 0)
  dsimp only
  rw [hcin]
  by_cases h64 : (n == 64) = true
  · simp only [h64, ↓reduceIte, u64_decide_or]
  · simp only [h64, ↓reduceIte, Bool.false_eq_true, u64_decide_toUInt64]

private theorem vm_subb_eq (m a b c : UInt64) :
    (let cin : UInt64 := (decide (c != 0)).toUInt64
     let r0 := (a - b - cin) &&& m
     let r1 : UInt64 :=
       (decide (a < b)).toUInt64 ||| ((decide (a == b)).toUInt64 &&& cin)
     (r0, r1)) = evalSubb m a b c := by
  unfold evalSubb
  have hcin : (decide (c != 0)).toUInt64 = if (c != 0) = true then 1 else 0 :=
    u64_decide_toUInt64 (c != 0)
  dsimp only
  apply Prod.ext
  · rw [hcin]
  · by_cases h1 : a < b <;> by_cases h2 : (a == b) = true <;> by_cases h3 : (c != 0) = true <;>
      simp [h1, h2, h3] <;> decide

private theorem u64_and_neg_shr63 (x y : UInt64) :
    y &&& ((0 : UInt64) - (x >>> 63)) = if x.toInt64 < 0 then y else 0 := by
  have hshr : (x >>> 63).toNat = x.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h63, Nat.shiftRight_eq_div_pow]
  have hlt64 : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hneg : x.toInt64 < 0 ↔ 2 ^ 63 ≤ x.toNat := by
    rw [Int64.lt_iff_toInt_lt]
    change x.toBitVec.toInt < (0 : Int) ↔ 2 ^ 63 ≤ x.toNat
    rw [BitVec.toInt_eq_toNat_cond]
    have hbv : x.toBitVec.toNat = x.toNat := rfl
    rw [hbv]
    split <;> omega
  by_cases hge : 2 ^ 63 ≤ x.toNat
  · have h1 : x >>> 63 = 1 :=
      UInt64.toNat.inj (by rw [hshr]; change x.toNat / 2 ^ 63 = 1; omega)
    simp only [h1, hneg.mpr hge, ↓reduceIte]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_and, show ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt y.toBitVec.isLt
  · have h0 : x >>> 63 = 0 :=
      UInt64.toNat.inj (by rw [hshr]; change x.toNat / 2 ^ 63 = 0; omega)
    have hn : ¬ x.toInt64 < 0 := fun h => hge (hneg.mp h)
    simp only [h0, hn, ↓reduceIte]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_and, show ((0 : UInt64) - 0).toNat = 0 by decide, Nat.and_zero]; rfl

private theorem vm_smulw_eq (n sh : UInt8) (m a b : UInt64) :
    (let sa := (VM.vmSext64 sh a).toUInt64
     let sb := (VM.vmSext64 sh b).toUInt64
     let lo64 := sa * sb
     let uhi64 := VM.vmMulHi64 sa sb
     let shi64 :=
       uhi64 - (sb &&& ((0 : UInt64) - (sa >>> 63))) - (sa &&& ((0 : UInt64) - (sb >>> 63)))
     let r0 := if n == 64 then lo64 else lo64 &&& m
     let r1 :=
       if n == 64 then shi64
       else ((shi64 <<< sh.toUInt64) ||| (lo64 >>> n.toUInt64)) &&& m
     (r0, r1)) = evalSmulw n sh m a b := by
  unfold evalSmulw
  dsimp only
  rw [u64_and_neg_shr63, u64_and_neg_shr63]
  by_cases h64 : (n == 64) = true
  · simp only [h64, ↓reduceIte]; rfl
  · simp only [h64, ↓reduceIte, Bool.false_eq_true]; rfl

private theorem stepSafe_eq_dstep_alu2 {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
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
  have hmem := hrel.mem_sz; have href := hrel.mem_ref; have hhi := hfr.hi_lt_usize
  cases ins <;> (simp only at hcase hins_wf; try exact False.elim hcase)
  all_goals unfold Instr.wf at hins_wf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hins_wf
  case select d sc sa sb =>
    have hdOk := hfr.slotOk hins_wf.1.1.1; have hcOk := hfr.slotOk hins_wf.1.1.2
    have haOk := hfr.slotOk hins_wf.1.2; have hbOk := hfr.slotOk hins_wf.2
    let vv := if Frame.get c.hi sc hcOk hhi != 0 then
      Frame.get c.hi sa haOk hhi else Frame.get c.hi sb hbOk hhi
    let hi' := Frame.set c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, hcOk, haOk, hbOk⟩⟩, h_uget,
      { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d vv },
      ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩, ?_, ?_, ?_⟩
    · rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
      rw [← hfr.get hins_wf.1.1.2 hcOk hhi, ← hfr.get hins_wf.1.2 haOk hhi,
        ← hfr.get hins_wf.2 hbOk hhi]
    · rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only [hi', vv]; try rfl
    · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1.1 vv hdOk hhi
  case addc d0 d1 _ _ _ _ _ =>
    obtain ⟨hd0Ok, hd1Ok, haOk, hbOk, hcOk, hstep, hrel'⟩ :=
      sim_tern2 hwf hrel hfn hfr hle hlt hr hget rfl rfl
        hins_wf.1.1.1.1.1 hins_wf.1.1.1.1.2 hins_wf.1.1.1.2 hins_wf.1.1.2 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd0Ok, hd1Ok, haOk, hbOk, hcOk⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
    exact set2_congr (congrArg Prod.fst (vm_addc_eq ..)) (congrArg Prod.snd (vm_addc_eq ..))
  case subb d0 d1 _ _ _ _ =>
    obtain ⟨hd0Ok, hd1Ok, haOk, hbOk, hcOk, hstep, hrel'⟩ :=
      sim_tern2 hwf hrel hfn hfr hle hlt hr hget rfl rfl
        hins_wf.1.1.1.1 hins_wf.1.1.1.2 hins_wf.1.1.2 hins_wf.1.2 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd0Ok, hd1Ok, haOk, hbOk, hcOk⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
    exact set2_congr (congrArg Prod.fst (vm_subb_eq ..)) (congrArg Prod.snd (vm_subb_eq ..))
  case umulw d0 d1 _ _ n m =>
    obtain ⟨hd0Ok, hd1Ok, haOk, hbOk, hstep, hrel'⟩ :=
      sim_bin2 hwf hrel hfn hfr hle hlt hr hget rfl rfl
        hins_wf.1.1.1.1 hins_wf.1.1.1.2 hins_wf.1.1.2 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd0Ok, hd1Ok, haOk, hbOk⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
    by_cases h64 : (n == 64) = true
    · simp only [h64, ↓reduceIte]
      exact set2_congr (by simp [evalUmulw, h64, umul64]) (by simp [evalUmulw, h64, umul64]; rfl)
    · by_cases h32 : n ≤ 32
      · simp only [h64, h32, ↓reduceIte, Bool.false_eq_true]
        exact set2_congr (by simp [evalUmulw, h64, h32]) (by simp [evalUmulw, h64, h32])
      · simp only [h64, h32, ↓reduceIte, Bool.false_eq_true]
        exact set2_congr (by simp [evalUmulw, h64, h32, umul64])
          (by simp [evalUmulw, h64, h32, umul64]; rfl)
  case smulw d0 d1 _ _ _ _ _ =>
    obtain ⟨hd0Ok, hd1Ok, haOk, hbOk, hstep, hrel'⟩ :=
      sim_bin2 hwf hrel hfn hfr hle hlt hr hget rfl rfl
        hins_wf.1.1.1.1.1 hins_wf.1.1.1.1.2 hins_wf.1.1.1.2 hins_wf.1.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd0Ok, hd1Ok, haOk, hbOk⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, ?_, hrel'⟩
    rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
    exact set2_congr (congrArg Prod.fst (vm_smulw_eq ..)) (congrArg Prod.snd (vm_smulw_eq ..))
  case udiv d sa sb =>
    have hdOk := hfr.slotOk hins_wf.1.1; have haOk := hfr.slotOk hins_wf.1.2
    have hbOk := hfr.slotOk hins_wf.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.2 haOk hhi, ← hfr.get hins_wf.2 hbOk hhi] at hnottrap
    have hnz : ∀ hhi' hb', Frame.get c.hi sb hb' hhi' ≠ 0 := fun _ _ hz => by
      have h0 : Frame.get c.hi sb hbOk hhi = 0 := hz; simp [h0] at hnottrap
    let vv := Frame.get c.hi sa haOk hhi / Frame.get c.hi sb hbOk hhi
    let hi' := Frame.set c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, hbOk, hnz⟩⟩, h_uget,
      { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d vv },
      ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩, ?_, ?_, ?_⟩
    · have hnz0 := hnz hhi hbOk
      rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
      rw [← hfr.get hins_wf.1.2 haOk hhi, ← hfr.get hins_wf.2 hbOk hhi]
      simp [beq_false_of_ne hnz0]; rfl
    · rw [stepSafe_at h_uget]; unfold VM.stepSafeAux VM.stepCold; dsimp only [hi', vv]; try rfl
    · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1 vv hdOk hhi
  case sdiv d sa sb sh m =>
    have hdOk := hfr.slotOk hins_wf.1.1.1; have haOk := hfr.slotOk hins_wf.1.1.2
    have hbOk := hfr.slotOk hins_wf.1.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.1.2 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi] at hnottrap
    have hsome : ∀ hhi' ha' hb',
        (evalSdiv sh m (Frame.get c.hi sa ha' hhi')
          (Frame.get c.hi sb hb' hhi')).isSome := fun _ _ _ => by
      cases hs_eq : evalSdiv sh m (Frame.get c.hi sa haOk hhi)
          (Frame.get c.hi sb hbOk hhi) with
      | none => simp [hs_eq] at hnottrap
      | some _ => exact rfl
    cases hs_eq : evalSdiv sh m (Frame.get c.hi sa haOk hhi)
        (Frame.get c.hi sb hbOk hhi) with
    | none => simp [hs_eq] at hnottrap
    | some v =>
      have hv_eq : v = ((sext64 sh (Frame.get c.hi sa haOk hhi) /
          sext64 sh (Frame.get c.hi sb hbOk hhi)).toUInt64) &&& m := by
        simp only [evalSdiv] at hs_eq; split at hs_eq <;> cases hs_eq; rfl
      let hi' := Frame.set c.hi d v hdOk hhi
      refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, hbOk, hsome⟩⟩, h_uget,
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v },
        ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩, ?_, ?_, ?_⟩
      · rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
        rw [← hfr.get hins_wf.1.1.2 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi, hs_eq]
      · rw [stepSafe_at h_uget]; unfold VM.stepSafeAux VM.stepCold; dsimp only [hi']
        rw [← hv_eq]
      · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1.1 v hdOk hhi
  case urem d sa sb =>
    have hdOk := hfr.slotOk hins_wf.1.1; have haOk := hfr.slotOk hins_wf.1.2
    have hbOk := hfr.slotOk hins_wf.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.2 haOk hhi, ← hfr.get hins_wf.2 hbOk hhi] at hnottrap
    have hnz : ∀ hhi' hb', Frame.get c.hi sb hb' hhi' ≠ 0 := fun _ _ hz => by
      have h0 : Frame.get c.hi sb hbOk hhi = 0 := hz; simp [h0] at hnottrap
    let vv := Frame.get c.hi sa haOk hhi % Frame.get c.hi sb hbOk hhi
    let hi' := Frame.set c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, hbOk, hnz⟩⟩, h_uget,
      { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d vv },
      ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩, ?_, ?_, ?_⟩
    · have hnz0 := hnz hhi hbOk
      rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
      rw [← hfr.get hins_wf.1.2 haOk hhi, ← hfr.get hins_wf.2 hbOk hhi]
      simp [beq_false_of_ne hnz0]; rfl
    · rw [stepSafe_at h_uget]; unfold VM.stepSafeAux VM.stepCold; dsimp only [hi', vv]; try rfl
    · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1 vv hdOk hhi
  case srem d sa sb sh m =>
    have hdOk := hfr.slotOk hins_wf.1.1.1; have haOk := hfr.slotOk hins_wf.1.1.2
    have hbOk := hfr.slotOk hins_wf.1.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.1.2 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi] at hnottrap
    have hsome : ∀ hhi' ha' hb',
        (evalSrem sh m (Frame.get c.hi sa ha' hhi')
          (Frame.get c.hi sb hb' hhi')).isSome := fun _ _ _ => by
      cases hs_eq : evalSrem sh m (Frame.get c.hi sa haOk hhi)
          (Frame.get c.hi sb hbOk hhi) with
      | none => simp [hs_eq] at hnottrap
      | some _ => exact rfl
    cases hs_eq : evalSrem sh m (Frame.get c.hi sa haOk hhi)
        (Frame.get c.hi sb hbOk hhi) with
    | none => simp [hs_eq] at hnottrap
    | some v =>
      have hv_eq : v = ((sext64 sh (Frame.get c.hi sa haOk hhi) %
          sext64 sh (Frame.get c.hi sb hbOk hhi)).toUInt64) &&& m := by
        simp only [evalSrem] at hs_eq; split at hs_eq <;> cases hs_eq; rfl
      let hi' := Frame.set c.hi d v hdOk hhi
      refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, hbOk, hsome⟩⟩, h_uget,
        { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v },
        ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩, ?_, ?_, ?_⟩
      · rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
        rw [← hfr.get hins_wf.1.1.2 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi, hs_eq]
      · rw [stepSafe_at h_uget]; unfold VM.stepSafeAux VM.stepCold; dsimp only [hi']
        rw [← hv_eq]
      · exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1.1 v hdOk hhi
  case udiv0 =>
    obtain ⟨hd, ha, hb, hstep, hrel'⟩ := sim_bin hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1 hins_wf.1.2 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha, hb⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux VM.stepCold; dsimp only; try rfl, hrel'⟩
  case sdiv0 =>
    obtain ⟨hd, ha, hb, hstep, hrel'⟩ := sim_bin hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1.1 hins_wf.1.1.2 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha, hb⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux VM.stepCold; dsimp only; try rfl, hrel'⟩
  case clz | ctz | bswap =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1.1 hins_wf.1.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux VM.stepCold; dsimp only; try rfl, hrel'⟩
  case popcnt =>
    obtain ⟨hd, ha, hstep, hrel'⟩ := sim_un hwf hrel hfn hfr hle hlt hr hget rfl rfl
      hins_wf.1 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hd, ha⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep, by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux VM.stepCold; dsimp only; try rfl, hrel'⟩

private theorem sim_st_finish {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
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
      ⟨c.pc + 1, c.hi, mem', c.stk, c.retCount⟩ := by
  have hmem := hrel.mem_sz; have href := hrel.mem_ref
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
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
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
  have hmem := hrel.mem_sz; have href := hrel.mem_ref; have hhi := hfr.hi_lt_usize
  cases ins <;> (simp only at hcase hins_wf; try exact False.elim hcase)
  all_goals unfold Instr.wf at hins_wf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hins_wf
  case ld1 d sa m =>
    obtain ⟨hdOk, haOk, bs, hbs, hfit, hstep⟩ :=
      sim_ld_k hrel hfr (by decide) rfl hins_wf.1 hins_wf.2 hnottrap
    have hld := ld1_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hfit)
    simp only [u64_ofBitVec_toBitVec] at hld
    let vv := ld1 c.mem (Frame.get c.hi sa haOk hhi).toUSize hfit &&& m
    let hi' := Frame.set c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _,
      ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩, by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      by rw [← hld]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1
           vv hdOk hhi⟩
  case ld2 d sa m =>
    obtain ⟨hdOk, haOk, bs, hbs, hfit, hstep⟩ :=
      sim_ld_k hrel hfr (by decide) rfl hins_wf.1 hins_wf.2 hnottrap
    have hld := ld2_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hfit)
    simp only [u64_ofBitVec_toBitVec] at hld
    let vv := ld2 c.mem (Frame.get c.hi sa haOk hhi).toUSize hfit hmem &&& m
    let hi' := Frame.set c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _,
      ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩, by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      by rw [← hld]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1
           vv hdOk hhi⟩
  case ld4 d sa m =>
    obtain ⟨hdOk, haOk, bs, hbs, hfit, hstep⟩ :=
      sim_ld_k hrel hfr (by decide) rfl hins_wf.1 hins_wf.2 hnottrap
    have hld := ld4_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hfit)
    simp only [u64_ofBitVec_toBitVec] at hld
    let vv := ld4 c.mem (Frame.get c.hi sa haOk hhi).toUSize hfit hmem &&& m
    let hi' := Frame.set c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _,
      ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩, by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      by rw [← hld]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1
           vv hdOk hhi⟩
  case ld8 d sa m =>
    obtain ⟨hdOk, haOk, bs, hbs, hfit, hstep⟩ :=
      sim_ld_k hrel hfr (by decide) rfl hins_wf.1 hins_wf.2 hnottrap
    have hld := ld8_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hfit)
    simp only [u64_ofBitVec_toBitVec] at hld
    let vv := ld8 c.mem (Frame.get c.hi sa haOk hhi).toUSize hfit hmem &&& m
    let hi' := Frame.set c.hi d vv hdOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _,
      ⟨c.pc + 1, hi', c.mem, c.stk, c.retCount⟩, by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      by rw [← hld]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1
           vv hdOk hhi⟩
  case ldBool =>
    obtain ⟨hdOk, haOk, hoff, hle1, hstep, hrel'⟩ :=
      sim_ldBool hwf hrel hfn hfr hle hlt hr hget hins_wf.1 hins_wf.2 hnottrap
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hdOk, haOk, fun _ _ => ⟨hoff, hle1⟩⟩⟩,
      h_uget, _, _, by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl, hrel'⟩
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
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
         simp only [Bool.false_eq_true, ↓reduceDIte],
      sim_st_finish hwf hrel hfn hfr hle hlt hr hget rfl (by decide) hload
        (st2_eq_spec c.mem _ _ hfit hmem)⟩
  case st4 =>
    obtain ⟨hvOk, haOk, oldBs, hload, hfit, hstep⟩ :=
      sim_st_prep hrel hfr (by decide) hins_wf.1 hins_wf.2 hnottrap
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hvOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
         simp only [Bool.false_eq_true, ↓reduceDIte],
      sim_st_finish hwf hrel hfn hfr hle hlt hr hget rfl (by decide) hload
        (st4_eq_spec c.mem _ _ hfit hmem)⟩
  case st8 =>
    obtain ⟨hvOk, haOk, oldBs, hload, hfit, hstep⟩ :=
      sim_st_prep hrel hfr (by decide) hins_wf.1 hins_wf.2 hnottrap
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hvOk, haOk, fun _ _ => hfit⟩⟩, h_uget, _, _,
      by rw [h_uget]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
         simp only [Bool.false_eq_true, ↓reduceDIte],
      sim_st_finish hwf hrel hfn hfr hle hlt hr hget rfl (by decide) hload
        (st8_eq_spec c.mem _ _ hfit hmem)⟩

private theorem stackRel_map_pc {P : Prog} :
    ∀ {rCnt : Nat} {astk : List AVM.SavedFrame} {cstk : List VM.SavedFrame},
      StackRel P rCnt astk cstk → cstk.map (·.pc.toNat) = astk.map (·.pc)
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, h => by
    simp only [List.map_cons, h.1, stackRel_map_pc h.2.2.2.choose_spec.2.2.2.2.2.2]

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
    obtain ⟨hd, hrel'⟩ := sim_jmp hrel hfn hfr hr tgt
      (by dsimp only [Instr.wf] at hins_wf; simpa using hins_wf)
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ trivial⟩, ?_⟩
    have hstep : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ trivial⟩ =
        .next ⟨tgt.toUSize, c.hi, c.mem, c.stk, c.retCount⟩ := by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl
    rw [hstep, h_uget, hd]; exact hrel'
  case jnz slotC tgt =>
    unfold Instr.wf at hins_wf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hins_wf
    obtain ⟨hcOk, hd, hrel'⟩ := sim_jnz hwf hrel hfn hfr hle hlt hr hget hins_wf.1 hins_wf.2
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ hcOk⟩, ?_⟩
    have hstep : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ hcOk⟩ =
        .next ⟨if Frame.get c.hi slotC hcOk hhi != 0 then tgt.toUSize else c.pc + 1,
          c.hi, c.mem, c.stk, c.retCount⟩ := by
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
  case callTable tblIdx idxSlot argBase retBase arity retCount =>
    obtain ⟨hsafe, a', c', hd, hexec, hrel'⟩ :=
      sim_callTable hwf hrel hfn hfr hle hlt hr hget hins_wf hnottrap'
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ hsafe⟩, ?_⟩
    have hstep : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ hsafe⟩ = .next c' := by
      rw [stepSafe_at h_uget]; exact hexec
    rw [hstep, h_uget, hd]; exact hrel'
  case callInd ptrSlot argBase retBase arity retCount =>
    obtain ⟨hsafe, a', c', hd, hexec, hrel'⟩ :=
      sim_callInd hwf hrel hfn hfr hle hlt hr hget hins_wf hnottrap'
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ hsafe⟩, ?_⟩
    have hstep : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ hsafe⟩ = .next c' := by
      rw [stepSafe_at h_uget]; exact hexec
    rw [hstep, h_uget, hd]; exact hrel'
  case ret resBase =>
    obtain ⟨hres, hstk, hmatch⟩ := sim_ret hwf hrel hfn hfr hr hins_wf
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hres, hstk⟩⟩, ?_⟩
    have hstep : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ ⟨hres, hstk⟩⟩ =
        (VM.execRet c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩ resBase hhi
          (fun _ hx => by cases hx) hres hstk).toStepOut := by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl
    rw [hstep, h_uget]; exact hmatch
  case trap =>
    exact absurd rfl hnottrap'
  case stackAddr d off =>
    have hd : d.toNat < fn.numSlots.toNat := by simpa [Instr.wf] using hins_wf
    have hslot := hfr.slotOk hd
    have hstkMap : c.stk.map (·.pc.toNat) = a.stk.map (·.pc) := stackRel_map_pc hrel.2.2.2.2.2.2
    let v := P.evalSp a.pc (a.stk.map (·.pc)) + off.toUInt64
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ hslot⟩, ?_⟩
    have hstep : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ hslot⟩ =
        .next ⟨c.pc + 1, Frame.set c.hi d v hslot hhi, c.mem, c.stk, c.retCount⟩ := by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
      simp only [← hapc, hstkMap]; rfl
    rw [hstep, h_uget]
    dsimp only [Instr.sem, AVM.dstep]
    exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd v hslot hhi
  case roAddr d off =>
    have hd : d.toNat < fn.numSlots.toNat := by simpa [Instr.wf] using hins_wf
    have hslot := hfr.slotOk hd
    let v := P.roBase + off.toUInt64
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ hslot⟩, ?_⟩
    have hstep : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ hslot⟩ =
        .next ⟨c.pc + 1, Frame.set c.hi d v hslot hhi, c.mem, c.stk, c.retCount⟩ := by
      rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
    rw [hstep, h_uget]
    dsimp only [Instr.sem, AVM.dstep]
    exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd v hslot hhi
  case ld1 | ld2 | ld4 | ld8 | ldBool | st1 | st2 | st4 | st8 =>
    obtain ⟨hs, h_ug, a', c', hd, hstep, hrel'⟩ :=
      stepSafe_eq_dstep_mem hwf hrel hfn hfr hle hlt hr _ hget hins_wf hnottrap' trivial
    refine ⟨hs, ?_⟩; rw [hd, hstep]; exact hrel'
  case select | addc | subb | umulw | smulw | udiv | sdiv | urem | srem
     | udiv0 | sdiv0 | clz | ctz | popcnt | bswap =>
    obtain ⟨hs, h_ug, a', c', hd, hstep, hrel'⟩ :=
      stepSafe_eq_dstep_alu2 hwf hrel hfn hfr hle hlt hr _ hget hins_wf hnottrap' trivial
    refine ⟨hs, by rw [hd, hstep]; exact hrel'⟩
  case ld4x | st4x | ld1x | st1x | ld8d | st8d | ld8x | st8x | ld4d | st4d | ld1d | st1d
     | jeq | jne | jult | juge | jeqI | jneI | jtst | jntst
     | jvgt | jvge | jsgt8 | jslt8 | incjlt =>
    obtain ⟨hs, h_ug, a', c', hd, hstep, hrel'⟩ :=
      stepSafe_eq_dstep_super hwf hrel hfn hfr hle hlt hr _ hget hins_wf hnottrap' trivial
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

/-! ## 5. Main Refinement Theorem (`vm_refines`) & Entry Init Helper -/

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
        have hres : VM.stepSafe P ⟨c.pc, c.hi, c.mem, c.stk, c.retCount⟩ hhalts.safeStep =
            .done rs' mem' := hvm
        rw [VM.runSafe_eq_slow, VM.runSafeSlow]; split
        · next rs1 mem1 heq => cases heq.symm.trans hres; exact hmatch
        · next pc1 hi1 mem1 stk1 rc1 heq => cases heq.symm.trans hres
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
        have hres : VM.stepSafe P ⟨c.pc, c.hi, c.mem, c.stk, c.retCount⟩ hhalts.safeStep =
            .next c' := hvm
        rw [VM.runSafe_eq_slow, VM.runSafeSlow]; split
        · next rs1 mem1 heq =>
          have : VM.StepOut.done rs1 mem1 = .next c' := heq.symm.trans hres
          cases this
        · next pc1 hi1 mem1 stk1 rc1 heq =>
          have heq' : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .next c' :=
            heq.symm.trans hres
          cases heq'; rw [← VM.runSafe_eq_slow (lo := ())]; exact hres'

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

/-! ## 6. Concrete Entry Initialization Helper (for Tests & Entry Bridge) -/

@[expose] public def writeArgListAux (hi : ByteArray) (numSlots i : UInt16)
    (hhi : numSlots.toNat * 8 ≤ hi.size) (hsz : hi.size < USize.size) :
    List UInt64 → ByteArray
  | [] => hi
  | v :: vs =>
    if hlt : i.toNat < numSlots.toNat then
      have hslot : Frame.SlotOk hi i := by unfold Frame.SlotOk; omega
      let hi' := Frame.set hi i v hslot hsz
      have hhi' : numSlots.toNat * 8 ≤ hi'.size := by rw [Frame.set_size]; exact hhi
      have hsz' : hi'.size < USize.size := by rw [Frame.set_size]; exact hsz
      writeArgListAux hi' numSlots (i + 1) hhi' hsz' vs
    else
      hi

/-- Initialize a concrete `VM.State` for function `fn` with encoded `args` and `mem`. -/
@[expose] public def initVMState (fn : FnInfo) (args : List UInt64) (mem : ByteArray) : VM.State :=
  let hi0 := Frame.initRegs fn.numSlots
  let hi' := writeArgListAux hi0 fn.numSlots 0
    (Nat.le_of_eq (Frame.initRegs_size fn.numSlots).symm) (Frame.initRegs_lt_usize fn.numSlots) args
  ⟨fn.entry.toUSize, hi', mem, [], fn.retCount⟩

private theorem writeArgListAux_rel (hi : ByteArray) (af : List UInt64)
    (numSlots i : UInt16) (args : List UInt64)
    (hfr : FrameRel numSlots af hi)
    (hle : i.toNat + args.length ≤ numSlots.toNat) :
    FrameRel numSlots (AVM.writeSlice af i.toNat args)
      (writeArgListAux hi numSlots i hfr.2.1 hfr.hi_lt_usize args) := by
  induction args generalizing hi af i with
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
    have hih := ih _ (AVM.frameSet af i v) (i + 1) hfr'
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
  have hfr := writeArgListAux_rel (Frame.initRegs fn.numSlots)
    (AVM.initFrame fn.numSlots.toNat []) fn.numSlots 0 args hfr0
    (by rw [h0, Nat.zero_add]; exact hle)
  rw [h0, ← initFrame_eq_writeSlice_zero fn.numSlots.toNat args hle] at hfr
  unfold AVM.init initVMState
  simp only [hfind, hfn]
  refine ⟨hclosed, ?_, hmem, href, rfl, ?_, by simp [StackRel]⟩
  · exact (VM.u32_toUSize_toNat fn.entry).symm
  · exact ⟨fn, hfn_mem, hfr, le_refl _, Nat.lt_add_of_pos_right hlen, rfl⟩

end LeanQbe.T.FastInterp
