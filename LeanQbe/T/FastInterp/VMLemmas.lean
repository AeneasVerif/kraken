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
- `stepSafe_eq_dstep` and `stepSafe_sim` (single-pass dispatch + `stepSafe_eq_dstep_super`).
- `vm_refines`: total-correctness refinement from `AVM.run P n a = .done rs m'` to
  `∃ (hs : VM.SafeHalts P c), VM.runSafe ... hs = (rs', mem')` with `rs' = rs ∧ MemRefines mem' m'`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. Shared Step-Goal & Single-Step Simulation Closers -/

private abbrev StepGoal (P : Prog) (a : AVM.State) (c : VM.State) : Prop :=
  ∃ (hs : VM.SafeStep P c),
    match AVM.dstep P (P.code.uget c.pc hs.hpc).sem a, VM.stepSafe P c hs with
    | .done rs m', .done rs' mem' => rs' = rs ∧ MemRefines mem' m'
    | .next a', .next c' => StateRel P a' c'
    | _, _ => False

private theorem close_next {P : Prog} {a a' : AVM.State} {c c' : VM.State} {ins : Instr}
    {hpc : c.pc.toNat < P.code.size} {hmem : c.mem.size < USize.size}
    {hhi : c.hi.size < USize.size} (h_uget : P.code.uget c.pc hpc = ins)
    (hins : VM.InstrSafe P c ins)
    (hd : AVM.dstep P ins.sem a = .next a')
    (hstep : (VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩
      hmem hhi (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins).toStepOut =
      .next c')
    (hrel' : StateRel P a' c') : StepGoal P a c := by
  refine ⟨⟨hpc, hmem, hhi, h_uget ▸ hins⟩, ?_⟩
  have hvm : VM.stepSafe P c ⟨hpc, hmem, hhi, h_uget ▸ hins⟩ = .next c' := by
    rw [stepSafe_at h_uget]; exact hstep
  rw [hvm, h_uget, hd]; exact hrel'

private theorem frameSet_lt_usize {hi : ByteArray} {d : Slot} {v : UInt64}
    {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size} :
    (Frame.set hi d v hd hhi).size < USize.size := by rw [Frame.set_size]; exact hhi

private theorem stateRel_next_frame2 {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {d0 d1 : Slot} (hd0 : d0.toNat < fn.numSlots.toNat) (hd1 : d1.toNat < fn.numSlots.toNat)
    (v0 v1 : UInt64) (hd0Ok : Frame.SlotOk c.hi d0) (hd1Ok : Frame.SlotOk c.hi d1) :
    let hi1 := Frame.set c.hi d0 v0 hd0Ok hfr.hi_lt_usize
    let hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [Frame.set_size]; exact hd1Ok
    let hhi1 : hi1.size < USize.size := frameSet_lt_usize
    StateRel P
      { a with pc := a.pc + 1, frame := AVM.frameSet (AVM.frameSet a.frame d0 v0) d1 v1 }
      ⟨c.pc + 1, Frame.set hi1 d1 v1 hd1' hhi1, c.mem, c.stk, c.retCount⟩ := by
  obtain ⟨hclosed, hapc, hmem, href, har, _, hstk⟩ := hrel
  have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
  have hpc_lt : c.pc.toNat < P.code.size := by omega
  have hpc1 := pc_add_one_toNat hpc_lt hcsz
  have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget hnot
  have hfr1 := hfr.set hd0 v0 hd0Ok hfr.hi_lt_usize
  have hfr2 := hfr1.set hd1 v1 (by unfold Frame.SlotOk; rw [Frame.set_size]; exact hd1Ok)
    frameSet_lt_usize
  refine ⟨hclosed, ?_, hmem, href, har, ?_, hstk⟩
  · dsimp only; rw [hpc1, hapc]
  · exact ⟨fn, hfn, hfr2, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩

private theorem close_un {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo} {ins : Instr}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    (hget : P.code[a.pc]? = some ins) (h_uget : P.code.uget c.pc hpc = ins)
    (hnot : ins.isTerminator = false) {d sa : Slot} {f : UInt64 → UInt64}
    (hsem : ins.sem = .un f d sa)
    (hd : d.toNat < fn.numSlots.toNat) (ha : sa.toNat < fn.numSlots.toNat)
    (hins : VM.InstrSafe P c ins)
    (hstep : (VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩
      hrel.mem_sz hfr.hi_lt_usize (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
      ins hins).toStepOut =
      .next ⟨c.pc + 1,
        Frame.set c.hi d (f (Frame.get c.hi sa (hfr.slotOk ha) hfr.hi_lt_usize))
          (hfr.slotOk hd) hfr.hi_lt_usize, c.mem, c.stk, c.retCount⟩) :
    StepGoal P a c :=
  close_next h_uget hins
    (by rw [hsem]; dsimp only [AVM.dstep]; rw [hfr.get ha (hfr.slotOk ha) hfr.hi_lt_usize])
    hstep (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget hnot hd _ (hfr.slotOk hd) _)

private theorem close_bin {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo} {ins : Instr}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    (hget : P.code[a.pc]? = some ins) (h_uget : P.code.uget c.pc hpc = ins)
    (hnot : ins.isTerminator = false) {d sa sb : Slot} {f : UInt64 → UInt64 → UInt64}
    (hsem : ins.sem = .bin f d sa sb)
    (hd : d.toNat < fn.numSlots.toNat) (ha : sa.toNat < fn.numSlots.toNat)
    (hb : sb.toNat < fn.numSlots.toNat) (hins : VM.InstrSafe P c ins)
    (hstep : (VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩
      hrel.mem_sz hfr.hi_lt_usize (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
      ins hins).toStepOut =
      .next ⟨c.pc + 1,
        Frame.set c.hi d
          (f (Frame.get c.hi sa (hfr.slotOk ha) hfr.hi_lt_usize)
             (Frame.get c.hi sb (hfr.slotOk hb) hfr.hi_lt_usize))
          (hfr.slotOk hd) hfr.hi_lt_usize, c.mem, c.stk, c.retCount⟩) :
    StepGoal P a c :=
  close_next h_uget hins
    (by rw [hsem]; dsimp only [AVM.dstep]
        rw [hfr.get ha (hfr.slotOk ha) hfr.hi_lt_usize,
            hfr.get hb (hfr.slotOk hb) hfr.hi_lt_usize])
    hstep (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget hnot hd _ (hfr.slotOk hd) _)

private theorem close_binI {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo} {ins : Instr}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    (hget : P.code[a.pc]? = some ins) (h_uget : P.code.uget c.pc hpc = ins)
    (hnot : ins.isTerminator = false) {d sa : Slot} {imm : UInt64}
    {f : UInt64 → UInt64 → UInt64} (hsem : ins.sem = .binI f d sa imm)
    (hd : d.toNat < fn.numSlots.toNat) (ha : sa.toNat < fn.numSlots.toNat)
    (hins : VM.InstrSafe P c ins)
    (hstep : (VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩
      hrel.mem_sz hfr.hi_lt_usize (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
      ins hins).toStepOut =
      .next ⟨c.pc + 1,
        Frame.set c.hi d (f (Frame.get c.hi sa (hfr.slotOk ha) hfr.hi_lt_usize) imm)
          (hfr.slotOk hd) hfr.hi_lt_usize, c.mem, c.stk, c.retCount⟩) :
    StepGoal P a c :=
  close_next h_uget hins
    (by rw [hsem]; dsimp only [AVM.dstep]; rw [hfr.get ha (hfr.slotOk ha) hfr.hi_lt_usize])
    hstep (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget hnot hd _ (hfr.slotOk hd) _)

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

private theorem close_bin2 {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo} {ins : Instr}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    (hget : P.code[a.pc]? = some ins) (h_uget : P.code.uget c.pc hpc = ins)
    (hnot : ins.isTerminator = false) {d0 d1 sa sb : Slot}
    {f : UInt64 → UInt64 → UInt64 × UInt64} (hsem : ins.sem = .bin2 f d0 d1 sa sb)
    (hd0 : d0.toNat < fn.numSlots.toNat) (hd1 : d1.toNat < fn.numSlots.toNat)
    (ha : sa.toNat < fn.numSlots.toNat) (hb : sb.toNat < fn.numSlots.toNat)
    (hins : VM.InstrSafe P c ins)
    (hstep :
      let r := f (Frame.get c.hi sa (hfr.slotOk ha) hfr.hi_lt_usize)
                 (Frame.get c.hi sb (hfr.slotOk hb) hfr.hi_lt_usize)
      let hi1 := Frame.set c.hi d0 r.1 (hfr.slotOk hd0) hfr.hi_lt_usize
      let hd1' : Frame.SlotOk hi1 d1 := by
        unfold Frame.SlotOk; rw [Frame.set_size]; exact hfr.slotOk hd1
      let hhi1 : hi1.size < USize.size := frameSet_lt_usize
      (VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩
        hrel.mem_sz hfr.hi_lt_usize (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
        ins hins).toStepOut =
        .next ⟨c.pc + 1, Frame.set hi1 d1 r.2 hd1' hhi1, c.mem, c.stk, c.retCount⟩) :
    StepGoal P a c :=
  close_next h_uget hins
    (by rw [hsem]; unfold AVM.dstep
        rw [hfr.get ha (hfr.slotOk ha) hfr.hi_lt_usize,
            hfr.get hb (hfr.slotOk hb) hfr.hi_lt_usize])
    hstep (stateRel_next_frame2 hwf hrel hfn hfr hle hlt hr hget hnot hd0 hd1 _ _
      (hfr.slotOk hd0) (hfr.slotOk hd1))

private theorem close_tern2 {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo} {ins : Instr}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    (hget : P.code[a.pc]? = some ins) (h_uget : P.code.uget c.pc hpc = ins)
    (hnot : ins.isTerminator = false) {d0 d1 sa sb sc : Slot}
    {f : UInt64 → UInt64 → UInt64 → UInt64 × UInt64}
    (hsem : ins.sem = .tern2 f d0 d1 sa sb sc)
    (hd0 : d0.toNat < fn.numSlots.toNat) (hd1 : d1.toNat < fn.numSlots.toNat)
    (ha : sa.toNat < fn.numSlots.toNat) (hb : sb.toNat < fn.numSlots.toNat)
    (hc : sc.toNat < fn.numSlots.toNat) (hins : VM.InstrSafe P c ins)
    (hstep :
      let r := f (Frame.get c.hi sa (hfr.slotOk ha) hfr.hi_lt_usize)
                 (Frame.get c.hi sb (hfr.slotOk hb) hfr.hi_lt_usize)
                 (Frame.get c.hi sc (hfr.slotOk hc) hfr.hi_lt_usize)
      let hi1 := Frame.set c.hi d0 r.1 (hfr.slotOk hd0) hfr.hi_lt_usize
      let hd1' : Frame.SlotOk hi1 d1 := by
        unfold Frame.SlotOk; rw [Frame.set_size]; exact hfr.slotOk hd1
      let hhi1 : hi1.size < USize.size := frameSet_lt_usize
      (VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩
        hrel.mem_sz hfr.hi_lt_usize (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
        ins hins).toStepOut =
        .next ⟨c.pc + 1, Frame.set hi1 d1 r.2 hd1' hhi1, c.mem, c.stk, c.retCount⟩) :
    StepGoal P a c :=
  close_next h_uget hins
    (by rw [hsem]; dsimp only [AVM.dstep]
        rw [hfr.get ha (hfr.slotOk ha) hfr.hi_lt_usize,
            hfr.get hb (hfr.slotOk hb) hfr.hi_lt_usize,
            hfr.get hc (hfr.slotOk hc) hfr.hi_lt_usize])
    hstep (stateRel_next_frame2 hwf hrel hfn hfr hle hlt hr hget hnot hd0 hd1 _ _
      (hfr.slotOk hd0) (hfr.slotOk hd1))

/-! ## 2. Arithmetic Equivalence Helpers (`addc`, `subb`, `umulw`, `smulw`, `div`/`rem`) -/

private theorem u64_decide_toUInt64 (p : Prop) [Decidable p] :
    (decide p).toUInt64 = if p then 1 else 0 := by
  by_cases hp : p <;> simp [hp] <;> decide

private theorem u64_decide_or (p q : Prop) [Decidable p] [Decidable q] :
    (decide p).toUInt64 ||| (decide q).toUInt64 = if decide p || decide q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> decide

private theorem vm_addc_eq (n : UInt8) (m a b c : UInt64) :
    (let cin : UInt64 := (decide (c != 0)).toUInt64
     let s1 := a + b; let s2 := s1 + cin
     let r0 := if n == 64 then s2 else s2 &&& m
     let r1 : UInt64 := if n == 64 then (decide (s1 < a)).toUInt64 ||| (decide (s2 < s1)).toUInt64
       else (decide (m < s2)).toUInt64
     (r0, r1)) = evalAddc n m a b c := by
  unfold evalAddc; dsimp only; rw [u64_decide_toUInt64 (c != 0)]
  by_cases h64 : (n == 64) = true
  · simp only [h64, ↓reduceIte, u64_decide_or]
  · simp only [h64, ↓reduceIte, Bool.false_eq_true, u64_decide_toUInt64]

private theorem vm_subb_eq (m a b c : UInt64) :
    (let cin : UInt64 := (decide (c != 0)).toUInt64
     let r0 := (a - b - cin) &&& m
     let r1 : UInt64 := (decide (a < b)).toUInt64 ||| ((decide (a == b)).toUInt64 &&& cin)
     (r0, r1)) = evalSubb m a b c := by
  unfold evalSubb; dsimp only; apply Prod.ext
  · rw [u64_decide_toUInt64 (c != 0)]
  · by_cases h1 : a < b <;> by_cases h2 : (a == b) = true <;> by_cases h3 : (c != 0) = true <;>
      simp [h1, h2, h3] <;> decide

private theorem vm_umulw_eq (n : UInt8) (m a b : UInt64) :
    (if n == 64 then (a * b, VM.vmMulHi64 a b)
     else if n ≤ 32 then let p := a * b; (p &&& m, p >>> n.toUInt64)
     else
       let p := a * b; let hi := VM.vmMulHi64 a b; let nw := n.toUInt64
       (p &&& m, ((hi <<< (64 - nw)) ||| (p >>> nw)) &&& m)) =
      evalUmulw n m a b := by
  unfold evalUmulw umul64
  by_cases h64 : (n == 64) = true
  · simp only [h64, ↓reduceIte]; rfl
  · simp only [h64, ↓reduceIte, Bool.false_eq_true]
    by_cases h32 : n ≤ 32
    · simp only [h32, ↓reduceIte]
    · simp only [h32, ↓reduceIte]; rfl

private theorem u64_and_neg_shr63 (x y : UInt64) :
    y &&& ((0 : UInt64) - (x >>> 63)) = if x.toInt64 < 0 then y else 0 := by
  have hshr : (x >>> 63).toNat = x.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 from rfl,
      Nat.shiftRight_eq_div_pow]
  have hlt64 : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hneg : x.toInt64 < 0 ↔ 2 ^ 63 ≤ x.toNat := by
    rw [Int64.lt_iff_toInt_lt]
    change x.toBitVec.toInt < (0 : Int) ↔ 2 ^ 63 ≤ x.toNat
    rw [BitVec.toInt_eq_toNat_cond]; change (if 2 * x.toNat < 2 ^ 64 then _ else _) < 0 ↔ _
    split <;> omega
  by_cases hge : 2 ^ 63 ≤ x.toNat
  · have h1 : x >>> 63 = 1 :=
      UInt64.toNat.inj (by rw [hshr]; change x.toNat / 2 ^ 63 = 1; omega)
    rw [h1, ite_eq_left (hneg.mpr hge)]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_and, show ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt y.toBitVec.isLt
  · have h0 : x >>> 63 = 0 :=
      UInt64.toNat.inj (by rw [hshr]; change x.toNat / 2 ^ 63 = 0; omega)
    rw [h0, ite_eq_right (fun h => hge (hneg.mp h))]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_and, show ((0 : UInt64) - 0).toNat = 0 by decide, Nat.and_zero]; rfl

private theorem vm_smulw_eq (n sh : UInt8) (m a b : UInt64) :
    (let sa := (VM.vmSext64 sh a).toUInt64; let sb := (VM.vmSext64 sh b).toUInt64
     let lo64 := sa * sb; let uhi64 := VM.vmMulHi64 sa sb
     let shi64 :=
       uhi64 - (sb &&& ((0 : UInt64) - (sa >>> 63))) - (sa &&& ((0 : UInt64) - (sb >>> 63)))
     let r0 := if n == 64 then lo64 else lo64 &&& m
     let r1 := if n == 64 then shi64 else ((shi64 <<< sh.toUInt64) ||| (lo64 >>> n.toUInt64)) &&& m
     (r0, r1)) = evalSmulw n sh m a b := by
  unfold evalSmulw; dsimp only; rw [u64_and_neg_shr63, u64_and_neg_shr63]
  by_cases h64 : (n == 64) = true
  · simp only [h64, ↓reduceIte]; rfl
  · simp only [h64, ↓reduceIte, Bool.false_eq_true]; rfl

private theorem close_udiv_rem {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat) {d sa sb : Slot} (isRem : Bool)
    (hget : P.code[a.pc]? = some (if isRem then Instr.urem d sa sb else Instr.udiv d sa sb))
    (h_uget : P.code.uget c.pc hpc = if isRem then Instr.urem d sa sb else Instr.udiv d sa sb)
    (hd : d.toNat < fn.numSlots.toNat) (ha : sa.toNat < fn.numSlots.toNat)
    (hb : sb.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P (if isRem then Instr.urem d sa sb else Instr.udiv d sa sb).sem a ≠
      .trap) : StepGoal P a c := by
  have hdOk := hfr.slotOk hd; have haOk := hfr.slotOk ha; have hbOk := hfr.slotOk hb
  have hhi := hfr.hi_lt_usize
  have hga := hfr.get ha haOk hhi; have hgb := hfr.get hb hbOk hhi
  cases isRem <;> simp only [Bool.false_eq_true, ↓reduceIte] at hget h_uget hnottrap
  · dsimp only [Instr.sem, AVM.dstep] at hnottrap; rw [← hga, ← hgb] at hnottrap
    have hnz : ∀ hhi' hb', Frame.get c.hi sb hb' hhi' ≠ 0 := fun _ _ hz => by
      have h0 : Frame.get c.hi sb hbOk hhi = 0 := hz; simp [h0] at hnottrap
    have hnz0 := hnz hhi hbOk
    exact close_next (hmem := hrel.mem_sz) (hhi := hhi) h_uget ⟨hdOk, haOk, hbOk, hnz⟩
      (by dsimp only [Instr.sem, AVM.dstep]; rw [← hga, ← hgb, beq_false_of_ne hnz0]; rfl)
      rfl (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd _ hdOk hhi)
  · dsimp only [Instr.sem, AVM.dstep] at hnottrap; rw [← hga, ← hgb] at hnottrap
    have hnz : ∀ hhi' hb', Frame.get c.hi sb hb' hhi' ≠ 0 := fun _ _ hz => by
      have h0 : Frame.get c.hi sb hbOk hhi = 0 := hz; simp [h0] at hnottrap
    have hnz0 := hnz hhi hbOk
    exact close_next (hmem := hrel.mem_sz) (hhi := hhi) h_uget ⟨hdOk, haOk, hbOk, hnz⟩
      (by dsimp only [Instr.sem, AVM.dstep]; rw [← hga, ← hgb, beq_false_of_ne hnz0]; rfl)
      rfl (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd _ hdOk hhi)

private theorem close_sdiv_rem {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat) {d sa sb : Slot} {sh : UInt8} {m : UInt64} (isRem : Bool)
    (hget : P.code[a.pc]? =
      some (if isRem then Instr.srem d sa sb sh m else Instr.sdiv d sa sb sh m))
    (h_uget : P.code.uget c.pc hpc =
      if isRem then Instr.srem d sa sb sh m else Instr.sdiv d sa sb sh m)
    (hd : d.toNat < fn.numSlots.toNat) (ha : sa.toNat < fn.numSlots.toNat)
    (hb : sb.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P
      (if isRem then Instr.srem d sa sb sh m else Instr.sdiv d sa sb sh m).sem a ≠ .trap) :
    StepGoal P a c := by
  have hdOk := hfr.slotOk hd; have haOk := hfr.slotOk ha; have hbOk := hfr.slotOk hb
  have hhi := hfr.hi_lt_usize
  have hga := hfr.get ha haOk hhi; have hgb := hfr.get hb hbOk hhi
  cases isRem <;> simp only [Bool.false_eq_true, ↓reduceIte] at hget h_uget hnottrap
  · dsimp only [Instr.sem, AVM.dstep] at hnottrap; rw [← hga, ← hgb] at hnottrap
    cases hs_eq : evalSdiv sh m (Frame.get c.hi sa haOk hhi) (Frame.get c.hi sb hbOk hhi) with
    | none => simp [hs_eq] at hnottrap
    | some v =>
      have hv_eq : v = ((sext64 sh (Frame.get c.hi sa haOk hhi) /
          sext64 sh (Frame.get c.hi sb hbOk hhi)).toUInt64) &&& m := by
        simp only [evalSdiv] at hs_eq; split at hs_eq <;> cases hs_eq; rfl
      exact close_next (hmem := hrel.mem_sz) (hhi := hhi) h_uget
        ⟨hdOk, haOk, hbOk, fun _ _ _ => by rw [hs_eq]; rfl⟩
        (by dsimp only [Instr.sem, AVM.dstep]; rw [← hga, ← hgb, hs_eq])
        (by dsimp only [VM.stepSafeAux, VM.stepCold]; rw [← hv_eq])
        (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd v hdOk hhi)
  · dsimp only [Instr.sem, AVM.dstep] at hnottrap; rw [← hga, ← hgb] at hnottrap
    cases hs_eq : evalSrem sh m (Frame.get c.hi sa haOk hhi) (Frame.get c.hi sb hbOk hhi) with
    | none => simp [hs_eq] at hnottrap
    | some v =>
      have hv_eq : v = ((sext64 sh (Frame.get c.hi sa haOk hhi) %
          sext64 sh (Frame.get c.hi sb hbOk hhi)).toUInt64) &&& m := by
        simp only [evalSrem] at hs_eq; split at hs_eq <;> cases hs_eq; rfl
      exact close_next (hmem := hrel.mem_sz) (hhi := hhi) h_uget
        ⟨hdOk, haOk, hbOk, fun _ _ _ => by rw [hs_eq]; rfl⟩
        (by dsimp only [Instr.sem, AVM.dstep]; rw [← hga, ← hgb, hs_eq])
        (by dsimp only [VM.stepSafeAux, VM.stepCold]; rw [← hv_eq])
        (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd v hdOk hhi)

/-! ## 3. Memory Load / Store Simulation Closers -/

private theorem sim_ld_k {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hrel : StateRel P a c) (hfr : FrameRel fn.numSlots a.frame c.hi)
    {k : Nat} (hk : 1 ≤ k) {d slotA : Slot} {mask : UInt64} {ins : Instr}
    (hsem : ins.sem = .ld k false d slotA mask)
    (hd : d.toNat < fn.numSlots.toNat) (ha : slotA.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P ins.sem a ≠ .trap) :
    ∃ (_hdOk : Frame.SlotOk c.hi d) (haOk : Frame.SlotOk c.hi slotA) (bs : List UInt8),
      let addr := Frame.get c.hi slotA haOk hfr.hi_lt_usize
      a.mem.loadBytes addr.toBitVec k = some bs ∧
      addr.toUSize.toNat + (k - 1) < c.mem.size ∧
      AVM.dstep P ins.sem a =
        .next { a with
          pc := a.pc + 1
          frame := AVM.frameSet a.frame d (UInt64.ofNat (Nat.ofBytes bs) &&& mask) } := by
  have hdOk := hfr.slotOk hd; have haOk := hfr.slotOk ha
  rw [hsem] at hnottrap ⊢; dsimp only [AVM.dstep] at hnottrap ⊢
  rw [← hfr.get ha haOk hfr.hi_lt_usize] at hnottrap ⊢
  cases hm : AVM.memLoad a.mem k false (Frame.get c.hi slotA haOk hfr.hi_lt_usize) mask with
  | none => simp [hm] at hnottrap
  | some v =>
    obtain ⟨bs, hbs, hfit, hv⟩ := memLoad_bytes_spec hk hrel.mem_sz hrel.mem_ref hm
    exact ⟨hdOk, haOk, bs, hbs, (addr_toUSize_toNat hk hfit hrel.mem_sz).2, by simp [hv]⟩

private theorem close_ld_k {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo} {ins : Instr}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    (hget : P.code[a.pc]? = some ins) (h_uget : P.code.uget c.pc hpc = ins)
    (hnot : ins.isTerminator = false) {k : Nat} (hk : 1 ≤ k) {d sa : Slot} {m : UInt64}
    (hsem : ins.sem = .ld k false d sa m)
    (hd : d.toNat < fn.numSlots.toNat) (ha : sa.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P ins.sem a ≠ .trap)
    (mk : ∀ (haOk : Frame.SlotOk c.hi sa) (bs : List UInt8),
      a.mem.loadBytes (Frame.get c.hi sa haOk hfr.hi_lt_usize).toBitVec k = some bs →
      ∀ (_hfit : (Frame.get c.hi sa haOk hfr.hi_lt_usize).toUSize.toNat + (k - 1) < c.mem.size),
        ∃ (val : UInt64) (hins : VM.InstrSafe P c ins),
          val = UInt64.ofNat (Nat.ofBytes bs) ∧
          (VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩
            hrel.mem_sz hfr.hi_lt_usize (fun _ hx => by cases hx) false
            (fun h => Bool.noConfusion h) ins hins).toStepOut =
            .next ⟨c.pc + 1, Frame.set c.hi d (val &&& m) (hfr.slotOk hd) hfr.hi_lt_usize,
              c.mem, c.stk, c.retCount⟩) : StepGoal P a c := by
  obtain ⟨hdOk, haOk, bs, hbs, hfit, hstep⟩ := sim_ld_k hrel hfr hk hsem hd ha hnottrap
  obtain ⟨val, hins, hval, hvm⟩ := mk haOk bs hbs hfit
  exact close_next h_uget hins hstep hvm
    (by rw [← hval]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget hnot hd _ hdOk _)

private theorem close_ldBool {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat) {d sa : Slot}
    (hget : P.code[a.pc]? = some (.ldBool d sa))
    (h_uget : P.code.uget c.pc hpc = .ldBool d sa)
    (hd : d.toNat < fn.numSlots.toNat) (ha : sa.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P (Instr.ldBool d sa).sem a ≠ .trap) : StepGoal P a c := by
  have hdOk := hfr.slotOk hd; have haOk := hfr.slotOk ha
  have hmem := hrel.mem_sz; have href := hrel.mem_ref; have hhi := hfr.hi_lt_usize
  have hga := hfr.get ha haOk hhi
  dsimp only [Instr.sem, AVM.dstep] at hnottrap
  rw [← hga] at hnottrap
  cases hm : AVM.memLoad a.mem 1 true (Frame.get c.hi sa haOk hhi) 1 with
  | none => simp [hm] at hnottrap
  | some v =>
    have hm0 := hm
    unfold AVM.memLoad at hm; simp only [Option.bind_eq_some_iff, ↓reduceIte] at hm
    obtain ⟨i, hi, hiv⟩ := hm
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hi; obtain ⟨bs, hbs, rfl⟩ := hi
    have hfit := (memRefines_loadBytes href hmem (by decide) hbs).1
    have hoff : (Frame.get c.hi sa haOk hhi).toUSize.toNat < c.mem.size :=
      (addr_toUSize_toNat (k := 1) (by decide) hfit hmem).2
    have hld : ld1 c.mem (Frame.get c.hi sa haOk hhi).toUSize hoff =
        UInt64.ofNat (Nat.ofBytes bs) := by
      simpa [u64_ofBitVec_toBitVec] using ld1_of_loadBytes href hmem hbs hoff
    have hv_eq : v = ld1 c.mem (Frame.get c.hi sa haOk hhi).toUSize hoff ∧
        ld1 c.mem (Frame.get c.hi sa haOk hhi).toUSize hoff ≤ 1 := by
      rw [int_ofBytes_eq_nat_ofBytes] at hiv; rw [hld]
      by_cases h01 : (((Nat.ofBytes bs : Int) == 0 || (Nat.ofBytes bs : Int) == 1)) = true
      · rw [ite_eq_left h01] at hiv; cases Option.some.inj hiv
        simp only [Bool.or_eq_true, beq_iff_eq] at h01
        rcases h01 with h0 | h1
        · have hn0 : Nat.ofBytes bs = 0 := Int.ofNat.inj h0
          rw [hn0]; exact ⟨rfl, by decide⟩
        · have hn1 : Nat.ofBytes bs = 1 := Int.ofNat.inj h1
          rw [hn1]; exact ⟨rfl, by decide⟩
      · rw [ite_eq_right h01] at hiv; cases hiv
    obtain ⟨hv1, hv2⟩ := hv_eq; subst hv1
    exact close_next (hmem := hmem) (hhi := hhi) h_uget ⟨hdOk, haOk, fun _ _ => ⟨hoff, hv2⟩⟩
      (by dsimp only [Instr.sem, AVM.dstep]; rw [← hga, hm0]) rfl
      (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd _ hdOk _)

private theorem close_st_k {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo} {ins : Instr}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    (hget : P.code[a.pc]? = some ins) (h_uget : P.code.uget c.pc hpc = ins)
    (hnot : ins.isTerminator = false) {k : Nat} (hk : 1 ≤ k) {sv sa : Slot}
    (hsem : ins.sem = .st k sv sa)
    (hv : sv.toNat < fn.numSlots.toNat) (ha : sa.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P ins.sem a ≠ .trap)
    (mk : ∀ (hvOk : Frame.SlotOk c.hi sv) (haOk : Frame.SlotOk c.hi sa)
        (_hfit : (Frame.get c.hi sa haOk hfr.hi_lt_usize).toUSize.toNat + (k - 1) < c.mem.size),
      ∃ (mem' : ByteArray) (hins : VM.InstrSafe P c ins),
        mem' = stKSpec k c.mem (Frame.get c.hi sa haOk hfr.hi_lt_usize).toUSize.toNat
          (Frame.get c.hi sv hvOk hfr.hi_lt_usize) ∧
        (VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩
          hrel.mem_sz hfr.hi_lt_usize (fun _ hx => by cases hx) false
          (fun h => Bool.noConfusion h) ins hins).toStepOut =
          .next ⟨c.pc + 1, c.hi, mem', c.stk, c.retCount⟩) : StepGoal P a c := by
  have hvOk := hfr.slotOk hv; have haOk := hfr.slotOk ha; have hhi := hfr.hi_lt_usize
  have hgv := hfr.get hv hvOk hhi; have hga := hfr.get ha haOk hhi
  rw [hsem] at hnottrap; dsimp only [AVM.dstep] at hnottrap
  rw [← hgv, ← hga] at hnottrap; unfold AVM.memStore at hnottrap
  cases hi : a.mem.loadInt (Frame.get c.hi sa haOk hhi).toBitVec k with
  | none => simp [hi] at hnottrap
  | some _ =>
    have hi0 := hi
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hi; obtain ⟨oldBs, hload, -⟩ := hi
    have hfit := (addr_toUSize_toNat hk
      (memRefines_loadBytes hrel.mem_ref hrel.mem_sz hk hload).1 hrel.mem_sz).2
    obtain ⟨mem', hins, hspec, hvm⟩ := mk hvOk haOk hfit
    exact close_next h_uget hins
      (by rw [hsem]; dsimp only [AVM.dstep]; rw [← hgv, ← hga]; unfold AVM.memStore
          rw [hi0]; dsimp only; rw [mem_storeInt_def, int_toBytes_natCast'])
      hvm (sim_st_addr_finish hwf hrel hfn hfr hle hlt hr hget hnot hk hload hspec)

/-! ## 4. Control-Flow (`jmp`, `jnz`, `call`, `callTable`, `callInd`, `ret`) Closers -/

/-- Shared `StateRel` transition for `call`, `callTable`, and `callInd`. -/
private theorem sim_call_stateRel {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {fi : UInt32} (hfiLt : fi.toNat < P.fns.size)
    {argBase retBase : Slot}
    (hargLe : argBase.toNat + (P.fns[fi.toNat]'hfiLt).arity.toNat ≤ fn.numSlots.toNat)
    (hretLe : retBase.toNat + (P.fns[fi.toNat]'hfiLt).retCount.toNat ≤ fn.numSlots.toNat)
    (harg : Frame.SliceOk c.hi argBase (P.fns[fi.toNat]'hfiLt).arity)
    (har : (P.fns[fi.toNat]'hfiLt).arity.toNat ≤ (P.fns[fi.toNat]'hfiLt).numSlots.toNat) :
    let callee := P.fns[fi.toNat]'hfiLt
    StateRel P
      { pc := callee.entry.toNat
        frame := AVM.initFrame callee.numSlots.toNat
          (AVM.readSlice a.frame argBase.toNat callee.arity.toNat)
        retCount := callee.retCount.toNat, mem := a.mem
        stk := ⟨a.pc + 1, a.frame, a.retCount, retBase⟩ :: a.stk }
      ⟨callee.entry.toUSize,
        Frame.copySlice c.hi argBase (Frame.initRegs callee.numSlots) 0 callee.arity
          harg (VM.callee_slice_ok _ har) hfr.hi_lt_usize (Frame.initRegs_lt_usize _),
        c.mem, ⟨c.pc + 1, c.hi, retBase, c.retCount⟩ :: c.stk, callee.retCount⟩ := by
  obtain ⟨hclosed, hapc, hmem, href, har_eq, _, hstk⟩ := hrel
  have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
  have hcalMem : P.fns[fi.toNat]'hfiLt ∈ P.fns.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hfiLt)
  have ⟨_, hclen, _, _, _⟩ := prog_wf_fn_props hwf hcalMem
  have hpc_lt : c.pc.toNat < P.code.size := by omega
  have hpc1 := pc_add_one_toNat hpc_lt hcsz
  have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget hnot
  have hcopy := Frame.copySlice_rel (srcBase := argBase) (dstBase := 0)
    (count := (P.fns[fi.toNat]'hfiLt).arity)
    hfr (FrameRel.initZero (P.fns[fi.toNat]'hfiLt).numSlots)
    harg (VM.callee_slice_ok _ har) hfr.hi_lt_usize (Frame.initRegs_lt_usize _)
    hargLe (by rw [show (0 : UInt16).toNat = 0 from rfl, Nat.zero_add]; exact har)
  rw [show (0 : UInt16).toNat = 0 from rfl,
    ← initFrame_eq_writeSlice_zero (P.fns[fi.toNat]'hfiLt).numSlots.toNat
      (AVM.readSlice a.frame argBase.toNat (P.fns[fi.toNat]'hfiLt).arity.toNat)
      (by rw [readSlice_length]; exact har)] at hcopy
  refine ⟨hclosed, (VM.u32_toUSize_toNat _).symm, hmem, href, rfl,
    ⟨P.fns[fi.toNat]'hfiLt, hcalMem, hcopy, Nat.le_refl _, Nat.lt_add_of_pos_right hclen, rfl⟩,
    ⟨by rw [hpc1, hapc], har_eq.symm, rfl, fn, hfn, hfr,
      Nat.le_trans hle (Nat.le_succ _), hnext, hr, hretLe, hstk⟩⟩

private theorem close_call {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat) {fnIdx : UInt32} {argBase retBase : Slot}
    (hget : P.code[a.pc]? = some (.call fnIdx argBase retBase))
    (h_uget : P.code.uget c.pc hpc = .call fnIdx argBase retBase)
    (hcall_wf : (Instr.call fnIdx argBase retBase).wf P.fns fn = true) : StepGoal P a c := by
  dsimp only [Instr.wf] at hcall_wf
  cases hlookup : P.fns[fnIdx.toNat]? with
  | none => simp [hlookup] at hcall_wf
  | some callee =>
    simp only [hlookup, Bool.and_eq_true, decide_eq_true_eq] at hcall_wf
    have hfnIdx : fnIdx.toNat < P.fns.size := (Array.getElem?_eq_some_iff.mp hlookup).1
    have hcallee_eq : P.fns[fnIdx.toNat]'hfnIdx = callee :=
      (Array.getElem?_eq_some_iff.mp hlookup).2
    have hcallee_mem : callee ∈ P.fns.toList :=
      Array.mem_toList_iff.mpr (hcallee_eq ▸ Array.getElem_mem hfnIdx)
    have ⟨_, _, _, hcar, _⟩ := prog_wf_fn_props hwf hcallee_mem
    have harg : Frame.SliceOk c.hi argBase (P.fns[fnIdx.toNat]'hfnIdx).arity :=
      hcallee_eq.symm ▸ hfr.sliceOk hcall_wf.1
    have har :
        (P.fns[fnIdx.toNat]'hfnIdx).arity.toNat ≤ (P.fns[fnIdx.toNat]'hfnIdx).numSlots.toNat :=
      hcallee_eq.symm ▸ hcar
    exact close_next (hmem := hrel.mem_sz) (hhi := hfr.hi_lt_usize) h_uget
      ⟨hfnIdx, fun _ => ⟨harg, har⟩⟩
      (by dsimp only [Instr.sem, AVM.dstep]; rw [hlookup, ← hcallee_eq])
      (by dsimp only [VM.stepSafeAux]; exact VM.execCall_nil_toStepOut ..)
      (sim_call_stateRel hwf hrel hfn hfr hle hlt hr hget rfl hfnIdx
        (hcallee_eq.symm ▸ hcall_wf.1) (hcallee_eq.symm ▸ hcall_wf.2) harg har)

private theorem close_callTable {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {tblIdx : UInt32} {idxSlot argBase retBase : Slot} {arity retCount : UInt16}
    (hget : P.code[a.pc]? = some (.callTable tblIdx idxSlot argBase retBase arity retCount))
    (h_uget : P.code.uget c.pc hpc = .callTable tblIdx idxSlot argBase retBase arity retCount)
    (hct_wf : (Instr.callTable tblIdx idxSlot argBase retBase arity retCount).wf P.fns fn = true)
    (hnottrap :
      AVM.dstep P (Instr.callTable tblIdx idxSlot argBase retBase arity retCount).sem a ≠ .trap) :
    StepGoal P a c := by
  inv_instr_wf hct_wf
  have hidxOk : Frame.SlotOk c.hi idxSlot := hfr.slotOk hct_wf.1.1
  have hhi := hfr.hi_lt_usize
  have hidxVal : AVM.frameGet a.frame idxSlot = Frame.get c.hi idxSlot hidxOk hhi :=
    (hfr.get hct_wf.1.1 hidxOk hhi).symm
  let vidx := Frame.get c.hi idxSlot hidxOk hhi
  have hnt := hnottrap; dsimp only [Instr.sem, AVM.dstep] at hnt; rw [hidxVal] at hnt
  by_cases hv32 : vidx.toNat < 2 ^ 32; rotate_left
  · rw [ite_eq_right hv32] at hnt; exact absurd rfl hnt
  rw [ite_eq_left hv32] at hnt
  cases htblL : P.callTables[tblIdx.toNat]? with
  | none => rw [htblL] at hnt; exact absurd rfl hnt
  | some tbl =>
    rw [htblL] at hnt; dsimp only at hnt
    have htblLt : tblIdx.toNat < P.callTables.size := (Array.getElem?_eq_some_iff.mp htblL).1
    have htblEq : P.callTables[tblIdx.toNat]'htblLt = tbl := (Array.getElem?_eq_some_iff.mp htblL).2
    cases hfnE : tbl[vidx.toNat]? with
    | none => rw [hfnE] at hnt; exact absurd rfl hnt
    | some fnIdx =>
      rw [hfnE] at hnt; dsimp only at hnt
      have hvLt : vidx.toNat < tbl.size := (Array.getElem?_eq_some_iff.mp hfnE).1
      have hfnIdxEq : tbl[vidx.toNat]'hvLt = fnIdx := (Array.getElem?_eq_some_iff.mp hfnE).2
      cases hfnL : P.fns[fnIdx.toNat]? with
      | none => rw [hfnL] at hnt; exact absurd rfl hnt
      | some callee =>
        rw [hfnL] at hnt; dsimp only at hnt
        have hfnLt : fnIdx.toNat < P.fns.size := (Array.getElem?_eq_some_iff.mp hfnL).1
        have hcalleeEq : P.fns[fnIdx.toNat]'hfnLt = callee := (Array.getElem?_eq_some_iff.mp hfnL).2
        by_cases hsig : (callee.arity == arity && callee.retCount == retCount) = true; rotate_left
        · rw [ite_eq_right hsig] at hnt; exact absurd rfl hnt
        have hsigP := (Bool.and_eq_true ..).mp hsig
        have harEq : callee.arity = arity := beq_iff_eq.mp hsigP.1
        have hrcEq : callee.retCount = retCount := beq_iff_eq.mp hsigP.2
        have hcallee_mem : callee ∈ P.fns.toList :=
          Array.mem_toList_iff.mpr (hcalleeEq ▸ Array.getElem_mem hfnLt)
        have ⟨_, _, _, hcar, _⟩ := prog_wf_fn_props hwf hcallee_mem
        have hfnIdxEq' :
            (P.callTables[tblIdx.toNat]'htblLt)[vidx.toNat]'(htblEq.symm ▸ hvLt) = fnIdx := by
          have hcongr : ∀ {x y : Array UInt32} (hxy : x = y) (hx : vidx.toNat < x.size)
              (hy : vidx.toNat < y.size), x[vidx.toNat]'hx = y[vidx.toNat]'hy :=
            fun hxy _ _ => by subst hxy; rfl
          exact (hcongr htblEq _ hvLt).trans hfnIdxEq
        have harg : Frame.SliceOk c.hi argBase (P.fns[fnIdx.toNat]'hfnLt).arity := by
          rw [hcalleeEq, harEq]; exact hfr.sliceOk hct_wf.1.2
        have har : (P.fns[fnIdx.toNat]'hfnLt).arity.toNat ≤
            (P.fns[fnIdx.toNat]'hfnLt).numSlots.toNat := hcalleeEq.symm ▸ hcar
        have hsafe : VM.InstrSafe P c
            (.callTable tblIdx idxSlot argBase retBase arity retCount) := by
          refine ⟨hidxOk, htblLt, fun hhi' hidx' htbl' => ?_⟩
          have hvEq : Frame.get c.hi idxSlot hidx' hhi' = vidx := rfl
          rw [hvEq]
          have hvLt' : vidx.toNat < (P.callTables[tblIdx.toNat]'htbl').size := htblEq.symm ▸ hvLt
          refine ⟨hv32, hvLt', fun hv'' => ?_⟩
          have hfiEq : (P.callTables[tblIdx.toNat]'htbl')[vidx.toNat]'hv'' = fnIdx := hfnIdxEq'
          rw [hfiEq]
          refine ⟨hfnLt, fun hfn' => ?_⟩
          have hcEq : P.fns[fnIdx.toNat]'hfn' = callee := hcalleeEq
          exact ⟨hcEq ▸ harEq, hcEq ▸ hrcEq, harg, har⟩
        let fi := (P.callTables[tblIdx.toNat]'htblLt)[vidx.toNat]'(htblEq.symm ▸ hvLt)
        have hfiLt : fi.toNat < P.fns.size := by dsimp only [fi]; rw [hfnIdxEq']; exact hfnLt
        have hcalAt : P.fns[fi.toNat]'hfiLt = callee := by
          have h1 : P.fns[fi.toNat]'hfiLt = P.fns[fnIdx.toNat]'hfnLt := by
            congr 1; exact congrArg UInt32.toNat hfnIdxEq'
          exact h1.trans hcalleeEq
        have hargFi : Frame.SliceOk c.hi argBase (P.fns[fi.toNat]'hfiLt).arity := by
          rw [hcalAt, harEq]; exact hfr.sliceOk hct_wf.1.2
        have harFi :
            (P.fns[fi.toNat]'hfiLt).arity.toNat ≤ (P.fns[fi.toNat]'hfiLt).numSlots.toNat :=
          hcalAt.symm ▸ hcar
        exact close_next (hmem := hrel.mem_sz) (hhi := hhi) h_uget hsafe
          (by dsimp only [Instr.sem, AVM.dstep]
              rw [hidxVal, ite_eq_left hv32, htblL]; dsimp only
              rw [hfnE]; dsimp only; rw [hfnL]; dsimp only
              rw [ite_eq_left hsig, ← hcalAt])
          (by dsimp only [VM.stepSafeAux]; exact VM.execCallTable_nil_toStepOut ..)
          (sim_call_stateRel hwf hrel hfn hfr hle hlt hr hget rfl hfiLt
            (by rw [hcalAt, harEq]; exact hct_wf.1.2)
            (by rw [hcalAt, hrcEq]; exact hct_wf.2) hargFi harFi)

private theorem close_callInd {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ptrSlot argBase retBase : Slot} {arity retCount : UInt16}
    (hget : P.code[a.pc]? = some (.callInd ptrSlot argBase retBase arity retCount))
    (h_uget : P.code.uget c.pc hpc = .callInd ptrSlot argBase retBase arity retCount)
    (hci_wf : (Instr.callInd ptrSlot argBase retBase arity retCount).wf P.fns fn = true)
    (hnottrap :
      AVM.dstep P (Instr.callInd ptrSlot argBase retBase arity retCount).sem a ≠ .trap) :
    StepGoal P a c := by
  inv_instr_wf hci_wf
  have hptrOk : Frame.SlotOk c.hi ptrSlot := hfr.slotOk hci_wf.1.1
  have hhi := hfr.hi_lt_usize
  have hptrVal : AVM.frameGet a.frame ptrSlot = Frame.get c.hi ptrSlot hptrOk hhi :=
    (hfr.get hci_wf.1.1 hptrOk hhi).symm
  let vptr := Frame.get c.hi ptrSlot hptrOk hhi
  have hnt := hnottrap; dsimp only [Instr.sem, AVM.dstep] at hnt; rw [hptrVal] at hnt
  cases hdec : decodeFnHandle? vptr with
  | none => rw [hdec] at hnt; exact absurd rfl hnt
  | some fnIdx =>
    rw [hdec] at hnt; dsimp only at hnt
    have hfnIdxEq : fnIdx = (vptr >>> 3).toUInt32 := by
      unfold decodeFnHandle? at hdec; split at hdec
      · exact (Option.some.inj hdec).symm
      · cases hdec
    cases hfnL : P.fns[fnIdx.toNat]? with
    | none => rw [hfnL] at hnt; exact absurd rfl hnt
    | some callee =>
      rw [hfnL] at hnt; dsimp only at hnt
      have hfnLt : fnIdx.toNat < P.fns.size := (Array.getElem?_eq_some_iff.mp hfnL).1
      have hcalleeEq : P.fns[fnIdx.toNat]'hfnLt = callee := (Array.getElem?_eq_some_iff.mp hfnL).2
      by_cases hsig : (callee.arity == arity && callee.retCount == retCount) = true; rotate_left
      · rw [ite_eq_right hsig] at hnt; exact absurd rfl hnt
      have hsigP := (Bool.and_eq_true ..).mp hsig
      have harEq : callee.arity = arity := beq_iff_eq.mp hsigP.1
      have hrcEq : callee.retCount = retCount := beq_iff_eq.mp hsigP.2
      have hcallee_mem : callee ∈ P.fns.toList :=
        Array.mem_toList_iff.mpr (hcalleeEq ▸ Array.getElem_mem hfnLt)
      have ⟨_, _, _, hcar, _⟩ := prog_wf_fn_props hwf hcallee_mem
      subst hfnIdxEq
      have harg :
          Frame.SliceOk c.hi argBase (P.fns[((vptr >>> 3).toUInt32).toNat]'hfnLt).arity := by
        rw [hcalleeEq, harEq]; exact hfr.sliceOk hci_wf.1.2
      have har : (P.fns[((vptr >>> 3).toUInt32).toNat]'hfnLt).arity.toNat ≤
          (P.fns[((vptr >>> 3).toUInt32).toNat]'hfnLt).numSlots.toNat := hcalleeEq.symm ▸ hcar
      have hsafe : VM.InstrSafe P c (.callInd ptrSlot argBase retBase arity retCount) :=
        ⟨hptrOk, fun _ _ => ⟨hdec, hfnLt, fun _ =>
          ⟨hcalleeEq.symm ▸ harEq, hcalleeEq.symm ▸ hrcEq, harg, har⟩⟩⟩
      exact close_next (hmem := hrel.mem_sz) (hhi := hhi) h_uget hsafe
        (by dsimp only [Instr.sem, AVM.dstep]; rw [hptrVal, hdec]; dsimp only
            rw [hfnL]; dsimp only; rw [ite_eq_left hsig, ← hcalleeEq])
        (by dsimp only [VM.stepSafeAux]; exact VM.execCall_nil_toStepOut ..)
        (sim_call_stateRel hwf hrel hfn hfr hle hlt hr hget rfl hfnLt
          (by rw [hcalleeEq, harEq]; exact hci_wf.1.2)
          (by rw [hcalleeEq, hrcEq]; exact hci_wf.2) harg har)

private theorem close_ret {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hrel : StateRel P a c)
    (hfr : FrameRel fn.numSlots a.frame c.hi) (hr : a.retCount = fn.retCount.toNat)
    {resBase : Slot} (h_uget : P.code.uget c.pc hpc = .ret resBase)
    (hret_wf : (Instr.ret resBase).wf P.fns fn = true) : StepGoal P a c := by
  rcases c with ⟨cpc, chi, cmem, cstk, crc⟩
  have hret_le : resBase.toNat + fn.retCount.toNat ≤ fn.numSlots.toNat := of_decide_eq_true hret_wf
  obtain ⟨hclosed, _, hmem, href, har, _, hstkRel⟩ := hrel
  have hres : Frame.SliceOk chi resBase crc :=
    hfr.sliceOk (by rw [← har, hr]; exact hret_le)
  cases ha_stk : a.stk with
  | nil =>
    cases cstk with
    | cons _ _ => rw [ha_stk] at hstkRel; cases hstkRel
    | nil =>
      refine ⟨⟨hpc, hmem, hfr.hi_lt_usize, h_uget ▸ ⟨hres, trivial⟩⟩, ?_⟩
      have hstep : VM.stepSafe P ⟨cpc, chi, cmem, [], crc⟩
            ⟨hpc, hmem, hfr.hi_lt_usize, h_uget ▸ ⟨hres, trivial⟩⟩ =
          (VM.execRet chi cmem ⟨[], [], crc, 0⟩ resBase hfr.hi_lt_usize
            (fun _ hx => by cases hx) hres trivial).toStepOut := by
        rw [stepSafe_at h_uget]; rfl
      rw [hstep, h_uget,
        VM.execRet_nil_toStepOut chi cmem [] crc resBase hfr.hi_lt_usize hres trivial]
      dsimp only [Instr.sem, AVM.dstep]; simp only [ha_stk]
      exact ⟨by rw [Frame.readSlice_eq hfr resBase crc hres hfr.hi_lt_usize
        (by rw [← har, hr]; exact hret_le), ← har], href⟩
  | cons as restA =>
    cases cstk with
    | nil => rw [ha_stk] at hstkRel; cases hstkRel
    | cons cs restC =>
      rw [ha_stk] at hstkRel
      obtain ⟨hspc, hsrc, hsrb, fnC, hfnC, hfrC, hleC, hltC, hrC, hrb_le, hrest⟩ := hstkRel
      have hs_ok : cs.hi.size < USize.size ∧ Frame.SliceOk cs.hi cs.retBase crc :=
        ⟨hfrC.hi_lt_usize, hfrC.sliceOk (by rw [← har, hsrb]; exact hrb_le)⟩
      refine ⟨⟨hpc, hmem, hfr.hi_lt_usize, h_uget ▸ ⟨hres, hs_ok⟩⟩, ?_⟩
      have hstep : VM.stepSafe P ⟨cpc, chi, cmem, cs :: restC, crc⟩
            ⟨hpc, hmem, hfr.hi_lt_usize, h_uget ▸ ⟨hres, hs_ok⟩⟩ =
          (VM.execRet chi cmem ⟨cs :: restC, [], crc, 0⟩ resBase hfr.hi_lt_usize
            (fun _ hx => by cases hx) hres hs_ok).toStepOut := by
        rw [stepSafe_at h_uget]; rfl
      rw [hstep, h_uget,
        VM.execRet_nil_toStepOut chi cmem (cs :: restC) crc resBase hfr.hi_lt_usize hres hs_ok]
      dsimp only [Instr.sem, AVM.dstep]; simp only [ha_stk]
      have hcopy := Frame.copySlice_rel (srcBase := resBase) (dstBase := cs.retBase)
        (count := crc) hfr hfrC hres hs_ok.2 hfr.hi_lt_usize hs_ok.1
        (by rw [← har, hr]; exact hret_le) (by rw [← har, hsrb]; exact hrb_le)
      rw [← har, congrArg UInt16.toNat hsrb] at hcopy
      exact ⟨hclosed, hspc.symm, hmem, href, hsrc.symm,
        ⟨fnC, hfnC, hcopy, hleC, hltC, hrC⟩, by simpa [hrC] using hrest⟩

private theorem stackRel_map_pc {P : Prog} :
    ∀ {rCnt : Nat} {astk : List AVM.SavedFrame} {cstk : List VM.SavedFrame},
      StackRel P rCnt astk cstk → cstk.map (·.pc.toNat) = astk.map (·.pc)
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, h => by
    simp only [List.map_cons, h.1, stackRel_map_pc h.2.2.2.choose_spec.2.2.2.2.2.2]

private theorem wf2 {a b : Prop} [Decidable a] [Decidable b]
    (h : (decide a && decide b) = true) : a ∧ b :=
  let h := (Bool.and_eq_true ..).mp h
  ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

private theorem wf3 {a b c : Prop} [Decidable a] [Decidable b] [Decidable c]
    (h : (decide a && decide b && decide c) = true) : a ∧ b ∧ c :=
  let h1 := (Bool.and_eq_true ..).mp h
  let h2 := wf2 h1.1
  ⟨h2.1, h2.2, of_decide_eq_true h1.2⟩

private theorem wf4l {a b c : Prop} {d : Bool} [Decidable a] [Decidable b] [Decidable c]
    (h : (decide a && decide b && decide c && d) = true) : a ∧ b ∧ c :=
  wf3 ((Bool.and_eq_true ..).mp h).1

private theorem wf2l {a b : Prop} {c : Bool} [Decidable a] [Decidable b]
    (h : (decide a && decide b && c) = true) : a ∧ b :=
  wf2 ((Bool.and_eq_true ..).mp h).1

private theorem wf2ll {a b : Prop} {c d : Bool} [Decidable a] [Decidable b]
    (h : (decide a && decide b && c && d) = true) : a ∧ b :=
  wf2l ((Bool.and_eq_true ..).mp h).1

private theorem close_addc_subb {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {d0 d1 sa sb sc : Slot} {n : UInt8} {m : UInt64} (isSub : Bool)
    (hget : P.code[a.pc]? =
      some (if isSub then Instr.subb d0 d1 sa sb sc m else Instr.addc d0 d1 sa sb sc n m))
    (h_uget : P.code.uget c.pc hpc =
      if isSub then Instr.subb d0 d1 sa sb sc m else Instr.addc d0 d1 sa sb sc n m)
    (hins_wf : (if isSub then Instr.subb d0 d1 sa sb sc m else Instr.addc d0 d1 sa sb sc n m).wf
      P.fns fn = true) : StepGoal P a c := by
  cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hget h_uget hins_wf
  · inv_instr_wf hins_wf
    exact close_tern2 hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl
      hins_wf.1.1.1.1.1 hins_wf.1.1.1.1.2 hins_wf.1.1.1.2 hins_wf.1.1.2 hins_wf.1.2
      ⟨hfr.slotOk hins_wf.1.1.1.1.1, hfr.slotOk hins_wf.1.1.1.1.2, hfr.slotOk hins_wf.1.1.1.2,
       hfr.slotOk hins_wf.1.1.2, hfr.slotOk hins_wf.1.2⟩
      (by dsimp only [VM.stepSafeAux]
          exact set2_congr (congrArg Prod.fst (vm_addc_eq ..)) (congrArg Prod.snd (vm_addc_eq ..)))
  · inv_instr_wf hins_wf
    exact close_tern2 hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl
      hins_wf.1.1.1.1 hins_wf.1.1.1.2 hins_wf.1.1.2 hins_wf.1.2 hins_wf.2
      ⟨hfr.slotOk hins_wf.1.1.1.1, hfr.slotOk hins_wf.1.1.1.2, hfr.slotOk hins_wf.1.1.2,
       hfr.slotOk hins_wf.1.2, hfr.slotOk hins_wf.2⟩
      (by dsimp only [VM.stepSafeAux]
          exact set2_congr (congrArg Prod.fst (vm_subb_eq ..)) (congrArg Prod.snd (vm_subb_eq ..)))

private theorem close_umulw {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat) {d0 d1 sa sb : Slot} {n : UInt8} {m : UInt64}
    (hget : P.code[a.pc]? = some (.umulw d0 d1 sa sb n m))
    (h_uget : P.code.uget c.pc hpc = .umulw d0 d1 sa sb n m)
    (hins_wf : (Instr.umulw d0 d1 sa sb n m).wf P.fns fn = true) : StepGoal P a c := by
  inv_instr_wf hins_wf
  exact close_bin2 hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl
    hins_wf.1.1.1.1 hins_wf.1.1.1.2 hins_wf.1.1.2 hins_wf.1.2
    ⟨hfr.slotOk hins_wf.1.1.1.1, hfr.slotOk hins_wf.1.1.1.2,
     hfr.slotOk hins_wf.1.1.2, hfr.slotOk hins_wf.1.2⟩
    (by dsimp only [VM.stepSafeAux]
        have h := vm_umulw_eq n m
          (Frame.get c.hi sa (hfr.slotOk hins_wf.1.1.2) hfr.hi_lt_usize)
          (Frame.get c.hi sb (hfr.slotOk hins_wf.1.2) hfr.hi_lt_usize)
        by_cases h64 : (n == 64) = true
        · rw [ite_eq_left h64] at h ⊢
          exact set2_congr (congrArg Prod.fst h) (congrArg Prod.snd h)
        · rw [ite_eq_right h64] at h ⊢; by_cases h32 : n ≤ 32
          · rw [ite_eq_left h32] at h ⊢
            exact set2_congr (congrArg Prod.fst h) (congrArg Prod.snd h)
          · rw [ite_eq_right h32] at h ⊢
            exact set2_congr (congrArg Prod.fst h) (congrArg Prod.snd h))

private theorem close_smulw {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat) {d0 d1 sa sb : Slot} {n sh : UInt8} {m : UInt64}
    (hget : P.code[a.pc]? = some (.smulw d0 d1 sa sb n sh m))
    (h_uget : P.code.uget c.pc hpc = .smulw d0 d1 sa sb n sh m)
    (hins_wf : (Instr.smulw d0 d1 sa sb n sh m).wf P.fns fn = true) : StepGoal P a c := by
  inv_instr_wf hins_wf
  exact close_bin2 hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl
    hins_wf.1.1.1.1.1 hins_wf.1.1.1.1.2 hins_wf.1.1.1.2 hins_wf.1.1.2
    ⟨hfr.slotOk hins_wf.1.1.1.1.1, hfr.slotOk hins_wf.1.1.1.1.2,
     hfr.slotOk hins_wf.1.1.1.2, hfr.slotOk hins_wf.1.1.2⟩
    (by dsimp only [VM.stepSafeAux]
        exact set2_congr
          (congrArg Prod.fst (vm_smulw_eq ..)) (congrArg Prod.snd (vm_smulw_eq ..)))

private theorem close_ld_w {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat) (w : Nat) {d sa : Slot} {m : UInt64}
    (hget : P.code[a.pc]? = some (match w with
      | 0 => Instr.ld1 d sa m | 1 => Instr.ld2 d sa m
      | 2 => Instr.ld4 d sa m | _ => Instr.ld8 d sa m))
    (h_uget : P.code.uget c.pc hpc = match w with
      | 0 => Instr.ld1 d sa m | 1 => Instr.ld2 d sa m
      | 2 => Instr.ld4 d sa m | _ => Instr.ld8 d sa m)
    (hd : d.toNat < fn.numSlots.toNat) (ha : sa.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P (match w with
      | 0 => Instr.ld1 d sa m | 1 => Instr.ld2 d sa m
      | 2 => Instr.ld4 d sa m | _ => Instr.ld8 d sa m).sem a ≠ .trap) : StepGoal P a c := by
  have hmem := hrel.mem_sz; have href := hrel.mem_ref
  match w with
  | 0 =>
    exact close_ld_k hwf hrel hfn hfr hle hlt hr hget h_uget rfl (by decide) rfl hd ha hnottrap
      fun haOk bs hbs hfit => ⟨ld1 c.mem _ hfit, ⟨hfr.slotOk hd, haOk, fun _ _ => hfit⟩,
        by simpa [u64_ofBitVec_toBitVec] using ld1_of_loadBytes href hmem hbs hfit, rfl⟩
  | 1 =>
    exact close_ld_k hwf hrel hfn hfr hle hlt hr hget h_uget rfl (by decide) rfl hd ha hnottrap
      fun haOk bs hbs hfit => ⟨ld2 c.mem _ hfit hmem, ⟨hfr.slotOk hd, haOk, fun _ _ => hfit⟩,
        by simpa [u64_ofBitVec_toBitVec] using ld2_of_loadBytes href hmem hbs hfit, rfl⟩
  | 2 =>
    exact close_ld_k hwf hrel hfn hfr hle hlt hr hget h_uget rfl (by decide) rfl hd ha hnottrap
      fun haOk bs hbs hfit => ⟨ld4 c.mem _ hfit hmem, ⟨hfr.slotOk hd, haOk, fun _ _ => hfit⟩,
        by simpa [u64_ofBitVec_toBitVec] using ld4_of_loadBytes href hmem hbs hfit, rfl⟩
  | _ + 3 =>
    exact close_ld_k hwf hrel hfn hfr hle hlt hr hget h_uget rfl (by decide) rfl hd ha hnottrap
      fun haOk bs hbs hfit => ⟨ld8 c.mem _ hfit hmem, ⟨hfr.slotOk hd, haOk, fun _ _ => hfit⟩,
        by simpa [u64_ofBitVec_toBitVec] using ld8_of_loadBytes href hmem hbs hfit, rfl⟩

private theorem close_st_w {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    {hpc : c.pc.toNat < P.code.size} (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat) (w : Nat) {sv sa : Slot}
    (hget : P.code[a.pc]? = some (match w with
      | 0 => Instr.st1 sv sa | 1 => Instr.st2 sv sa
      | 2 => Instr.st4 sv sa | _ => Instr.st8 sv sa))
    (h_uget : P.code.uget c.pc hpc = match w with
      | 0 => Instr.st1 sv sa | 1 => Instr.st2 sv sa
      | 2 => Instr.st4 sv sa | _ => Instr.st8 sv sa)
    (hv : sv.toNat < fn.numSlots.toNat) (ha : sa.toNat < fn.numSlots.toNat)
    (hnottrap : AVM.dstep P (match w with
      | 0 => Instr.st1 sv sa | 1 => Instr.st2 sv sa
      | 2 => Instr.st4 sv sa | _ => Instr.st8 sv sa).sem a ≠ .trap) : StepGoal P a c := by
  have hmem := hrel.mem_sz
  match w with
  | 0 =>
    exact close_st_k (ins := .st1 sv sa) hwf hrel hfn hfr hle hlt hr hget h_uget rfl (by decide)
      rfl hv ha hnottrap fun hvOk haOk hfit =>
        ⟨_, ⟨hvOk, haOk, fun _ _ => hfit⟩, st1_eq_spec .., rfl⟩
  | 1 =>
    exact close_st_k (ins := .st2 sv sa) hwf hrel hfn hfr hle hlt hr hget h_uget rfl (by decide)
      rfl hv ha hnottrap fun hvOk haOk hfit =>
        ⟨_, ⟨hvOk, haOk, fun _ _ => hfit⟩, st2_eq_spec c.mem _ _ hfit hmem,
          by dsimp only [VM.stepSafeAux]; rw [dite_eq_right Bool.false_ne_true]⟩
  | 2 =>
    exact close_st_k (ins := .st4 sv sa) hwf hrel hfn hfr hle hlt hr hget h_uget rfl (by decide)
      rfl hv ha hnottrap fun hvOk haOk hfit =>
        ⟨_, ⟨hvOk, haOk, fun _ _ => hfit⟩, st4_eq_spec c.mem _ _ hfit hmem,
          by dsimp only [VM.stepSafeAux]; rw [dite_eq_right Bool.false_ne_true]⟩
  | _ + 3 =>
    exact close_st_k (ins := .st8 sv sa) hwf hrel hfn hfr hle hlt hr hget h_uget rfl (by decide)
      rfl hv ha hnottrap fun hvOk haOk hfit =>
        ⟨_, ⟨hvOk, haOk, fun _ _ => hfit⟩, st8_eq_spec c.mem _ _ hfit hmem,
          by dsimp only [VM.stepSafeAux]; rw [dite_eq_right Bool.false_ne_true]⟩

/-! ## 5. Single-Pass Instruction Dispatch (`stepSafe_eq_dstep` & `stepSafe_sim`) -/

/-- Bridge between `VM.stepSafe` and `AVM.dstep` via `Instr.sem`. -/
public theorem stepSafe_eq_dstep {P : Prog} {a : AVM.State} {c : VM.State}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c) (hnottrap : AVM.step P a ≠ .trap) :
    ∃ (hs : VM.SafeStep P c),
      match AVM.dstep P (P.code.uget c.pc hs.hpc).sem a, VM.stepSafe P c hs with
      | .done rs m', .done rs' mem' => rs' = rs ∧ MemRefines mem' m'
      | .next a', .next c' => StateRel P a' c'
      | _, _ => False := by
  have ⟨hclosed, hapc, hmem, href, har, ⟨fn, hfn, hfr, hle, hlt, hr⟩, hstk⟩ := hrel
  have ⟨hcsz, hlen, hbound, _, hwfr⟩ := prog_wf_fn_props hwf hfn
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
    dsimp only [Instr.wf, tgtInRange] at hins_wf
    have htgt := (Bool.and_eq_true ..).mp hins_wf
    exact close_next (hmem := hmem) (hhi := hhi) h_uget trivial rfl rfl
      ⟨hclosed, (VM.u32_toUSize_toNat tgt).symm, hmem, href, har,
        ⟨fn, hfn, hfr, of_decide_eq_true htgt.1, of_decide_eq_true htgt.2, hr⟩, hstk⟩
  case jnz slotC tgt =>
    inv_instr_wf hins_wf
    have hcOk := hfr.slotOk hins_wf.1
    have htgtRaw := hins_wf.2; unfold tgtInRange at htgtRaw
    have htgt := (Bool.and_eq_true ..).mp htgtRaw
    have hpc1 := pc_add_one_toNat hpc hcsz
    have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget rfl
    exact close_next (hmem := hmem) (hhi := hhi)
      (a' := { a with pc := if Frame.get c.hi slotC hcOk hhi != 0 then
        tgt.toNat else a.pc + 1 }) h_uget hcOk
      (by dsimp only [Instr.sem, AVM.dstep]; rw [hfr.get hins_wf.1 hcOk hhi]) rfl (by
        by_cases hnz : (Frame.get c.hi slotC hcOk hhi != 0) = true
        · rw [ite_eq_left hnz, ite_eq_left hnz]
          exact ⟨hclosed, (VM.u32_toUSize_toNat tgt).symm, hmem, href, har,
            ⟨fn, hfn, hfr, of_decide_eq_true htgt.1, of_decide_eq_true htgt.2, hr⟩, hstk⟩
        · rw [ite_eq_right hnz, ite_eq_right hnz]
          exact ⟨hclosed, by dsimp only; rw [hpc1, hapc], hmem, href, har,
            ⟨fn, hfn, hfr, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩, hstk⟩)
  case call => exact close_call hwf hrel hfn hfr hle hlt hr hget h_uget hins_wf
  case callTable => exact close_callTable hwf hrel hfn hfr hle hlt hr hget h_uget hins_wf hnottrap'
  case callInd => exact close_callInd hwf hrel hfn hfr hle hlt hr hget h_uget hins_wf hnottrap'
  case ret => exact close_ret hrel hfr hr h_uget hins_wf
  case trap => exact absurd rfl hnottrap'
  case stackAddr d off =>
    have hd : d.toNat < fn.numSlots.toNat := of_decide_eq_true hins_wf
    have hslot := hfr.slotOk hd
    have hstkMap := stackRel_map_pc hstk
    exact close_next (hmem := hmem) (hhi := hhi) h_uget hslot rfl
      (by dsimp only [VM.stepSafeAux]; rw [← hapc, hstkMap])
      (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd _ hslot hhi)
  case roAddr d off =>
    have hd : d.toNat < fn.numSlots.toNat := of_decide_eq_true hins_wf
    have hslot := hfr.slotOk hd
    exact close_next (hmem := hmem) (hhi := hhi) h_uget hslot rfl rfl
      (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd _ hslot hhi)
  case movI d imm =>
    have hd : d.toNat < fn.numSlots.toNat := of_decide_eq_true hins_wf
    exact close_next (hmem := hmem) (hhi := hhi) h_uget (hfr.slotOk hd) rfl rfl
      (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd imm (hfr.slotOk hd) hhi)
  case addM | subM | mulM | and | or | xor | udiv0 =>
    have ⟨hd, ha, hb⟩ := wf3 hins_wf
    exact close_bin hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl hd ha hb
      ⟨hfr.slotOk hd, hfr.slotOk ha, hfr.slotOk hb⟩ rfl
  case shlM | lshr | ashr | rotl | rotr | sdiv0 =>
    have ⟨hd, ha, hb⟩ := wf4l hins_wf
    exact close_bin hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl hd ha hb
      ⟨hfr.slotOk hd, hfr.slotOk ha, hfr.slotOk hb⟩ rfl
  case negM | notM | mov | zext | trunc | popcnt =>
    have ⟨hd, ha⟩ := wf2 hins_wf
    exact close_un hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl hd ha
      ⟨hfr.slotOk hd, hfr.slotOk ha⟩ rfl
  case addI | subI | mulI | andI | orI | xorI =>
    have ⟨hd, ha⟩ := wf2 hins_wf
    exact close_binI hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl hd ha
      ⟨hfr.slotOk hd, hfr.slotOk ha⟩ rfl
  case shlI | lshrI | ashrI | sext | clz | ctz | bswap =>
    have ⟨hd, ha⟩ := wf2l hins_wf
    exact close_un hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl hd ha
      ⟨hfr.slotOk hd, hfr.slotOk ha⟩ rfl
  case rotlI | rotrI =>
    have ⟨hd, ha⟩ := wf2ll hins_wf
    exact close_un hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl hd ha
      ⟨hfr.slotOk hd, hfr.slotOk ha⟩ rfl
  case cmp =>
    have ⟨hd, ha, hb⟩ := wf4l ((Bool.and_eq_true ..).mp hins_wf).1
    exact close_bin hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl hd ha hb
      ⟨hfr.slotOk hd, hfr.slotOk ha, hfr.slotOk hb⟩
      (by dsimp only [VM.stepSafeAux]; rw [VM.vmEvalCmp_eq])
  case cmpI =>
    have ⟨hd, ha⟩ := wf2ll hins_wf
    exact close_binI hwf hrel hfn hfr hle hlt hr hget h_uget rfl rfl hd ha
      ⟨hfr.slotOk hd, hfr.slotOk ha⟩ (by dsimp only [VM.stepSafeAux]; rw [VM.vmEvalCmp_eq])
  case select d sc sa sb =>
    have h1 := (Bool.and_eq_true ..).mp hins_wf
    have ⟨hd, hc, ha⟩ := wf3 h1.1; have hb := of_decide_eq_true h1.2
    have hdOk := hfr.slotOk hd; have hcOk := hfr.slotOk hc
    have haOk := hfr.slotOk ha; have hbOk := hfr.slotOk hb
    exact close_next (hmem := hmem) (hhi := hhi) h_uget ⟨hdOk, hcOk, haOk, hbOk⟩
      (by dsimp only [Instr.sem, AVM.dstep]
          rw [← hfr.get hc hcOk hhi, ← hfr.get ha haOk hhi, ← hfr.get hb hbOk hhi])
      rfl (stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hd _ hdOk hhi)
  case addc => exact close_addc_subb hwf hrel hfn hfr hle hlt hr false hget h_uget hins_wf
  case subb => exact close_addc_subb (n := 0) hwf hrel hfn hfr hle hlt hr true hget h_uget hins_wf
  case umulw => exact close_umulw hwf hrel hfn hfr hle hlt hr hget h_uget hins_wf
  case smulw => exact close_smulw hwf hrel hfn hfr hle hlt hr hget h_uget hins_wf
  case udiv =>
    have ⟨hd, ha, hb⟩ := wf3 hins_wf
    exact close_udiv_rem hwf hrel hfn hfr hle hlt hr false hget h_uget hd ha hb hnottrap'
  case urem =>
    have ⟨hd, ha, hb⟩ := wf3 hins_wf
    exact close_udiv_rem hwf hrel hfn hfr hle hlt hr true hget h_uget hd ha hb hnottrap'
  case sdiv =>
    have ⟨hd, ha, hb⟩ := wf4l hins_wf
    exact close_sdiv_rem hwf hrel hfn hfr hle hlt hr false hget h_uget hd ha hb hnottrap'
  case srem =>
    have ⟨hd, ha, hb⟩ := wf4l hins_wf
    exact close_sdiv_rem hwf hrel hfn hfr hle hlt hr true hget h_uget hd ha hb hnottrap'
  case ld1 =>
    have ⟨hd, ha⟩ := wf2 hins_wf
    exact close_ld_w hwf hrel hfn hfr hle hlt hr 0 hget h_uget hd ha hnottrap'
  case ld2 =>
    have ⟨hd, ha⟩ := wf2 hins_wf
    exact close_ld_w hwf hrel hfn hfr hle hlt hr 1 hget h_uget hd ha hnottrap'
  case ld4 =>
    have ⟨hd, ha⟩ := wf2 hins_wf
    exact close_ld_w hwf hrel hfn hfr hle hlt hr 2 hget h_uget hd ha hnottrap'
  case ld8 =>
    have ⟨hd, ha⟩ := wf2 hins_wf
    exact close_ld_w hwf hrel hfn hfr hle hlt hr 3 hget h_uget hd ha hnottrap'
  case ldBool =>
    have ⟨hd, ha⟩ := wf2 hins_wf
    exact close_ldBool hwf hrel hfn hfr hle hlt hr hget h_uget hd ha hnottrap'
  case st1 =>
    have ⟨hv, ha⟩ := wf2 hins_wf
    exact close_st_w hwf hrel hfn hfr hle hlt hr 0 hget h_uget hv ha hnottrap'
  case st2 =>
    have ⟨hv, ha⟩ := wf2 hins_wf
    exact close_st_w hwf hrel hfn hfr hle hlt hr 1 hget h_uget hv ha hnottrap'
  case st4 =>
    have ⟨hv, ha⟩ := wf2 hins_wf
    exact close_st_w hwf hrel hfn hfr hle hlt hr 2 hget h_uget hv ha hnottrap'
  case st8 =>
    have ⟨hv, ha⟩ := wf2 hins_wf
    exact close_st_w hwf hrel hfn hfr hle hlt hr 3 hget h_uget hv ha hnottrap'
  case ld4x | st4x | ld1x | st1x | ld8d | st8d | ld8x | st8x | ld4d | st4d | ld1d | st1d
     | jeq | jne | jult | juge | jeqI | jneI | jtst | jntst
     | jvgt | jvge | jsgt8 | jslt8 | incjlt =>
    obtain ⟨hs, _, _, _, hd, hstep, hrel'⟩ :=
      stepSafe_eq_dstep_super hwf hrel hfn hfr hle hlt hr _ hget hins_wf hnottrap' trivial
    exact ⟨hs, by rw [hd, hstep]; exact hrel'⟩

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
  have ⟨_, _, _, _, hwfr⟩ := prog_wf_fn_props hwf hfn
  obtain ⟨ins, hget, _⟩ := wfRange_getElem fn.entry.toNat fn.codeLen.toNat a.pc hwfr hle hlt
  have h_uget : P.code.uget c.pc hs.hpc = ins := by
    have := Array.getElem?_eq_some_iff.mp hget
    simpa [Array.uget, ← hapc] using this.2
  refine ⟨hs, ?_⟩
  unfold AVM.step; rw [hget, ← h_uget]; exact hmatch

/-! ## 6. Main Refinement Theorem (`vm_refines`) & Entry Init Helper -/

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
    | trap => rw [hstep] at hrun; cases hrun
    | done rsA mA =>
      rw [hstep] at hrun; cases hrun
      obtain ⟨hs_step, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hstep]; intro h; cases h)
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs_step with
      | next _ => rw [hvm] at hmatch; cases hmatch
      | done rs' mem' =>
        rw [hvm] at hmatch
        have hhalts : VM.SafeHalts P c := ⟨0, .zero hs_step ⟨rs', mem', hvm⟩⟩
        refine ⟨hhalts, ?_⟩; dsimp only
        have hres : VM.stepSafe P ⟨c.pc, c.hi, c.mem, c.stk, c.retCount⟩ hhalts.safeStep =
            .done rs' mem' := hvm
        rw [VM.runSafe_eq_slow, VM.runSafeSlow]; split
        · next rs1 mem1 heq => cases heq.symm.trans hres; exact hmatch
        · next pc1 hi1 mem1 stk1 rc1 heq => cases heq.symm.trans hres
    | next a' =>
      rw [hstep] at hrun
      obtain ⟨hs_step, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hstep]; intro h; cases h)
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs_step with
      | done _ _ => rw [hvm] at hmatch; cases hmatch
      | next c' =>
        rw [hvm] at hmatch
        obtain ⟨hhalts', hres'⟩ := ih hmatch hrun
        obtain ⟨m_steps, hm⟩ := hhalts'
        have hhalts : VM.SafeHalts P c :=
          ⟨m_steps + 1, .succ hs_step fun s' hs' => by
            cases hs'.symm.trans hvm; exact hm⟩
        refine ⟨hhalts, ?_⟩; dsimp only
        have hres : VM.stepSafe P ⟨c.pc, c.hi, c.mem, c.stk, c.retCount⟩ hhalts.safeStep =
            .next c' := hvm
        rw [VM.runSafe_eq_slow, VM.runSafeSlow]; split
        · next rs1 mem1 heq => cases heq.symm.trans hres
        · next pc1 hi1 mem1 stk1 rc1 heq =>
          cases heq.symm.trans hres; rw [← VM.runSafe_eq_slow (lo := ())]; exact hres'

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

/-! ## 7. Concrete Entry Initialization Helper (for Tests & Entry Bridge) -/

@[expose] public def writeArgListAux (hi : ByteArray) (numSlots i : UInt16)
    (hhi : numSlots.toNat * 8 ≤ hi.size) (hsz : hi.size < USize.size) :
    List UInt64 → ByteArray
  | [] => hi
  | v :: vs =>
    if hlt : i.toNat < numSlots.toNat then
      have hslot : Frame.SlotOk hi i := by unfold Frame.SlotOk; omega
      let hi' := Frame.set hi i v hslot hsz
      writeArgListAux hi' numSlots (i + 1)
        ((Frame.set_size hi i v hslot hsz).symm ▸ hhi)
        ((Frame.set_size hi i v hslot hsz) ▸ hsz) vs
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
    rw [dite_eq_left hlt]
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
  refine ⟨hclosed, (VM.u32_toUSize_toNat fn.entry).symm, hmem, href, rfl,
    ⟨fn, hfn_mem, hfr, le_refl _, Nat.lt_add_of_pos_right hlen, rfl⟩, trivial⟩

end LeanQbe.T.FastInterp
