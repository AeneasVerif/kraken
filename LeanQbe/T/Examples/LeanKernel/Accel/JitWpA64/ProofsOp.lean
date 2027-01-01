/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.StepRules
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.ProofsOpArith

/-!
# Mode-V Zero-SFI, Zero-Fuel AArch64 Single-Step Simulation (`JitWpA64.ProofsOp`)

Proves the unified single-step theorem `sim_wp_step` for ALL 30 `LQB0` opcodes (`0..29`) directly
against `InterpSpec.stepMod0` (zero `sfiWrap`, zero `GuardInv`, zero fuel prefix, zero-step
erasure for `sfiCheckMem` & `sfiCheckDepth`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64
open Kraken.AArch64

public section

/-! ## 1. Shared Virtual-Register Load & Destination-Store Helpers -/

theorem wp_ev_step1_bind {ctx : WpCtx} {ms ms' : MachineState} {P : MachineState → Prop}
    (hstep : byteStep1 ctx.img ctx.baseAddr ms (· = ms'))
    (hrest : ∀ ms1, ms1 = ms' → Eventually (byteStep1 ctx.img ctx.baseAddr) P ms1) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms :=
  .step ms (· = ms') hstep hrest

theorem wp_step_load_vreg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rt : XReg}
    {r : Nat} {st : ExecState} {fw : List (BitVec 64)} {ms : MachineState}
    (hrLt : r < 256)
    (hget : (lowerWpMod ctx.m)[k]? = some (iLdr64 rt (.reg .X22) (slotOff r)))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hx22 : ms.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length)))
    (hfwR : fw[jitWpFrameWords * st.frames.length + r]? =
      some (BitVec.ofNat 64 (nthNat st.regs r)))
    (hmem : WpMemInv ctx st.mem fw ms.data.dmem) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.setXReg rt (BitVec.ofNat 64 (nthNat st.regs r)) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  let slot := jitWpFrameWords * st.frames.length + r
  have hslotLt : slot < fw.length := (List.getElem?_eq_some_iff.mp hfwR).1
  have hslotVal : fw[slot] = BitVec.ofNat 64 (nthNat st.regs r) :=
    (List.getElem?_eq_some_iff.mp hfwR).2
  obtain ⟨z, hz, hbv⟩ := wpMemInv_load_frame hmem hslotLt
  have haddr : (ms.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 (slotOff r) =
      ctx.frameBase + BitVec.ofNat 64 (8 * slot) := by
    change ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (slotOff r) = _
    rw [hx22, UInt64.toBitVec_ofBitVec, wpSlotOff_eq hrLt]
    exact wpFrameSlot_addr ctx.frameBase st.frames.length r
  have hstep := wp_step_ldr64_reg hctx hget hpc (by rw [haddr]; exact hz)
  rw [hbv, hslotVal] at hstep
  exact hstep

theorem wp_sim_store_dst {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rt : XReg}
    {st : ExecState} {fn : FlatFn0} {dst newVal : Nat} {fw : List (BitVec 64)} {curLr : BitVec 64}
    {ms : MachineState}
    (hfn : getFn? ctx.m.fns st.fnIdx = some fn)
    (hrl : st.regs.length = fn.numRegs)
    (hnr : fn.numRegs ≤ maxRegs)
    (hdst : dst < fn.numRegs)
    (hget : (lowerWpMod ctx.m)[k]? = some (iStr64 (.reg rt) (.reg .X22) (slotOff dst)))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hnextPc : wpInstrStartIdx ctx.m st.fnIdx (st.pc + 1) = k + 1)
    (hmemLen : st.mem.length = ctx.arenaLen)
    (hdepth : st.frames.length + st.remDepth = ctx.m.maxDepth)
    (hrt : ms.data.regs.getXReg rt = UInt64.ofBitVec (BitVec.ofNat 64 newVal))
    (hx19 : ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase)
    (hx22 : ms.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length)))
    (hsp : ms.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound))
    (hu : ∀ r ∈ wpUntouchedRegs, ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r)
    (hfwLen : fw.length = jitWpFrameBufWords ctx.m.maxDepth)
    (hfwRegs : ∀ r < st.regs.length,
      fw[jitWpFrameWords * st.frames.length + r]? = some (BitVec.ofNat 64 (nthNat st.regs r)))
    (hfwLr : fw[jitWpFrameWords * st.frames.length + jitWpFrameLrSlot]? = some curLr)
    (hcs : WpCallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length curLr)
    (hmem : WpMemInv ctx st.mem fw ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx { st with pc := st.pc + 1, regs := setNat st.regs dst newVal }) ms := by
  have hdst256 : dst < 256 := by dsimp only [maxRegs] at hnr; omega
  let slot := jitWpFrameWords * st.frames.length + dst
  have hslotLt : slot < fw.length := by
    rw [hfwLen]; unfold jitWpFrameBufWords
    dsimp only [slot, jitWpFrameWords, jitFrameWords, maxRegs] at *
    have := Nat.mul_le_mul_left 256 (show st.frames.length ≤ ctx.m.maxDepth by omega)
    omega
  obtain ⟨⟨z, hz⟩, hmem'⟩ := wpMemInv_store_frame (idx := slot)
    (BitVec.ofNat 64 newVal) hmem hslotLt
  have haddr : (ms.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 (slotOff dst) =
      ctx.frameBase + BitVec.ofNat 64 (8 * slot) := by
    change ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (slotOff dst) = _
    rw [hx22, UInt64.toBitVec_ofBitVec, wpSlotOff_eq hdst256]
    exact wpFrameSlot_addr ctx.frameBase st.frames.length dst
  have hstep := wp_step_str64_reg hctx hget hpc (by rw [haddr]; exact hz)
  refine wp_ev_step1 hstep (.done _ ?_)
  have hvRt : ms.data.regs.getRegOrZr64 (.reg rt) = BitVec.ofNat 64 newVal := by
    change (ms.data.regs.getXReg rt).toBitVec = _; rw [hrt, UInt64.toBitVec_ofBitVec]
  have hmem'' : WpMemInv ctx st.mem (fw.set slot (BitVec.ofNat 64 newVal))
      (Mem.storeInt ms.data.dmem
        ((ms.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 (slotOff dst)) 8
        (ms.data.regs.getRegOrZr64 (.reg rt)).toInt) := by
    rw [haddr, hvRt]; exact hmem'
  refine ⟨⟨fn, hfn, by rw [setNat_length]; exact hrl, hnr⟩, by simp [hnextPc], hmemLen, hx19,
    hx22, hsp, hu, hdepth, fw.set slot (BitVec.ofNat 64 newVal), curLr,
    by rw [List.length_set]; exact hfwLen, ?_, ?_, ?_, hmem''⟩
  · intro r hr
    rw [setNat_length] at hr
    by_cases heq : r = dst
    · subst heq; rw [List.getElem?_set_self hslotLt, nthNat_setNat_eq st.regs r newVal (by omega)]
    · rw [List.getElem?_set_ne (by dsimp only [slot]; omega),
        nthNat_setNat_ne st.regs dst r newVal (Ne.symm heq)]
      exact hfwRegs r hr
  · rw [List.getElem?_set_ne (by
      dsimp only [slot, jitWpFrameLrSlot, jitFrameLrSlot, maxRegs] at *; omega)]
    exact hfwLr
  · exact hcs.mono_hi (fun i hi => List.getElem?_set_ne (by dsimp only [slot]; omega))

/-! ## 2. Arithmetic, Memory, Control-Flow, & Call/Ret Simulation -/

private theorem wp_sim_binOp_prefix {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState}
    {src1 src2 : Nat} {fw : List (BitVec 64)} {ms : MachineState} {P : MachineState → Prop}
    (hinv : WpStateInv ctx st ms)
    (hs1 : src1 < 256) (hs2 : src2 < 256)
    (hg0 : (lowerWpMod ctx.m)[wpInstrStartIdx ctx.m st.fnIdx st.pc + 0]? =
      some (iLdr64 .X9 (.reg .X22) (slotOff src1)))
    (hg1 : (lowerWpMod ctx.m)[wpInstrStartIdx ctx.m st.fnIdx st.pc + 1]? =
      some (iLdr64 .X10 (.reg .X22) (slotOff src2)))
    (hfw1 : fw[jitWpFrameWords * st.frames.length + src1]? =
      some (BitVec.ofNat 64 (nthNat st.regs src1)))
    (hfw2 : fw[jitWpFrameWords * st.frames.length + src2]? =
      some (BitVec.ofNat 64 (nthNat st.regs src2)))
    (hmem : WpMemInv ctx st.mem fw ms.data.dmem)
    (hcont : ∀ ms2 : MachineState,
      ms2.pc = ctx.baseAddr + Int64.ofNat (4 * (wpInstrStartIdx ctx.m st.fnIdx st.pc + 2)) →
      ms2.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src1)) →
      ms2.data.regs.X10 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src2)) →
      ms2.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
      ms2.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length)) →
      ms2.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) →
      (∀ r ∈ wpUntouchedRegs, ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
      WpMemInv ctx st.mem fw ms2.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr) P ms2) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
  refine wp_ev_step1_bind (wp_step_load_vreg hctx hs1 (by simpa using hg0) hinv.pc_eq hinv.x22
    hfw1 hmem) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc =
      ctx.baseAddr + Int64.ofNat (4 * (wpInstrStartIdx ctx.m st.fnIdx st.pc + 1)) := by
    rw [hms1]
  have hx9_1 : ms1.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src1)) := by
    rw [hms1]; rfl
  have hx19_1 : ms1.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms1]; exact hinv.x19
  have hx22_1 : ms1.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length)) := by
    rw [hms1]; exact hinv.x22
  have hsp1 : ms1.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by rw [hms1]; exact hinv.sp
  have hu1 : ∀ r ∈ wpUntouchedRegs, ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms1]; exact untouched_setXReg hinv.callee_untouched (by simp)
  have hmem1 : WpMemInv ctx st.mem fw ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  refine wp_ev_step1_bind (wp_step_load_vreg hctx hs2 hg1 hpc1 hx22_1 hfw2 hmem1) fun ms2 hms2 => ?_
  exact hcont ms2 (by rw [hms2]) (by rw [hms2]; exact hx9_1) (by rw [hms2]; rfl)
    (by rw [hms2]; exact hx19_1) (by rw [hms2]; exact hx22_1) (by rw [hms2]; exact hsp1)
    (by rw [hms2]; exact untouched_setXReg hu1 (by simp)) (by rw [hms2]; exact hmem1)

private theorem nat_ble_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) h

private theorem opKind_binOp_range {op : Nat} (hk : opKind op = .binOp) : 3 ≤ op ∧ op ≤ 16 := by
  unfold opKind at hk
  by_cases h2 : op ≤ 2
  · rw [Nat.ble_eq.mpr h2] at hk
    rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;> cases hk
  · rw [nat_ble_false h2] at hk
    by_cases h16 : op ≤ 16
    · omega
    · rw [nat_ble_false h16] at hk
      by_cases h19 : op ≤ 19
      · rw [Nat.ble_eq.mpr h19] at hk; cases hk
      · rw [nat_ble_false h19] at hk
        by_cases h22 : op ≤ 22
        · rw [Nat.ble_eq.mpr h22] at hk; cases hk
        · rw [nat_ble_false h22] at hk
          generalize op - 23 = k at hk
          rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;> cases hk

private theorem opKind_load_cases {op : Nat} (hk : opKind op = .load) :
    op = opLoad8 ∨ op = opLoad32 ∨ op = opLoad64 := by
  unfold opKind at hk; unfold opLoad8 opLoad32 opLoad64
  by_cases h2 : op ≤ 2
  · rw [Nat.ble_eq.mpr h2] at hk
    rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;> cases hk
  · rw [nat_ble_false h2] at hk
    by_cases h16 : op ≤ 16
    · rw [Nat.ble_eq.mpr h16] at hk; cases hk
    · rw [nat_ble_false h16] at hk
      by_cases h19 : op ≤ 19
      · omega
      · rw [nat_ble_false h19] at hk
        by_cases h22 : op ≤ 22
        · rw [Nat.ble_eq.mpr h22] at hk; cases hk
        · rw [nat_ble_false h22] at hk
          generalize op - 23 = k at hk
          rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;> cases hk

private theorem opKind_store_cases {op : Nat} (hk : opKind op = .store) :
    op = opStore8 ∨ op = opStore32 ∨ op = opStore64 := by
  unfold opKind at hk; unfold opStore8 opStore32 opStore64
  by_cases h2 : op ≤ 2
  · rw [Nat.ble_eq.mpr h2] at hk
    rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;> cases hk
  · rw [nat_ble_false h2] at hk
    by_cases h16 : op ≤ 16
    · rw [Nat.ble_eq.mpr h16] at hk; cases hk
    · rw [nat_ble_false h16] at hk
      by_cases h19 : op ≤ 19
      · rw [Nat.ble_eq.mpr h19] at hk; cases hk
      · rw [nat_ble_false h19] at hk
        by_cases h22 : op ≤ 22
        · omega
        · rw [nat_ble_false h22] at hk
          generalize op - 23 = k at hk
          rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;> cases hk

private theorem sim_wp_binOp {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .binOp)
    (hdst : ins.dst < fn.numRegs) (hs1 : ins.src1 < fn.numRegs) (hs2 : ins.src2 < fn.numRegs) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs ins.dst
            (evalBinOp ins.op (nthNat st.regs ins.src1 % u64Mod)
              (nthNat st.regs ins.src2 % u64Mod)) }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hs1' : ins.src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : ins.src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartIdx ctx.m st.fnIdx st.pc
  have hnext := wpInstrStartIdx_succ hf hi
  have hopRange : 3 ≤ ins.op ∧ ins.op ≤ 16 := opKind_binOp_range hk
  have hg : ∀ j < wpInstrArmLen ins,
      (lowerWpMod ctx.m)[cur + j]? = (lowerWpBinOp ins)[j]? := by
    intro j hj; rw [lowerWpMod_at_instr hf hi hj]; unfold lowerWpInstrAt; rw [hk]
  have hlen4 : ∀ (h : ins.op = 3 ∨ ins.op = 4 ∨ ins.op = 5 ∨ ins.op = 6 ∨
      ins.op = 8 ∨ ins.op = 9 ∨ ins.op = 10 ∨ ins.op = 11 ∨ ins.op = 12 ∨ ins.op = 13),
      wpInstrArmLen ins = 4 := by
    intro h; unfold wpInstrArmLen; rw [hk]; dsimp only
    rcases h with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  have hlen5 : ∀ (h : ins.op = 7 ∨ ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16),
      wpInstrArmLen ins = 5 := by
    intro h; unfold wpInstrArmLen; rw [hk]; dsimp only
    rcases h with h | h | h | h <;> rw [h] <;> rfl
  let a := nthNat st.regs ins.src1
  let b := nthNat st.regs ins.src2
  let res := evalBinOp ins.op (a % u64Mod) (b % u64Mod)
  have hge4 : 4 ≤ wpInstrArmLen ins := by
    unfold wpInstrArmLen; rw [hk]; dsimp only; split <;> omega
  have hg0 : (lowerWpMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (slotOff ins.src1)) := by
    rw [hg 0 (by omega)]; unfold lowerWpBinOp
    rcases (by omega : ins.op = 3 ∨ ins.op = 4 ∨ ins.op = 5 ∨ ins.op = 6 ∨ ins.op = 7 ∨
      ins.op = 8 ∨ ins.op = 9 ∨ ins.op = 10 ∨ ins.op = 11 ∨ ins.op = 12 ∨ ins.op = 13 ∨
      ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  have hg1 : (lowerWpMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (slotOff ins.src2)) := by
    rw [hg 1 (by omega)]; unfold lowerWpBinOp
    rcases (by omega : ins.op = 3 ∨ ins.op = 4 ∨ ins.op = 5 ∨ ins.op = 6 ∨ ins.op = 7 ∨
      ins.op = 8 ∨ ins.op = 9 ∨ ins.op = 10 ∨ ins.op = 11 ∨ ins.op = 12 ∨ ins.op = 13 ∨
      ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  refine wp_sim_binOp_prefix hctx hinv hs1' hs2' hg0 hg1
    (hfwRegs ins.src1 (by omega)) (hfwRegs ins.src2 (by omega)) hmem
    fun ms2 hpc2 hx9 hx10 hx19 hx22 hsp hu2 hmem2 => ?_
  have hfinish4 : ∀ {alu : Instr} {bv : BitVec 64},
      wpInstrArmLen ins = 4 →
      (lowerWpMod ctx.m)[cur + 2]? = some alu →
      (lowerWpMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) →
      byteStep1 ctx.img ctx.baseAddr ms2 (· = {
        data := { ms2.data with regs := ms2.data.regs.setXReg .X9 bv }
        pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) }) →
      bv = BitVec.ofNat 64 res →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (WpStateInv ctx { st with pc := st.pc + 1, regs := setNat st.regs ins.dst res }) ms2 := by
    intro alu bv hl4 _ hst3 halu hbv
    refine wp_ev_step1 halu ?_
    exact wp_sim_store_dst hctx hf hrl hnr hdst hst3 rfl (by rw [hnext, hl4]) hinv.mem_len
      hinv.depth_eq (by change UInt64.ofBitVec bv = _; rw [hbv]) hx19 hx22 hsp
      (untouched_setXReg hu2 (by simp)) hfwLen hfwRegs hfwLr hcs hmem2
  have hcmp5 : ∀ {invCond : CondCode},
      wpInstrArmLen ins = 5 →
      (lowerWpMod ctx.m)[cur + 2]? = some (iSubsReg .XZR .X9 .X10) →
      (lowerWpMod ctx.m)[cur + 3]? = some (iCset .X9 invCond) →
      (lowerWpMod ctx.m)[cur + 4]? = some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) →
      (if invCond.interp (StatusFlags.subs (BitVec.ofNat 64 a - BitVec.ofNat 64 b)
          (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) then 0#64 else 0#64 + 1#64) =
        BitVec.ofNat 64 res →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (WpStateInv ctx { st with pc := st.pc + 1, regs := setNat st.regs ins.dst res }) ms2 := by
    intro invCond hl5 hg2 hg3 hg4 hbv
    refine wp_ev_step1 (wp_step_subsReg hctx hg2 hpc2) ?_
    refine wp_ev_step1 (wp_step_cset hctx hg3 rfl) ?_
    have hx9c : UInt64.ofBitVec
        (if invCond.interp (StatusFlags.subs
            ((ms2.data.regs.getXReg .X9).toBitVec - (ms2.data.regs.getXReg .X10).toBitVec)
            (ms2.data.regs.getXReg .X9).toBitVec (ms2.data.regs.getXReg .X10).toBitVec)
         then 0#64 else 0#64 + 1#64) = UInt64.ofBitVec (BitVec.ofNat 64 res) := by
      change UInt64.ofBitVec (if invCond.interp (StatusFlags.subs
          (ms2.data.regs.X9.toBitVec - ms2.data.regs.X10.toBitVec)
          ms2.data.regs.X9.toBitVec ms2.data.regs.X10.toBitVec) then 0#64 else 0#64 + 1#64) = _
      rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, hbv]
    exact wp_sim_store_dst hctx hf hrl hnr hdst hg4 rfl (by rw [hnext, hl5]) hinv.mem_len
      hinv.depth_eq hx9c hx19 hx22 hsp (untouched_setXReg hu2 (by simp))
      hfwLen hfwRegs hfwLr hcs hmem2
  have hcases : ins.op = 3 ∨ ins.op = 4 ∨ ins.op = 5 ∨ ins.op = 6 ∨ ins.op = 7 ∨
      ins.op = 8 ∨ ins.op = 9 ∨ ins.op = 10 ∨ ins.op = 11 ∨ ins.op = 12 ∨ ins.op = 13 ∨
      ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hl := hlen4 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iAddReg .X9 .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    refine hfinish4 hl hg2 hg3 (wp_step_addReg hctx hg2 hpc2) ?_
    change ms2.data.regs.X9.toBitVec + ms2.data.regs.X10.toBitVec = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    simpa [res, evalBinOp, h] using bv64_add_eq a b
  · have hl := hlen4 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iSubReg .X9 .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    refine hfinish4 hl hg2 hg3 (wp_step_subReg hctx hg2 hpc2) ?_
    change ms2.data.regs.X9.toBitVec - ms2.data.regs.X10.toBitVec = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    simpa [res, evalBinOp, h] using bv64_sub_eq a b
  · have hl := hlen4 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iMulReg .X9 .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    refine hfinish4 hl hg2 hg3 (wp_step_mulReg hctx hg2 hpc2) ?_
    change ms2.data.regs.X9.toBitVec * ms2.data.regs.X10.toBitVec + 0#64 = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    simpa [res, evalBinOp, h] using bv64_mul_eq a b
  · have hl := hlen4 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iUdivReg .X9 .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    refine hfinish4 hl hg2 hg3 (wp_step_udivReg hctx hg2 hpc2) ?_
    change (if ms2.data.regs.X10.toBitVec == 0#64 then 0#64
      else ms2.data.regs.X9.toBitVec / ms2.data.regs.X10.toBitVec) = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    simpa [res, evalBinOp, h] using bv64_udiv_eq a b
  · -- op 7: umod (5 instrs: UDIV X11, X9, X10; MSUB X9, X11, X10, X9; STR)
    have hl := hlen5 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iUdivReg .X11 .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? = some (iMsubReg .X9 .X11 .X10 .X9) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    have hg4 : (lowerWpMod ctx.m)[cur + 4]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 4 (by omega)]; simp [lowerWpBinOp, h]
    refine wp_ev_step1 (wp_step_udivReg hctx hg2 hpc2) ?_
    refine wp_ev_step1 (wp_step_msubReg hctx hg3 rfl) ?_
    have hx9m : UInt64.ofBitVec
        ((ms2.data.regs.getXReg .X9).toBitVec -
          (if (ms2.data.regs.getXReg .X10).toBitVec == 0#64 then 0#64
           else (ms2.data.regs.getXReg .X9).toBitVec / (ms2.data.regs.getXReg .X10).toBitVec) *
          (ms2.data.regs.getXReg .X10).toBitVec) = UInt64.ofBitVec (BitVec.ofNat 64 res) := by
      change UInt64.ofBitVec (ms2.data.regs.X9.toBitVec -
          (if ms2.data.regs.X10.toBitVec == 0#64 then 0#64
           else ms2.data.regs.X9.toBitVec / ms2.data.regs.X10.toBitVec) *
          ms2.data.regs.X10.toBitVec) = _
      rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
      exact congrArg UInt64.ofBitVec (by simpa [res, evalBinOp, h] using bv64_umod_eq a b)
    exact wp_sim_store_dst hctx hf hrl hnr hdst hg4 rfl (by rw [hnext, hl]) hinv.mem_len
      hinv.depth_eq hx9m hx19 hx22 hsp
      (untouched_setXReg (untouched_setXReg hu2 (by simp)) (by simp))
      hfwLen hfwRegs hfwLr hcs hmem2
  · have hl := hlen4 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iAndReg .X9 .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    refine hfinish4 hl hg2 hg3 (wp_step_andReg hctx hg2 hpc2) ?_
    change ms2.data.regs.X9.toBitVec &&& ms2.data.regs.X10.toBitVec = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    simpa [res, evalBinOp, h] using bv64_land_eq a b
  · have hl := hlen4 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iOrrReg .X9 .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    refine hfinish4 hl hg2 hg3 (wp_step_orrReg hctx hg2 hpc2) ?_
    change ms2.data.regs.X9.toBitVec ||| ms2.data.regs.X10.toBitVec = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    simpa [res, evalBinOp, h] using bv64_lor_eq a b
  · have hl := hlen4 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iEorReg .X9 .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    refine hfinish4 hl hg2 hg3 (wp_step_eorReg hctx hg2 hpc2) ?_
    change ms2.data.regs.X9.toBitVec ^^^ ms2.data.regs.X10.toBitVec = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    simpa [res, evalBinOp, h] using bv64_xor_eq a b
  · have hl := hlen4 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iLslvReg .X9 .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    refine hfinish4 hl hg2 hg3 (wp_step_lslvReg hctx hg2 hpc2) ?_
    change ms2.data.regs.X9.toBitVec <<< (ms2.data.regs.X10.toBitVec.toNat % 64) = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    simpa [res, evalBinOp, h] using bv64_shl_eq a b
  · have hl := hlen4 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iLsrvReg .X9 .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    refine hfinish4 hl hg2 hg3 (wp_step_lsrvReg hctx hg2 hpc2) ?_
    change ms2.data.regs.X9.toBitVec.ushiftRight (ms2.data.regs.X10.toBitVec.toNat % 64) = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    simpa [res, evalBinOp, h] using bv64_lshr_eq a b
  · have hl := hlen4 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iAsrvReg .X9 .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    refine hfinish4 hl hg2 hg3 (wp_step_asrvReg hctx hg2 hpc2) ?_
    change ms2.data.regs.X9.toBitVec.sshiftRight (ms2.data.regs.X10.toBitVec.toNat % 64) = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    simpa [res, evalBinOp, h] using bv64_ashr_eq a b
  · have hl := hlen5 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iSubsReg .XZR .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? = some (iCset .X9 .NE) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    have hg4 : (lowerWpMod ctx.m)[cur + 4]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 4 (by omega)]; simp [lowerWpBinOp, h]
    exact hcmp5 (invCond := .NE) hl hg2 hg3 hg4
      (by simpa [res, evalBinOp, h, Nat.mod_mod] using bv64_subs_ceq_eq a b)
  · have hl := hlen5 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iSubsReg .XZR .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? = some (iCset .X9 .CS) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    have hg4 : (lowerWpMod ctx.m)[cur + 4]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 4 (by omega)]; simp [lowerWpBinOp, h]
    exact hcmp5 (invCond := .CS) hl hg2 hg3 hg4
      (by simpa [res, evalBinOp, h, Nat.mod_mod] using bv64_subs_cult_eq a b)
  · have hl := hlen5 (by omega)
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iSubsReg .XZR .X9 .X10) := by
      rw [hg 2 (by omega)]; simp [lowerWpBinOp, h]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? = some (iCset .X9 .GE) := by
      rw [hg 3 (by omega)]; simp [lowerWpBinOp, h]
    have hg4 : (lowerWpMod ctx.m)[cur + 4]? =
        some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
      rw [hg 4 (by omega)]; simp [lowerWpBinOp, h]
    exact hcmp5 (invCond := .GE) hl hg2 hg3 hg4
      (by dsimp only [res, evalBinOp]; rw [h]; exact bv64_subs_cslt_eq a b)

private theorem sim_wp_load {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .load)
    (hdst : ins.dst < fn.numRegs) (hs1 : ins.src1 < fn.numRegs)
    (hinB : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op) = true) :
    let addr := nthNat st.regs ins.src1 % u64Mod
    let w := memOpWidth ins.op
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with pc := st.pc + 1, regs := setNat st.regs ins.dst (loadLE st.mem addr w) }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hs1' : ins.src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartIdx ctx.m st.fnIdx st.pc
  have hnext := wpInstrStartIdx_succ hf hi
  have hlen4 : wpInstrArmLen ins = 4 := by unfold wpInstrArmLen; rw [hk]
  let addr := nthNat st.regs ins.src1 % u64Mod
  let w := memOpWidth ins.op
  have hbd : addr + w ≤ st.mem.length := by
    unfold inBounds at hinB; simp only [Bool.and_eq_true, Nat.ble_eq] at hinB; omega
  have hg0 : (lowerWpMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (slotOff ins.src1)) := by
    rw [lowerWpMod_at_instr hf hi (by omega)]; simp [lowerWpInstrAt, hk]
  have hg1 : (lowerWpMod ctx.m)[cur + 1]? = some (iAddReg .X9 .X19 .X9) := by
    rw [lowerWpMod_at_instr hf hi (by omega)]; simp [lowerWpInstrAt, hk]
  have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
      some (iStr64 (.reg .X10) (.reg .X22) (slotOff ins.dst)) := by
    rw [lowerWpMod_at_instr hf hi (by omega)]; simp [lowerWpInstrAt, hk]
  refine wp_ev_step1_bind (wp_step_load_vreg hctx hs1' (by simpa using hg0) hinv.pc_eq hinv.x22
    (hfwRegs ins.src1 (by omega)) hmem) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 1)) := by rw [hms1]
  have hx9_1 : ms1.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 addr) := by
    rw [hms1]; exact congrArg UInt64.ofBitVec (bv64_ofNat_mod_u64 _).symm
  have hx19_1 : ms1.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms1]; exact hinv.x19
  have hx22_1 : ms1.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length)) := by
    rw [hms1]; exact hinv.x22
  have hsp1 : ms1.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by rw [hms1]; exact hinv.sp
  have hu1 : ∀ r ∈ wpUntouchedRegs, ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms1]; exact untouched_setXReg hinv.callee_untouched (by simp)
  have hmem1 : WpMemInv ctx st.mem fw ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  refine wp_ev_step1_bind (wp_step_addReg hctx hg1 hpc1) fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 2)) := by rw [hms2]
  have hx9_2 : (ms2.data.regs.getXReg .X9).toBitVec + BitVec.ofNat 64 0 =
      ctx.arenaBase + BitVec.ofNat 64 addr := by
    rw [hms2]; change (ms1.data.regs.X19.toBitVec + ms1.data.regs.X9.toBitVec) + 0#64 = _
    rw [hx19_1, hx9_1, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
  have hx19_2 : ms2.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms2]; exact hx19_1
  have hx22_2 : ms2.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length)) := by
    rw [hms2]; exact hx22_1
  have hsp2 : ms2.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by rw [hms2]; exact hsp1
  have hu2 : ∀ r ∈ wpUntouchedRegs, ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms2]; exact untouched_setXReg hu1 (by simp)
  have hmem2 : WpMemInv ctx st.mem fw ms2.data.dmem := by rw [hms2]; exact hmem1
  clear hms2
  have hld := wpMemInv_load_arena hctx hmem2 hinv.mem_len hbd
  rcases opKind_load_cases hk with hop | hop | hop
  · have hw1 : w = 1 := by simp [w, memOpWidth, hop, opLoad8]
    rw [hw1] at hld
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iLdrb .X10 (.reg .X9) 0) := by
      rw [lowerWpMod_at_instr hf hi (by rw [hlen4]; omega)]; unfold lowerWpInstrAt; rw [hk]
      simp [hop]
    refine wp_ev_step1 (wp_step_ldrb_reg hctx hg2 hpc2 (by rw [hx9_2]; exact hld)) ?_
    have hval :
        (BitVec.ofInt 8 (Int.ofBytes (((memToBytes st.mem).drop addr).take 1))).zeroExtend 64 =
        BitVec.ofNat 64 (loadLE st.mem addr w) := by
      rw [hw1]; exact bv_ofBytes_memToBytes_eq_loadLE (w := 1) (by decide) (by omega)
    exact wp_sim_store_dst hctx hf hrl hnr hdst hg3 rfl (by rw [hnext, hlen4]) hinv.mem_len
      hinv.depth_eq (by change UInt64.ofBitVec _ = _; rw [hval]) hx19_2 hx22_2 hsp2
      (untouched_setXReg hu2 (by simp)) hfwLen hfwRegs hfwLr hcs hmem2
  · have hw4 : w = 4 := by simp [w, memOpWidth, hop, opLoad32]
    rw [hw4] at hld
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iLdr32 .X10 (.reg .X9) 0) := by
      rw [lowerWpMod_at_instr hf hi (by rw [hlen4]; omega)]; unfold lowerWpInstrAt; rw [hk]
      simp [hop, opLoad32, opLoad8]
    refine wp_ev_step1 (wp_step_ldr32_reg hctx hg2 hpc2 (by rw [hx9_2]; exact hld)) ?_
    have hval :
        (BitVec.ofInt 32 (Int.ofBytes (((memToBytes st.mem).drop addr).take 4))).zeroExtend 64 =
        BitVec.ofNat 64 (loadLE st.mem addr w) := by
      rw [hw4]; exact bv_ofBytes_memToBytes_eq_loadLE (w := 4) (by decide) (by omega)
    exact wp_sim_store_dst hctx hf hrl hnr hdst hg3 rfl (by rw [hnext, hlen4]) hinv.mem_len
      hinv.depth_eq (by change UInt64.ofBitVec _ = _; rw [hval]) hx19_2 hx22_2 hsp2
      (untouched_setXReg hu2 (by simp)) hfwLen hfwRegs hfwLr hcs hmem2
  · have hw8 : w = 8 := by simp [w, memOpWidth, hop, opLoad64]
    rw [hw8] at hld
    have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iLdr64 .X10 (.reg .X9) 0) := by
      rw [lowerWpMod_at_instr hf hi (by rw [hlen4]; omega)]; unfold lowerWpInstrAt; rw [hk]
      simp [hop, opLoad64, opLoad32, opLoad8]
    refine wp_ev_step1 (wp_step_ldr64_reg hctx hg2 hpc2 (by rw [hx9_2]; exact hld)) ?_
    have hval : BitVec.ofInt 64 (Int.ofBytes (((memToBytes st.mem).drop addr).take 8)) =
        BitVec.ofNat 64 (loadLE st.mem addr w) := by
      rw [hw8]
      simpa using bv_ofBytes_memToBytes_eq_loadLE (w := 8) (by decide) (by omega)
    exact wp_sim_store_dst hctx hf hrl hnr hdst hg3 rfl (by rw [hnext, hlen4]) hinv.mem_len
      hinv.depth_eq (by change UInt64.ofBitVec _ = _; rw [hval]) hx19_2 hx22_2 hsp2
      (untouched_setXReg hu2 (by simp)) hfwLen hfwRegs hfwLr hcs hmem2

private theorem sim_wp_store {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .store)
    (hs1 : ins.src1 < fn.numRegs) (hs2 : ins.src2 < fn.numRegs)
    (hinB : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op) = true) :
    let addr := nthNat st.regs ins.src1 % u64Mod
    let val := nthNat st.regs ins.src2 % u64Mod
    let w := memOpWidth ins.op
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx { st with pc := st.pc + 1, mem := storeLE st.mem addr val w }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hs1' : ins.src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : ins.src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartIdx ctx.m st.fnIdx st.pc
  have hnext := wpInstrStartIdx_succ hf hi
  have hlen4 : wpInstrArmLen ins = 4 := by unfold wpInstrArmLen; rw [hk]
  let addr := nthNat st.regs ins.src1 % u64Mod
  let val := nthNat st.regs ins.src2 % u64Mod
  let w := memOpWidth ins.op
  have hbd : addr + w ≤ st.mem.length := by
    unfold inBounds at hinB; simp only [Bool.and_eq_true, Nat.ble_eq] at hinB; omega
  have hg0 : (lowerWpMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (slotOff ins.src1)) := by
    rw [lowerWpMod_at_instr hf hi (by omega)]; simp [lowerWpInstrAt, hk]
  have hg1 : (lowerWpMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (slotOff ins.src2)) := by
    rw [lowerWpMod_at_instr hf hi (by omega)]; simp [lowerWpInstrAt, hk]
  have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iAddReg .X9 .X19 .X9) := by
    rw [lowerWpMod_at_instr hf hi (by omega)]; simp [lowerWpInstrAt, hk]
  refine wp_sim_binOp_prefix hctx hinv hs1' hs2' hg0 hg1
    (hfwRegs ins.src1 (by omega)) (hfwRegs ins.src2 (by omega)) hmem
    fun ms2 hpc2 hx9 hx10 hx19 hx22 hsp hu2 hmem2 => ?_
  refine wp_ev_step1_bind (wp_step_addReg hctx hg2 hpc2) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) := by rw [hms3]
  have hx9_3 : (ms3.data.regs.getXReg .X9).toBitVec + BitVec.ofNat 64 0 =
      ctx.arenaBase + BitVec.ofNat 64 addr := by
    rw [hms3]; change (ms2.data.regs.X19.toBitVec + ms2.data.regs.X9.toBitVec) + 0#64 = _
    rw [hx19, hx9, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, BitVec.add_zero,
      ← bv64_ofNat_mod_u64]
  have hx10_3 : ms3.data.regs.X10 = UInt64.ofBitVec (BitVec.ofNat 64 val) := by
    rw [hms3]; change ms2.data.regs.X10 = _
    rw [hx10]; exact congrArg UInt64.ofBitVec (bv64_ofNat_mod_u64 _).symm
  have hx19_3 : ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms3]; exact hx19
  have hx22_3 : ms3.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length)) := by
    rw [hms3]; exact hx22
  have hsp3 : ms3.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by rw [hms3]; exact hsp
  have hu3 : ∀ r ∈ wpUntouchedRegs, ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms3]; exact untouched_setXReg hu2 (by simp)
  have hmem3 : WpMemInv ctx st.mem fw ms3.data.dmem := by rw [hms3]; exact hmem2
  clear hms3
  rcases opKind_store_cases hk with hop | hop | hop
  · have hw1 : w = 1 := by simp [w, memOpWidth, hop, opStore8]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? = some (iStrb .X10 (.reg .X9) 0) := by
      rw [lowerWpMod_at_instr hf hi (by rw [hlen4]; omega)]; unfold lowerWpInstrAt; rw [hk]
      simp [hop]
    have htb : Int.toBytes 1 (((ms3.data.regs.getXReg .X10).toBitVec.take 32).take 8).toInt =
        Int.toBytes 1 (val : Int) := by
      change Int.toBytes 1 ((ms3.data.regs.X10.toBitVec.take 32).take 8).toInt = _
      rw [hx10_3, UInt64.toBitVec_ofBitVec, toBytes1_take8]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : val < 2 ^ 64)]
    obtain ⟨⟨z, hz⟩, hstMem⟩ := wpMemInv_store_arena hctx hmem3 hinv.mem_len (hw1 ▸ hbd) htb
    refine wp_ev_step1 (wp_step_strb_reg hctx hg3 hpc3 (by rw [hx9_3]; exact hz)) (.done _ ?_)
    exact ⟨⟨fn, hf, hrl, hnr⟩, by dsimp only; rw [hnext, hlen4],
      by rw [storeLE_length, hinv.mem_len],
      hx19_3, hx22_3, hsp3, hu3, hinv.depth_eq, fw, curLr, hfwLen, hfwRegs, hfwLr, hcs,
      by dsimp only; rw [hx9_3, show memOpWidth ins.op = 1 from hw1]; exact hstMem⟩
  · have hw4 : w = 4 := by simp [w, memOpWidth, hop, opStore32]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? = some (iStr32 .X10 (.reg .X9) 0) := by
      rw [lowerWpMod_at_instr hf hi (by rw [hlen4]; omega)]; unfold lowerWpInstrAt; rw [hk]
      simp [hop, opStore32, opStore8]
    have htb : Int.toBytes 4 ((ms3.data.regs.getXReg .X10).toBitVec.take 32).toInt =
        Int.toBytes 4 (val : Int) := by
      change Int.toBytes 4 (ms3.data.regs.X10.toBitVec.take 32).toInt = _
      rw [hx10_3, UInt64.toBitVec_ofBitVec, toBytes4_take32]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : val < 2 ^ 64)]
    obtain ⟨⟨z, hz⟩, hstMem⟩ := wpMemInv_store_arena hctx hmem3 hinv.mem_len (hw4 ▸ hbd) htb
    refine wp_ev_step1 (wp_step_str32_reg hctx hg3 hpc3 (by rw [hx9_3]; exact hz)) (.done _ ?_)
    exact ⟨⟨fn, hf, hrl, hnr⟩, by dsimp only; rw [hnext, hlen4],
      by rw [storeLE_length, hinv.mem_len],
      hx19_3, hx22_3, hsp3, hu3, hinv.depth_eq, fw, curLr, hfwLen, hfwRegs, hfwLr, hcs,
      by dsimp only; rw [hx9_3, show memOpWidth ins.op = 4 from hw4]; exact hstMem⟩
  · have hw8 : w = 8 := by simp [w, memOpWidth, hop, opStore64]
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X10) (.reg .X9) 0) := by
      rw [lowerWpMod_at_instr hf hi (by rw [hlen4]; omega)]; unfold lowerWpInstrAt; rw [hk]
      simp [hop, opStore64, opStore32, opStore8]
    have htb : Int.toBytes 8 (ms3.data.regs.getRegOrZr64 (.reg .X10)).toInt =
        Int.toBytes 8 (val : Int) := by
      change Int.toBytes 8 ms3.data.regs.X10.toBitVec.toInt = _
      rw [hx10_3, UInt64.toBitVec_ofBitVec, toBytes_bv_eq_nat (w := 8),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : val < 2 ^ 64)]
    obtain ⟨⟨z, hz⟩, hstMem⟩ := wpMemInv_store_arena hctx hmem3 hinv.mem_len (hw8 ▸ hbd) htb
    refine wp_ev_step1 (wp_step_str64_reg hctx hg3 hpc3 (by rw [hx9_3]; exact hz)) (.done _ ?_)
    exact ⟨⟨fn, hf, hrl, hnr⟩, by dsimp only; rw [hnext, hlen4],
      by rw [storeLE_length, hinv.mem_len],
      hx19_3, hx22_3, hsp3, hu3, hinv.depth_eq, fw, curLr, hfwLen, hfwRegs, hfwLr, hcs,
      by dsimp only; rw [hx9_3, show memOpWidth ins.op = 8 from hw8]; exact hstMem⟩

private theorem sim_wp_copy_args {ctx : WpCtx} (hctx : WpCtxOk ctx)
    {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? ctx.m.fns fnIdx = some fn)
    (hi : getInstr? fn.code pc = some ins)
    (hk : opKind ins.op = .call)
    {d : Nat} (hd : d + 1 ≤ ctx.m.maxDepth)
    {regs mem : List Nat} (hnr : regs.length ≤ maxRegs) :
    ∀ (rem srcIdx dstIdx : Nat) (fw : List (BitVec 64)) (ms : MachineState),
      srcIdx + rem ≤ regs.length →
      dstIdx + rem ≤ maxRegs →
      fw.length = jitWpFrameBufWords ctx.m.maxDepth →
      (∀ r < regs.length, fw[jitWpFrameWords * d + r]? = some (BitVec.ofNat 64 (nthNat regs r))) →
      ms.pc = ctx.baseAddr + Int64.ofNat (4 * (wpInstrStartIdx ctx.m fnIdx pc + 3)) →
      ms.data.regs.X9 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * d + srcIdx))) →
      ms.data.regs.X10 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * (d + 1) + dstIdx))) →
      ms.data.regs.X11 = UInt64.ofNat rem →
      ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
      ms.data.regs.X22 = UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * d)) →
      ms.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) →
      (∀ r ∈ wpUntouchedRegs, ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
      WpMemInv ctx mem fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' => ∃ fw' : List (BitVec 64),
          fw'.length = jitWpFrameBufWords ctx.m.maxDepth ∧
          (∀ j < jitWpFrameWords * (d + 1) + dstIdx, fw'[j]? = fw[j]?) ∧
          (∀ i < rem,
            fw'[jitWpFrameWords * (d + 1) + (dstIdx + i)]? =
              some (BitVec.ofNat 64 (nthNat regs (srcIdx + i)))) ∧
          ms'.pc = ctx.baseAddr + Int64.ofNat (4 * (wpInstrStartIdx ctx.m fnIdx pc + 10)) ∧
          ms'.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase ∧
          ms'.data.regs.X22 =
            UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * d)) ∧
          ms'.data.regs.SP = UInt64.ofBitVec
            (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) ∧
          (∀ r ∈ wpUntouchedRegs, ms'.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) ∧
          WpMemInv ctx mem fw' ms'.data.dmem) ms := by
  intro rem
  induction rem with
  | zero =>
    intro srcIdx dstIdx fw ms _ _ hfwLen _ hpc _ _ hx11 hx19 hx22 hsp hu hmem
    let cur := wpInstrStartIdx ctx.m fnIdx pc
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? = some (iCbz .X11 (relBytes 28)) := by
      rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
    have hstep := wp_step_cbz hctx hg3 hpc (toIdx := cur + 10) (by omega)
    have h0 : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = true := by
      change (ms.data.regs.X11.toBitVec == 0#64) = true; rw [hx11]; rfl
    rw [h0] at hstep; simp only [↓reduceIte] at hstep
    exact wp_ev_step1 hstep (.done _ ⟨fw, hfwLen, fun _ _ => rfl, fun _ hi0 => by omega, rfl,
      hx19, hx22, hsp, hu, hmem⟩)
  | succ rem' ih =>
    intro srcIdx dstIdx fw ms hsrcBd hdstBd hfwLen hfwRegs hpc hx9 hx10 hx11 hx19 hx22 hsp hu hmem
    let cur := wpInstrStartIdx ctx.m fnIdx pc
    have hg3 : (lowerWpMod ctx.m)[cur + 3]? = some (iCbz .X11 (relBytes 28)) := by
      rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
    have hg4 : (lowerWpMod ctx.m)[cur + 4]? = some (iLdr64 .X12 (.reg .X9) 0) := by
      rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
    have hg5 : (lowerWpMod ctx.m)[cur + 5]? = some (iStr64 (.reg .X12) (.reg .X10) 0) := by
      rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
    have hg6 : (lowerWpMod ctx.m)[cur + 6]? = some (iAddImm (.reg .X9) (.reg .X9) 8) := by
      rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
    have hg7 : (lowerWpMod ctx.m)[cur + 7]? = some (iAddImm (.reg .X10) (.reg .X10) 8) := by
      rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
    have hg8 : (lowerWpMod ctx.m)[cur + 8]? = some (iSubImm (.reg .X11) (.reg .X11) 1) := by
      rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
    have hg9 : (lowerWpMod ctx.m)[cur + 9]? = some (iB (relBytes (-24))) := by
      rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
    have hstep3 := wp_step_cbz hctx hg3 hpc (toIdx := cur + 10) (by omega)
    have hnz : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = false := by
      change (ms.data.regs.X11.toBitVec == 0#64) = false; rw [hx11, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h; dsimp only [maxRegs] at hnr
      rw [UInt64.toBitVec_ofNat'] at this; simp only [BitVec.toNat_ofNat] at this; omega
    rw [hnz] at hstep3; simp only [Bool.false_eq_true, ↓reduceIte] at hstep3
    refine wp_ev_step1 hstep3 ?_
    let srcSlot := jitWpFrameWords * d + srcIdx
    have hsrcR := hfwRegs srcIdx (by omega)
    have hsrcLt : srcSlot < fw.length := (List.getElem?_eq_some_iff.mp hsrcR).1
    have hsrcVal : fw[srcSlot] = BitVec.ofNat 64 (nthNat regs srcIdx) :=
      (List.getElem?_eq_some_iff.mp hsrcR).2
    obtain ⟨zSrc, hzSrc, hbvSrc⟩ := wpMemInv_load_frame hmem hsrcLt
    have hsrcAddr : (ms.data.regs.getXReg .X9).toBitVec + BitVec.ofNat 64 0 =
        ctx.frameBase + BitVec.ofNat 64 (8 * srcSlot) := by
      change ms.data.regs.X9.toBitVec + 0#64 = _
      rw [hx9, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
    have hstep4 := wp_step_ldr64_reg hctx hg4
      (ms := { data := ms.data, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 4)) })
      rfl (by rw [hsrcAddr]; exact hzSrc)
    rw [hbvSrc, hsrcVal] at hstep4
    refine wp_ev_step1 hstep4 ?_
    let d1 : MachineData := { ms.data with
      regs := ms.data.regs.setXReg .X12 (BitVec.ofNat 64 (nthNat regs srcIdx)) }
    let dstSlot := jitWpFrameWords * (d + 1) + dstIdx
    have hdstLt : dstSlot < fw.length := by
      rw [hfwLen]; unfold jitWpFrameBufWords
      dsimp only [dstSlot, jitWpFrameWords, jitFrameWords, maxRegs] at *
      have := Nat.mul_le_mul_left 256 hd; omega
    obtain ⟨⟨zDst, hzDst⟩, hmem1⟩ :=
      wpMemInv_store_frame (idx := dstSlot) (BitVec.ofNat 64 (nthNat regs srcIdx)) hmem hdstLt
    have hdstAddr : (d1.regs.getXReg .X10).toBitVec + BitVec.ofNat 64 0 =
        ctx.frameBase + BitVec.ofNat 64 (8 * dstSlot) := by
      change ms.data.regs.X10.toBitVec + 0#64 = _
      rw [hx10, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
    have hstep5 := wp_step_str64_reg hctx hg5
      (ms := { data := d1, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 5)) })
      rfl (by rw [hdstAddr]; exact hzDst)
    refine wp_ev_step1 hstep5 ?_
    let d2 : MachineData := { d1 with
      dmem := Mem.storeInt d1.dmem ((d1.regs.getXReg .X10).toBitVec + BitVec.ofNat 64 0) 8
        (d1.regs.getRegOrZr64 (.reg .X12)).toInt }
    have hmem2 :
        WpMemInv ctx mem (fw.set dstSlot (BitVec.ofNat 64 (nthNat regs srcIdx))) d2.dmem := by
      dsimp only [d2]
      rw [hdstAddr]
      dsimp only [d1, Reg64s.getRegOrZr64, Reg64s.getXReg]
      exact hmem1
    refine wp_ev_step1 (wp_step_addImm hctx hg6
      (ms := { data := d2, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 6)) }) rfl) ?_
    let d3 : MachineData := { d2 with
      regs := d2.regs.setRegOrSp64 (.reg .X9)
        (d2.regs.getRegOrSp64 (.reg .X9) + BitVec.ofNat 64 8) }
    refine wp_ev_step1 (wp_step_addImm hctx hg7
      (ms := { data := d3, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 7)) }) rfl) ?_
    let d4 : MachineData := { d3 with
      regs := d3.regs.setRegOrSp64 (.reg .X10)
        (d3.regs.getRegOrSp64 (.reg .X10) + BitVec.ofNat 64 8) }
    refine wp_ev_step1 (wp_step_subImm hctx hg8
      (ms := { data := d4, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 8)) }) rfl) ?_
    let d5 : MachineData := { d4 with
      regs := d4.regs.setRegOrSp64 (.reg .X11)
        (d4.regs.getRegOrSp64 (.reg .X11) - BitVec.ofNat 64 1) }
    refine wp_ev_step1 (wp_step_b_relBytes hctx hg9
      (ms := { data := d5, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 9)) }) rfl
      (toIdx := cur + 3) (by omega)) ?_
    have hfw1Regs : ∀ r < regs.length,
        (fw.set dstSlot (BitVec.ofNat 64 (nthNat regs srcIdx)))[jitWpFrameWords * d + r]? =
          some (BitVec.ofNat 64 (nthNat regs r)) := by
      intro r hr; rw [List.getElem?_set_ne (by
        dsimp only [dstSlot, jitWpFrameWords, jitFrameWords, maxRegs] at *; omega)]
      exact hfwRegs r hr
    have hx9' : d5.regs.X9 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * d + (srcIdx + 1)))) := by
      change UInt64.ofBitVec (ms.data.regs.X9.toBitVec + BitVec.ofNat 64 8) = _
      rw [hx9, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    have hx10' : d5.regs.X10 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * (d + 1) + (dstIdx + 1)))) := by
      change UInt64.ofBitVec (ms.data.regs.X10.toBitVec + BitVec.ofNat 64 8) = _
      rw [hx10, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    have hx11' : d5.regs.X11 = UInt64.ofNat rem' := by
      change UInt64.ofBitVec (ms.data.regs.X11.toBitVec - BitVec.ofNat 64 1) = UInt64.ofNat rem'
      rw [hx11]; apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat']
      apply BitVec.eq_of_toNat_eq; dsimp only [maxRegs] at hnr
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
      omega
    have hu5 : ∀ r ∈ wpUntouchedRegs, d5.regs.getXReg r = ctx.sEntry.regs.getXReg r :=
      untouched_setXReg (r := .X11) (untouched_setXReg (r := .X10) (untouched_setXReg (r := .X9)
        (untouched_setXReg (r := .X12) hu (by simp)) (by simp)) (by simp)) (by simp)
    have hev := ih (srcIdx + 1) (dstIdx + 1) (fw.set dstSlot (BitVec.ofNat 64 (nthNat regs srcIdx)))
      { data := d5, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) }
      (by omega) (by omega) (by rw [List.length_set]; exact hfwLen) hfw1Regs rfl
      hx9' hx10' hx11' hx19 hx22 hsp hu5 hmem2
    refine eventually_weaken _ _ _ _ (fun ms' h => ?_) hev
    obtain ⟨fw', hlen', hpre', hcopied', hrest⟩ := h
    refine ⟨fw', hlen', ?_, ?_, hrest⟩
    · intro j hj; rw [hpre' j (by omega), List.getElem?_set_ne (by dsimp only [dstSlot]; omega)]
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        exact (hpre' dstSlot (by dsimp only [dstSlot]; omega)).trans (List.getElem?_set_self hdstLt)
      | succ i' =>
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hcopied' i' (by omega)

private theorem sim_wp_call {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState}
    {fn callee : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .call)
    (hdst : ins.dst < fn.numRegs)
    (hcal : getFn? ctx.m.fns ins.imm = some callee)
    (hargsEq : ins.src2 = callee.numArgs)
    (hslice : ins.src1 + ins.src2 ≤ fn.numRegs)
    (hdep : 1 ≤ st.remDepth) :
    let args := sliceRegs st.regs ins.src1 ins.src2
    let cRegs := args ++ List.replicate (callee.numRegs - callee.numArgs) 0
    let fr : Frame := { fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := ins.dst, regs := st.regs }
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { fnIdx := ins.imm, pc := 0, regs := cRegs, mem := st.mem,
          frames := fr :: st.frames, remDepth := st.remDepth - 1 }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have ⟨hcalArgs, hcalNr⟩ := wpHeaderOk_getFn hctx.hdr_ok hcal
  have hs1Lt : ins.src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2Lt : ins.src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hcalIdxLt : ins.imm < ctx.m.fns.length := by
    have aux : ∀ (fns : List FlatFn0) (k : Nat), getFn? fns k = some callee → k < fns.length := by
      intro fns; induction fns with
      | nil => intro _ h; cases h
      | cons _ rest ih =>
        intro k h
        cases k with
        | zero => simp
        | succ j => exact Nat.succ_lt_succ (ih j h)
    exact aux ctx.m.fns ins.imm hcal
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartIdx ctx.m st.fnIdx st.pc
  have hg0 : (lowerWpMod ctx.m)[cur + 0]? =
      some (iAddImm (.reg .X9) (.reg .X22) (slotOff ins.src1)) := by
    rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
  have hg1 : (lowerWpMod ctx.m)[cur + 1]? =
      some (iAddImm (.reg .X10) (.reg .X22) jitWpFrameBytes) := by
    rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
  have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some (iMovz .X11 (ins.src2 % 256) .LSL0) := by
    rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
  have hg10 : (lowerWpMod ctx.m)[cur + 10]? =
      some (iAddImm (.reg .X22) (.reg .X22) jitWpFrameBytes) := by
    rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
  have hg11 : (lowerWpMod ctx.m)[cur + 11]? =
      some (iBl (relDelta (cur + 11) (wpFnStartIdx ctx.m ins.imm))) := by
    rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]
    simp [lowerWpInstrAt, hk, wpCallTarget, hcalIdxLt, cur]
  refine wp_ev_step1_bind (wp_step_addImm hctx (by simpa using hg0) hinv.pc_eq) fun ms1 hms1 => ?_
  refine wp_ev_step1_bind (wp_step_addImm hctx hg1 (by rw [hms1])) fun ms2 hms2 => ?_
  refine wp_ev_step1_bind (wp_step_movz hctx hg2 (by rw [hms2])) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) := by rw [hms3]
  have hx9_3 : ms3.data.regs.X9 = UInt64.ofBitVec (ctx.frameBase +
      BitVec.ofNat 64 (8 * (jitWpFrameWords * st.frames.length + ins.src1))) := by
    rw [hms3, hms2, hms1]
    change UInt64.ofBitVec (ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (slotOff ins.src1)) = _
    rw [hinv.x22, UInt64.toBitVec_ofBitVec, wpSlotOff_eq hs1Lt]
    exact congrArg UInt64.ofBitVec (wpFrameSlot_addr ctx.frameBase st.frames.length ins.src1)
  have hx10_3 : ms3.data.regs.X10 = UInt64.ofBitVec (ctx.frameBase +
      BitVec.ofNat 64 (8 * (jitWpFrameWords * (st.frames.length + 1) + 0))) := by
    rw [hms3, hms2, hms1]
    change UInt64.ofBitVec (ms.data.regs.X22.toBitVec + BitVec.ofNat 64 jitWpFrameBytes) = _
    rw [hinv.x22, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmul : jitWpFrameBytes * st.frames.length + jitWpFrameBytes =
        8 * (jitWpFrameWords * (st.frames.length + 1) + 0) := by
      dsimp only [jitWpFrameBytes, jitFrameBytes, jitWpFrameWords, jitFrameWords]; omega
    rw [hmul]
  have hx11_3 : ms3.data.regs.X11 = UInt64.ofNat ins.src2 := by
    rw [hms3]; change UInt64.ofBitVec _ = UInt64.ofNat ins.src2
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', bv64_ofInt_ofNat_small]
    apply BitVec.eq_of_toNat_eq; dsimp only [MovShift.toNat]
    simp only [BitVec.shiftLeft_zero, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hs2Lt, Nat.mod_eq_of_lt (by omega : ins.src2 < 2 ^ 64),
      show (65535 % 2 ^ 64 : Nat) = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : ins.src2 < 2 ^ 16)]
  have hu3 : ∀ r ∈ wpUntouchedRegs, ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms3, hms2, hms1]
    exact untouched_setXReg (r := .X11) (untouched_setXReg (r := .X10) (untouched_setXReg (r := .X9)
      hinv.callee_untouched (by simp)) (by simp)) (by simp)
  have hevCopy := sim_wp_copy_args hctx hf hi hk (d := st.frames.length)
    (by have := hinv.depth_eq; omega) (by omega) ins.src2 ins.src1 0 fw ms3
    (by omega) (by dsimp only [maxRegs] at hnr ⊢; omega) hfwLen hfwRegs hpc3
    hx9_3 hx10_3 hx11_3 (by rw [hms3, hms2, hms1]; exact hinv.x19)
    (by rw [hms3, hms2, hms1]; exact hinv.x22) (by rw [hms3, hms2, hms1]; exact hinv.sp)
    hu3 (by rw [hms3, hms2, hms1]; exact hmem)
  refine wp_ev_trans hevCopy fun ms10 h10 => ?_
  obtain ⟨fw1, hfw1Len, hpre1, hcopied1, hpc10, hx19_10, hx22_10, hsp10, hu10, hmem10⟩ := h10
  refine wp_ev_step1_bind (wp_step_addImm hctx hg10 hpc10) fun ms11 hms11 => ?_
  have hpc11 : ms11.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 11)) := by rw [hms11]
  have hx22_11 : ms11.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * (st.frames.length + 1))) := by
    rw [hms11]
    change UInt64.ofBitVec (ms10.data.regs.X22.toBitVec + BitVec.ofNat 64 jitWpFrameBytes) = _
    rw [hx22_10, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmul : jitWpFrameBytes * st.frames.length + jitWpFrameBytes =
        jitWpFrameBytes * (st.frames.length + 1) := by
      dsimp only [jitWpFrameBytes, jitFrameBytes]; omega
    rw [hmul]
  have hx19_11 : ms11.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
    rw [hms11]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx19_10
  have hsp11 : ms11.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by
    rw [hms11]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hsp10
  have hu11 : ∀ r ∈ wpUntouchedRegs, ms11.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms11]; exact untouched_setXReg hu10 (by simp)
  have hmem11 : WpMemInv ctx st.mem fw1 ms11.data.dmem := by rw [hms11]; exact hmem10
  clear hms11
  refine wp_ev_step1_bind (wp_step_bl_relDelta hctx hg11 hpc11) fun ms12 hms12 => ?_
  let args := sliceRegs st.regs ins.src1 ins.src2
  let cRegs := args ++ List.replicate (callee.numRegs - callee.numArgs) 0
  let fr : Frame := { fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := ins.dst, regs := st.regs }
  let stNext : ExecState :=
    { fnIdx := ins.imm, pc := 0, regs := cRegs, mem := st.mem,
      frames := fr :: st.frames, remDepth := st.remDepth - 1 }
  have hargsLen : args.length = callee.numArgs := by rw [sliceRegs_length, hargsEq]
  have hcRegsLen : cRegs.length = callee.numRegs := by
    simp only [cRegs, List.length_append, hargsLen, List.length_replicate]; omega
  have hregsForm : stNext.regs =
      stNext.regs.take callee.numArgs ++ List.replicate (callee.numRegs - callee.numArgs) 0 := by
    dsimp only [stNext, cRegs]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hargsNext : ∀ r < callee.numArgs,
      fw1[jitWpFrameWords * stNext.frames.length + r]? =
        some (BitVec.ofNat 64 (nthNat stNext.regs r)) := by
    intro r hr
    dsimp only [stNext, cRegs, List.length_cons]
    rw [nthNat_append_left (by omega), nthNat_sliceRegs st.regs ins.src1 ins.src2 r (by omega)]
    simpa [Nat.zero_add] using hcopied1 r (by omega)
  have hcs1 : WpCallStackRel ctx.m ctx.baseAddr fw1 st.frames st.frames.length curLr :=
    hcs.mono_hi (fun i hi => hpre1 i (by dsimp only [jitWpFrameWords, jitFrameWords] at *; omega))
  have hcsNext : WpCallStackRel ctx.m ctx.baseAddr fw1 stNext.frames stNext.frames.length
      (ctx.baseAddr + Int64.ofNat (4 * (cur + 12))).toBitVec := by
    refine WpCallStackRel.cons hf hi hk rfl rfl hrl hnr hdst ?_ ?_ hcs1
    · intro r hr
      have hr' : r < st.regs.length := hr
      rw [hpre1 _ (by dsimp only [jitWpFrameWords, jitFrameWords, maxRegs] at *; omega)]
      exact hfwRegs r hr'
    · rw [hpre1 _ (by dsimp only [jitWpFrameWords, jitFrameWords, jitWpFrameLrSlot,
        jitFrameLrSlot] at *; omega)]
      exact hfwLr
  exact sim_wpFnPrologue hctx hcal rfl hregsForm hcRegsLen hinv.mem_len
    (by dsimp only [stNext, List.length_cons]; have := hinv.depth_eq; omega)
    hfw1Len hargsNext hcsNext (by rw [hms12]) (by rw [hms12]; rfl)
    (by rw [hms12]; exact hx19_11) (by rw [hms12]; exact hx22_11) (by rw [hms12]; exact hsp11)
    (by rw [hms12]; exact untouched_setXReg hu11 (by simp)) (by rw [hms12]; exact hmem11)

private theorem sim_wp_ret {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .ret)
    (hs1 : ins.src1 < fn.numRegs) :
    let rv := nthNat st.regs ins.src1 % u64Mod
    match st.frames with
    | [] => Eventually (byteStep1 ctx.img ctx.baseAddr) (WpAtOk ctx rv st.mem) ms
    | fr :: rest =>
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (WpStateInv ctx
          { fnIdx := fr.fnIdx, pc := fr.pc, regs := setNat fr.regs fr.dstReg rv,
            mem := st.mem, frames := rest, remDepth := st.remDepth + 1 }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hs1' : ins.src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartIdx ctx.m st.fnIdx st.pc
  let rv := nthNat st.regs ins.src1 % u64Mod
  have hg0 : (lowerWpMod ctx.m)[cur + 0]? = some (iLdr64 .X0 (.reg .X22) (slotOff ins.src1)) := by
    rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
  have hg1 : (lowerWpMod ctx.m)[cur + 1]? = some (iLdr64 .X30 (.reg .X22) jitWpFrameLrOff) := by
    rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
  have hg2 : (lowerWpMod ctx.m)[cur + 2]? = some iRet := by
    rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
  have hstep0 := wp_step_load_vreg hctx hs1' (by simpa using hg0) hinv.pc_eq hinv.x22
    (hfwRegs ins.src1 (by omega)) hmem
  let lrSlot := jitWpFrameWords * st.frames.length + jitWpFrameLrSlot
  have hlrLt : lrSlot < fw.length := (List.getElem?_eq_some_iff.mp hfwLr).1
  have hlrVal : fw[lrSlot] = curLr := (List.getElem?_eq_some_iff.mp hfwLr).2
  obtain ⟨zLr, hzLr, hbvLr⟩ := wpMemInv_load_frame hmem hlrLt
  let d1 : MachineData := { ms.data with
    regs := ms.data.regs.setXReg .X0 (BitVec.ofNat 64 (nthNat st.regs ins.src1)) }
  have hlrAddr : (d1.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 jitWpFrameLrOff =
      ctx.frameBase + BitVec.ofNat 64 (8 * lrSlot) := by
    change ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (8 * jitWpFrameLrSlot) = _
    rw [hinv.x22, UInt64.toBitVec_ofBitVec]
    exact wpFrameSlot_addr ctx.frameBase st.frames.length jitWpFrameLrSlot
  have hstep1 := wp_step_ldr64_reg hctx hg1
    (ms := { data := d1, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 1)) })
    rfl (by rw [hlrAddr]; exact hzLr)
  rw [hbvLr, hlrVal] at hstep1
  let d2 : MachineData := { d1 with regs := d1.regs.setXReg .X30 curLr }
  have hstep2 := wp_step_ret hctx hg2
    (ms := { data := d2, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 2)) }) rfl
  have hu2 : ∀ r ∈ wpUntouchedRegs, d2.regs.getXReg r = ctx.sEntry.regs.getXReg r :=
    untouched_setXReg (untouched_setXReg hinv.callee_untouched (by simp)) (by simp)
  have hx0 : d2.regs.X0 = UInt64.ofNat rv := by
    change UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs ins.src1)) = UInt64.ofNat rv
    rw [u64_ofNat_eq_ofBitVec, bv64_ofNat_mod_u64]
  cases hframes : st.frames with
  | nil =>
    have hcs0 : WpCallStackRel ctx.m ctx.baseAddr fw [] 0 curLr := by simpa [hframes] using hcs
    cases hcs0
    refine wp_ev_step1 hstep0 (wp_ev_step1 hstep1 (wp_ev_step1 hstep2 (.done _ ?_)))
    have hpcOk :
        Int64.ofInt d2.regs.X30.toBitVec.signed = ctx.baseAddr + Int64.ofNat (4 * wpOkIdx) := by
      change Int64.ofInt (ctx.baseAddr + Int64.ofNat (4 * wpOkIdx)).toBitVec.signed = _
      exact int64_ofInt_signed _
    exact ⟨hpcOk, hx0, Nat.mod_lt _ (by decide), hinv.mem_len, hinv.sp, hu2, fw, hfwLen, hmem⟩
  | cons fr rest =>
    have hcs1 : WpCallStackRel ctx.m ctx.baseAddr fw (fr :: rest) (rest.length + 1) curLr := by
      simpa [hframes] using hcs
    cases hcs1 with
    | @cons _ _ _ callerLr callerFn callPc callIns
        hcfn hcpc hck hcdst hfrpc hfrLen hcfnNr hfrDst hfrRegs hfrLr hcsRest =>
      let callCur := wpInstrStartIdx ctx.m fr.fnIdx callPc
      have hcallNext := wpInstrStartIdx_succ hcfn hcpc
      have hpcRet : Int64.ofInt d2.regs.X30.toBitVec.signed =
          ctx.baseAddr + Int64.ofNat (4 * (callCur + 12)) := by
        change Int64.ofInt (ctx.baseAddr + Int64.ofNat (4 * (callCur + 12))).toBitVec.signed = _
        exact int64_ofInt_signed _
      refine wp_ev_step1 hstep0 (wp_ev_step1 hstep1 (wp_ev_step1 hstep2 ?_))
      have hg12 : (lowerWpMod ctx.m)[callCur + 12]? =
          some (iSubImm (.reg .X22) (.reg .X22) jitWpFrameBytes) := by
        rw [lowerWpMod_at_instr hcfn hcpc (by simp [wpInstrArmLen, hck])]
        simp [lowerWpInstrAt, hck]
      have hg13 : (lowerWpMod ctx.m)[callCur + 13]? =
          some (iStr64 (.reg .X0) (.reg .X22) (slotOff fr.dstReg)) := by
        rw [lowerWpMod_at_instr hcfn hcpc (by simp [wpInstrArmLen, hck])]
        simp [lowerWpInstrAt, hck, hcdst]
      refine wp_ev_step1_bind (wp_step_subImm hctx hg12 hpcRet) fun ms3 hms3 => ?_
      have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (callCur + 13)) := by rw [hms3]
      have hx0_3 : ms3.data.regs.getXReg .X0 = UInt64.ofBitVec (BitVec.ofNat 64 rv) := by
        rw [hms3]; change d2.regs.X0 = _; rw [hx0, u64_ofNat_eq_ofBitVec]
      have hx22_3 : ms3.data.regs.X22 = UInt64.ofBitVec
          (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * rest.length)) := by
        rw [hms3]
        change UInt64.ofBitVec (ms.data.regs.X22.toBitVec - BitVec.ofNat 64 jitWpFrameBytes) = _
        rw [hinv.x22, hframes, List.length_cons, UInt64.toBitVec_ofBitVec]
        apply congrArg UInt64.ofBitVec
        have hsum : jitWpFrameBytes * (rest.length + 1) =
            jitWpFrameBytes * rest.length + jitWpFrameBytes := by
          dsimp only [jitWpFrameBytes, jitFrameBytes]; omega
        rw [hsum, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      have hpcNextCall : wpInstrStartIdx ctx.m fr.fnIdx fr.pc = callCur + 13 + 1 := by
        rw [hfrpc, hcallNext]; simp [wpInstrArmLen, hck, callCur]
      let stBase : ExecState :=
        ExecState.mk fr.fnIdx callPc fr.regs st.mem rest (st.remDepth + 1)
      have hstFr :
          ExecState.mk fr.fnIdx fr.pc (setNat fr.regs fr.dstReg rv) st.mem rest (st.remDepth + 1) =
          { stBase with pc := stBase.pc + 1, regs := setNat stBase.regs fr.dstReg rv } := by
        simp [stBase, hfrpc]
      change Eventually (byteStep1 ctx.img ctx.baseAddr)
        (WpStateInv ctx (ExecState.mk fr.fnIdx fr.pc (setNat fr.regs fr.dstReg rv) st.mem rest
          (st.remDepth + 1))) ms3
      rw [hstFr]
      exact wp_sim_store_dst hctx hcfn hfrLen hcfnNr hfrDst hg13 hpc3
        (by dsimp only [stBase]; rw [← hfrpc]; exact hpcNextCall) hinv.mem_len
        (by have := hinv.depth_eq; rw [hframes, List.length_cons] at this
            dsimp only [stBase]; omega)
        hx0_3 (by rw [hms3]; exact hinv.x19) hx22_3 (by rw [hms3]; exact hinv.sp)
        (by rw [hms3]; exact untouched_setXReg hu2 (by simp))
        hfwLen hfrRegs hfrLr hcsRest (by rw [hms3]; exact hmem)

/-! ## 3. Unified Single-Step Mode-V Theorem (`sim_wp_step`) -/

/-- **Main Single-Step Mode-V Theorem (All 30 Opcodes, Zero SFI, Zero Fuel):**
Directly simulates `InterpSpec.stepMod0 ctx.m st` under `Arm64.Native.byteSem`! -/
theorem sim_wp_step {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {ms : MachineState}
    (hinv : WpStateInv ctx st ms) :
    match stepMod0 ctx.m st with
    | .cont st' => Eventually (byteStep1 ctx.img ctx.baseAddr) (WpStateInv ctx st') ms
    | .halt rc mem' => Eventually (byteStep1 ctx.img ctx.baseAddr) (WpAtOk ctx rc mem') ms
    | .stuck => True := by
  obtain ⟨fn, hf, hrl, hnr⟩ := hinv.fn_regs
  unfold stepMod0; rw [hf]; dsimp only
  cases hi : getInstr? fn.code st.pc with
  | none => trivial
  | some ins =>
    dsimp only; unfold stepInstr
    obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
    let cur := wpInstrStartIdx ctx.m st.fnIdx st.pc
    have hnext := wpInstrStartIdx_succ hf hi
    cases hk : opKind ins.op with
    | constLo =>
      dsimp only
      by_cases hd : Nat.ble (ins.dst + 1) fn.numRegs = true
      · simp only [hd, ↓reduceIte]
        have hdst : ins.dst < fn.numRegs := by rw [Nat.ble_eq] at hd; omega
        have hg0 : (lowerWpMod ctx.m)[cur + 0]? = some (iMovz .X9 (ins.imm % 65536) .LSL0) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
        have hg1 : (lowerWpMod ctx.m)[cur + 1]? =
            some (iMovk .X9 ((ins.imm / 65536) % 65536) .LSL16) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
        have hg2 : (lowerWpMod ctx.m)[cur + 2]? =
            some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
        refine wp_ev_step1 (wp_step_movz hctx (by simpa using hg0) hinv.pc_eq) ?_
        refine wp_ev_step1 (wp_step_movk hctx hg1 rfl) ?_
        have hx9 : UInt64.ofBitVec
            ((((BitVec.ofInt 64 (Int64.ofNat (ins.imm % 65536)).toInt &&& 0xFFFF#64) <<< 0) &&&
              ~~~(0xFFFF#64 <<< 16)) |||
              ((BitVec.ofInt 64 (Int64.ofNat ((ins.imm / 65536) % 65536)).toInt &&&
                0xFFFF#64) <<< 16)) =
            UInt64.ofBitVec (BitVec.ofNat 64 (ins.imm % u32Mod)) :=
          congrArg UInt64.ofBitVec (bv64_constLo_eq ins.imm)
        exact wp_sim_store_dst hctx hf hrl hnr hdst hg2 rfl
          (by rw [hnext]; simp [wpInstrArmLen, hk, cur]) hinv.mem_len hinv.depth_eq hx9
          hinv.x19 hinv.x22 hinv.sp
          (untouched_setXReg (untouched_setXReg hinv.callee_untouched (by simp)) (by simp))
          hfwLen hfwRegs hfwLr hcs hmem
      · simp [hd]
    | constHi =>
      dsimp only
      by_cases hd : Nat.ble (ins.dst + 1) fn.numRegs = true
      · simp only [hd, ↓reduceIte]
        have hdst : ins.dst < fn.numRegs := by rw [Nat.ble_eq] at hd; omega
        have hdst256 : ins.dst < 256 := by dsimp only [maxRegs] at hnr; omega
        have hg0 : (lowerWpMod ctx.m)[cur + 0]? =
            some (iLdr64 .X9 (.reg .X22) (slotOff ins.dst)) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
        have hg1 : (lowerWpMod ctx.m)[cur + 1]? = some (iMovk .X9 (ins.imm % 65536) .LSL32) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
        have hg2 : (lowerWpMod ctx.m)[cur + 2]? =
            some (iMovk .X9 ((ins.imm / 65536) % 65536) .LSL48) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
        have hg3 : (lowerWpMod ctx.m)[cur + 3]? =
            some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
        refine wp_ev_step1 (wp_step_load_vreg hctx hdst256 (by simpa using hg0) hinv.pc_eq hinv.x22
          (hfwRegs ins.dst (by omega)) hmem) ?_
        refine wp_ev_step1 (wp_step_movk hctx hg1 rfl) ?_
        refine wp_ev_step1 (wp_step_movk hctx hg2 rfl) ?_
        have hx9 :
            let oldVal := BitVec.ofNat 64 (nthNat st.regs ins.dst)
            let v1 := (oldVal &&& ~~~(0xFFFF#64 <<< 32)) |||
              ((BitVec.ofInt 64 (Int64.ofNat (ins.imm % 65536)).toInt &&& 0xFFFF#64) <<< 32)
            UInt64.ofBitVec ((v1 &&& ~~~(0xFFFF#64 <<< 48)) |||
              ((BitVec.ofInt 64 (Int64.ofNat ((ins.imm / 65536) % 65536)).toInt &&&
                0xFFFF#64) <<< 48)) =
            UInt64.ofBitVec (BitVec.ofNat 64
              (nthNat st.regs ins.dst % u32Mod + (ins.imm % u32Mod) * u32Mod)) := by
          dsimp only; rw [bv64_constHi_eq]
          have hmod : (BitVec.ofNat 64 (nthNat st.regs ins.dst)).toNat % u32Mod =
              nthNat st.regs ins.dst % u32Mod := by
            simp only [BitVec.toNat_ofNat]; dsimp only [u32Mod]; omega
          rw [hmod]
        exact wp_sim_store_dst hctx hf hrl hnr hdst hg3 rfl
          (by rw [hnext]; simp [wpInstrArmLen, hk, cur]) hinv.mem_len hinv.depth_eq hx9
          hinv.x19 hinv.x22 hinv.sp
          (untouched_setXReg (untouched_setXReg (untouched_setXReg hinv.callee_untouched (by simp))
            (by simp)) (by simp))
          hfwLen hfwRegs hfwLr hcs hmem
      · simp [hd]
    | mov =>
      dsimp only
      by_cases hc : (Nat.ble (ins.dst + 1) fn.numRegs && Nat.ble (ins.src1 + 1) fn.numRegs) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        have hs1' : ins.src1 < 256 := by dsimp only [maxRegs] at hnr; omega
        have hg0 : (lowerWpMod ctx.m)[cur + 0]? =
            some (iLdr64 .X9 (.reg .X22) (slotOff ins.src1)) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
        have hg1 : (lowerWpMod ctx.m)[cur + 1]? =
            some (iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
        refine wp_ev_step1 (wp_step_load_vreg hctx hs1' (by simpa using hg0) hinv.pc_eq hinv.x22
          (hfwRegs ins.src1 (by omega)) hmem) ?_
        have hx9 : UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs ins.src1)) =
            UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs ins.src1 % u64Mod)) :=
          congrArg UInt64.ofBitVec (bv64_ofNat_mod_u64 _).symm
        exact wp_sim_store_dst hctx hf hrl hnr (by omega) hg1 rfl
          (by rw [hnext]; simp [wpInstrArmLen, hk, cur]) hinv.mem_len hinv.depth_eq hx9
          hinv.x19 hinv.x22 hinv.sp (untouched_setXReg hinv.callee_untouched (by simp))
          hfwLen hfwRegs hfwLr hcs hmem
      · simp [hc]
    | binOp =>
      dsimp only
      by_cases hc : (Nat.ble (ins.dst + 1) fn.numRegs && Nat.ble (ins.src1 + 1) fn.numRegs &&
          Nat.ble (ins.src2 + 1) fn.numRegs) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        exact sim_wp_binOp hctx hinv hf hi hk (by omega) (by omega) (by omega)
      · simp [hc]
    | load =>
      dsimp only
      by_cases hc : (Nat.ble (ins.dst + 1) fn.numRegs && Nat.ble (ins.src1 + 1) fn.numRegs) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        by_cases hb :
            inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op) = true
        · simp only [hb, ↓reduceIte]
          exact sim_wp_load hctx hinv hf hi hk (by omega) (by omega) hb
        · simp [hb]
      · simp [hc]
    | store =>
      dsimp only
      by_cases hc : (Nat.ble (ins.src1 + 1) fn.numRegs && Nat.ble (ins.src2 + 1) fn.numRegs) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        by_cases hb :
            inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op) = true
        · simp only [hb, ↓reduceIte]
          exact sim_wp_store hctx hinv hf hi hk (by omega) (by omega) hb
        · simp [hb]
      · simp [hc]
    | jmp =>
      dsimp only
      by_cases hc : Nat.ble (ins.imm + 1) fn.code.length = true
      · simp only [hc, ↓reduceIte]
        have hlt : ins.imm < fn.code.length := by rw [Nat.ble_eq] at hc; omega
        have hg0 : (lowerWpMod ctx.m)[cur + 0]? =
            some (iB (relDelta cur (wpInstrStartIdx ctx.m st.fnIdx ins.imm))) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]
          simp [lowerWpInstrAt, hk, wpJmpTarget, hf, hlt, cur]
        refine wp_ev_step1 (wp_step_b_relDelta hctx (by simpa using hg0) hinv.pc_eq) (.done _ ?_)
        exact ⟨⟨fn, hf, hrl, hnr⟩, rfl, hinv.mem_len, hinv.x19, hinv.x22, hinv.sp,
          hinv.callee_untouched, hinv.depth_eq, fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩
      · simp [hc]
    | jnz =>
      dsimp only
      by_cases hc :
          (Nat.ble (ins.src1 + 1) fn.numRegs && Nat.ble (ins.imm + 1) fn.code.length) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        have hs1' : ins.src1 < 256 := by dsimp only [maxRegs] at hnr; omega
        have hlt : ins.imm < fn.code.length := by omega
        have hg0 : (lowerWpMod ctx.m)[cur + 0]? =
            some (iLdr64 .X9 (.reg .X22) (slotOff ins.src1)) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
        have hg1 : (lowerWpMod ctx.m)[cur + 1]? = some (iCbz .X9 (relBytes 8)) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]; simp [lowerWpInstrAt, hk]
        have hg2 : (lowerWpMod ctx.m)[cur + 2]? =
            some (iB (relDelta (cur + 2) (wpInstrStartIdx ctx.m st.fnIdx ins.imm))) := by
          rw [lowerWpMod_at_instr hf hi (by simp [wpInstrArmLen, hk])]
          simp [lowerWpInstrAt, hk, wpJmpTarget, hf, hlt, cur]
        refine wp_ev_step1_bind
          (wp_step_load_vreg hctx hs1' (by simpa using hg0) hinv.pc_eq hinv.x22
          (hfwRegs ins.src1 (by omega)) hmem) fun ms1 hms1 => ?_
        have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 1)) := by rw [hms1]
        have hx9_1 : ms1.data.regs.X9 =
            UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs ins.src1)) := by
          rw [hms1]; rfl
        have hu1 : ∀ r ∈ wpUntouchedRegs, ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
          rw [hms1]; exact untouched_setXReg hinv.callee_untouched (by simp)
        have hstep1 := wp_step_cbz hctx hg1 hpc1 (toIdx := cur + 3) (by omega)
        by_cases hz : nthNat st.regs ins.src1 % u64Mod = 0
        · have hbeq : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 = true := Nat.beq_eq.mpr hz
          have hbv0 : ((ms1.data.regs.getXReg .X9).toBitVec == 0#64) = true := by
            change (ms1.data.regs.X9.toBitVec == 0#64) = true
            rw [hx9_1, UInt64.toBitVec_ofBitVec, beq_iff_eq]
            apply BitVec.eq_of_toNat_eq; simpa [u64Mod] using hz
          rw [hbv0] at hstep1; simp only [↓reduceIte] at hstep1
          refine wp_ev_step1 hstep1 (.done _ ?_)
          exact ⟨⟨fn, hf, hrl, hnr⟩,
            by simp only [hbeq, ↓reduceIte, hnext]; simp [wpInstrArmLen, hk, cur],
            hinv.mem_len, by rw [hms1]; exact hinv.x19, by rw [hms1]; exact hinv.x22,
            by rw [hms1]; exact hinv.sp, hu1, hinv.depth_eq, fw, curLr, hfwLen, hfwRegs, hfwLr, hcs,
            by rw [hms1]; exact hmem⟩
        · have hbeq : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 = false := by
            cases h : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0
            · rfl
            · exact absurd (Nat.beq_eq.mp h) hz
          have hbv0 : ((ms1.data.regs.getXReg .X9).toBitVec == 0#64) = false := by
            change (ms1.data.regs.X9.toBitVec == 0#64) = false
            rw [hx9_1, UInt64.toBitVec_ofBitVec, beq_eq_false_iff_ne]; intro h
            have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; exact hz this
          rw [hbv0] at hstep1; simp only [Bool.false_eq_true, ↓reduceIte] at hstep1
          refine wp_ev_step1 hstep1 (wp_ev_step1 (wp_step_b_relDelta hctx hg2 rfl) (.done _ ?_))
          exact ⟨⟨fn, hf, hrl, hnr⟩, by simp [hbeq], hinv.mem_len,
            by rw [hms1]; exact hinv.x19, by rw [hms1]; exact hinv.x22,
            by rw [hms1]; exact hinv.sp, hu1, hinv.depth_eq, fw, curLr, hfwLen, hfwRegs, hfwLr, hcs,
            by rw [hms1]; exact hmem⟩
      · simp [hc]
    | call =>
      dsimp only
      by_cases hd : Nat.ble (ins.dst + 1) fn.numRegs = true
      · simp only [hd, ↓reduceIte]
        cases hcal : getFn? ctx.m.fns ins.imm with
        | none => trivial
        | some callee =>
          dsimp only
          by_cases ha :
              (Nat.beq ins.src2 callee.numArgs && Nat.ble (ins.src1 + ins.src2) fn.numRegs) = true
          · simp only [ha, ↓reduceIte]
            by_cases hdep : Nat.ble 1 st.remDepth = true
            · simp only [hdep, ↓reduceIte]
              simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hd ha hdep
              exact sim_wp_call hctx hinv hf hi hk (by omega) hcal ha.1 ha.2 hdep
            · simp [hdep]
          · simp [ha]
      · simp [hd]
    | ret =>
      dsimp only
      by_cases hs : Nat.ble (ins.src1 + 1) fn.numRegs = true
      · simp only [hs, ↓reduceIte]
        have hs1 : ins.src1 < fn.numRegs := by rw [Nat.ble_eq] at hs; omega
        have hret := sim_wp_ret hctx hinv hf hi hk hs1
        cases hfr : st.frames with
        | nil => simpa [hfr] using hret
        | cons fr rest => simpa [hfr] using hret
      · simp [hs]
    | checkMem =>
      -- ZERO machine steps! `checkMem` is completely erased (`[]`) in Mode V!
      dsimp only
      by_cases hc : (Nat.ble (ins.src1 + 1) fn.numRegs &&
          inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) ins.imm) = true
      · simp only [hc, ↓reduceIte]
        exact .done ms ⟨⟨fn, hf, hrl, hnr⟩,
          by rw [hnext]; simpa [wpInstrArmLen, hk, cur] using hinv.pc_eq,
          hinv.mem_len, hinv.x19, hinv.x22, hinv.sp, hinv.callee_untouched, hinv.depth_eq,
          fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩
      · simp [hc]
    | checkDepth =>
      -- ZERO machine steps! `checkDepth` is completely erased (`[]`) in Mode V!
      dsimp only
      by_cases hc : Nat.ble 1 st.remDepth = true
      · simp only [hc, ↓reduceIte]
        exact .done ms ⟨⟨fn, hf, hrl, hnr⟩,
          by rw [hnext]; simpa [wpInstrArmLen, hk, cur] using hinv.pc_eq,
          hinv.mem_len, hinv.x19, hinv.x22, hinv.sp, hinv.callee_untouched, hinv.depth_eq,
          fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩
      · simp [hc]
    | trap => trivial
    | bad => trivial

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
