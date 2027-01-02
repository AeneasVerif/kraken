/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.ProofsOpArith

/-!
# Control-Flow, Call/Ret, SFI Guard, & Single-Step Simulation (`JitA64.ProofsOp`)

Completes the 30-opcode `byteStep1` simulation (`jmp`, `jnz`, `call`, `ret`, `sfiCheckMem`,
`sfiCheckDepth`, `trap`) and exports the unified single-step theorem `sim_stepUnchecked`
connecting `SfiWrap.stepUnchecked` (and `GuardInv`) directly to `Eventually (byteStep1 ...)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open Kraken.AArch64

public section

private theorem sim_jmp {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .jmp)
    (hnextGuard : GuardInv ctx.m { st with pc := ins.imm }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx { st with pc := ins.imm } fuel) ms := by
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  have hg0 : (lowerMod ctx.m)[cur + 0]? =
      some (iB (relDelta cur (instrStartIdx ctx.m st.fnIdx ins.imm))) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk, cur]
  refine ev_step1 (step_b_relDelta hctx (by simpa using hg0) hinv.pc_eq) (.done _ ?_)
  exact ⟨hnextGuard, rfl, hinv.mem_len, hinv.x19, hinv.x20, hinv.x21, hinv.x22, hinv.x23,
    hinv.x24, hinv.fuel_lt, hinv.sp, hinv.callee_hi, hinv.depth_eq, hinv.fw_ex⟩

private theorem sim_jnz {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .jnz)
    (hval : instrValidRaw ctx.m.fns fn ins = true)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := if Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 then st.pc + 1 else ins.imm }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc :=
            if Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 then st.pc + 1 else ins.imm } fuel)
      ms := by
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
  have hnextIdx := (instrStartIdx_bound hf hi).2.2
  simp only [instrArmLen, instrBodyArmLen, hk] at hnextIdx
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * ins.src1)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iCbz .X9 (relBytes 8)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg2 : (lowerMod ctx.m)[cur + 2]? =
      some (iB (relDelta (cur + 2) (instrStartIdx ctx.m st.fnIdx ins.imm))) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk, cur]
  refine ev_step1_bind (step_load_vreg hctx (by simpa using hg0) hinv.pc_eq hinv.x22
    (hfwRegs ins.src1 (by omega)) hmem) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 1)) := by rw [hms1]
  have hx9_1 : ms1.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs ins.src1)) := by
    rw [hms1]; rfl
  have hx19_1 : ms1.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms1]; exact hinv.x19
  have hx20_1 : ms1.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms1]; exact hinv.x20
  have hx21_1 : ms1.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms1]; exact hinv.x21
  have hx22_1 : ms1.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
    rw [hms1]; exact hinv.x22
  have hx23_1 : ms1.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms1]; exact hinv.x23
  have hx24_1 : ms1.data.regs.X24 = UInt64.ofNat fuel := by rw [hms1]; exact hinv.x24
  have hsp1 : ms1.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms1]; exact hinv.sp
  have hhi1 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms1]; exact callee_hi_setXReg hinv.callee_hi (by simp)
  have hmem1 : JitMemInv ctx st.mem fw ms1.data.dmem := by rw [hms1]; exact hmem
  have hstep1 := step_cbz hctx hg1 hpc1 (toIdx := cur + 3) (by omega)
  by_cases hz : nthNat st.regs ins.src1 % u64Mod = 0
  · have hbeq : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 = true := Nat.beq_eq.mpr hz
    have hbv0 : ((ms1.data.regs.getXReg .X9).toBitVec == 0#64) = true := by
      change (ms1.data.regs.X9.toBitVec == 0#64) = true
      rw [hx9_1, UInt64.toBitVec_ofBitVec, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq; simpa [u64Mod] using hz
    rw [hbv0] at hstep1; simp only [↓reduceIte] at hstep1
    refine ev_step1 hstep1 (.done _ ?_)
    exact ⟨hnextGuard,
      by simp only [hbeq, ↓reduceIte]; rw [hnextIdx]; dsimp only [cur]; rw [Nat.add_assoc],
      hinv.mem_len, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hinv.fuel_lt, hsp1, hhi1,
      hinv.depth_eq, fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem1⟩
  · have hbeq : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 = false := by
      cases h : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0
      · rfl
      · exact absurd (Nat.beq_eq.mp h) hz
    have hbv0 : ((ms1.data.regs.getXReg .X9).toBitVec == 0#64) = false := by
      change (ms1.data.regs.X9.toBitVec == 0#64) = false
      rw [hx9_1, UInt64.toBitVec_ofBitVec, beq_eq_false_iff_ne]; intro h
      have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; exact hz this
    rw [hbv0] at hstep1; simp only [Bool.false_eq_true, ↓reduceIte] at hstep1
    refine ev_step1 hstep1 ?_
    refine ev_step1 (step_b_relDelta hctx hg2 rfl) (.done _ ?_)
    exact ⟨hnextGuard, by simp [hbeq], hinv.mem_len, hx19_1, hx20_1, hx21_1, hx22_1,
      hx23_1, hx24_1, hinv.fuel_lt, hsp1, hhi1, hinv.depth_eq, fw, curLr, hfwLen, hfwRegs, hfwLr,
      hcs, hmem1⟩

private theorem sim_copy_args {ctx : JitCtx} (hctx : JitCtxOk ctx)
    {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? ctx.m.fns fnIdx = some fn)
    (hi : getInstr? fn.code pc = some ins)
    (hk : opKind ins.op = .call)
    {d fuel : Nat} (hd : d + 1 ≤ ctx.m.maxDepth)
    {regs mem : List Nat} (hnr : regs.length ≤ maxRegs) :
    ∀ (rem srcIdx dstIdx : Nat) (fw : List (BitVec 64)) (ms : MachineState),
      srcIdx + rem ≤ regs.length →
      dstIdx + rem ≤ maxRegs →
      fw.length = jitFrameBufWords ctx.m.maxDepth →
      (∀ r < regs.length,
        fw[jitFrameHdrWords + jitFrameWords * d + r]? = some (BitVec.ofNat 64 (nthNat regs r))) →
      ms.pc = ctx.baseAddr +
        Int64.ofNat (4 * (instrStartIdx ctx.m fnIdx pc + jitFuelPrefixLen + 3)) →
      ms.data.regs.X9 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (8 * (jitFrameHdrWords + jitFrameWords * d + srcIdx))) →
      ms.data.regs.X10 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * (d + 1) + dstIdx))) →
      ms.data.regs.X11 = UInt64.ofNat rem →
      ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
      ms.data.regs.X20 = UInt64.ofNat ctx.arenaLen →
      ms.data.regs.X21 = UInt64.ofBitVec ctx.frameBase →
      ms.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * d)) →
      ms.data.regs.X23 = UInt64.ofNat (ctx.m.maxDepth - d) →
      ms.data.regs.X24 = UInt64.ofNat fuel →
      ms.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) →
      (∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
      JitMemInv ctx mem fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' => ∃ fw' : List (BitVec 64),
          fw'.length = jitFrameBufWords ctx.m.maxDepth ∧
          (∀ j < jitFrameHdrWords + jitFrameWords * (d + 1) + dstIdx, fw'[j]? = fw[j]?) ∧
          (∀ i < rem,
            fw'[jitFrameHdrWords + jitFrameWords * (d + 1) + (dstIdx + i)]? =
              some (BitVec.ofNat 64 (nthNat regs (srcIdx + i)))) ∧
          ms'.pc = ctx.baseAddr +
            Int64.ofNat (4 * (instrStartIdx ctx.m fnIdx pc + jitFuelPrefixLen + 10)) ∧
          ms'.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase ∧
          ms'.data.regs.X20 = UInt64.ofNat ctx.arenaLen ∧
          ms'.data.regs.X21 = UInt64.ofBitVec ctx.frameBase ∧
          ms'.data.regs.X22 = UInt64.ofBitVec
            (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * d)) ∧
          ms'.data.regs.X23 = UInt64.ofNat (ctx.m.maxDepth - d) ∧
          ms'.data.regs.X24 = UInt64.ofNat fuel ∧
          ms'.data.regs.SP = UInt64.ofBitVec
            (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) ∧
          (∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
            ms'.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) ∧
          JitMemInv ctx mem fw' ms'.data.dmem) ms := by
  intro rem
  induction rem with
  | zero =>
    intro srcIdx dstIdx fw ms _ _ hfwLen _ hpc _ _ hx11 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi
      hmem
    let cur := instrStartIdx ctx.m fnIdx pc + jitFuelPrefixLen
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iCbz .X11 (relBytes 28)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hstep := step_cbz hctx hg3 hpc (toIdx := cur + 10) (by omega)
    have h0 : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = true := by
      change (ms.data.regs.X11.toBitVec == 0#64) = true; rw [hx11]; rfl
    rw [h0] at hstep; simp only [↓reduceIte] at hstep
    exact ev_step1 hstep (.done _ ⟨fw, hfwLen, fun _ _ => rfl, fun _ hi0 => by omega, rfl,
      hx19, hx20, hx21, hx22, hx23, hx24, hsp, hhi, hmem⟩)
  | succ rem' ih =>
    intro srcIdx dstIdx fw ms hsrcBd hdstBd hfwLen hfwRegs hpc hx9 hx10 hx11 hx19 hx20 hx21
      hx22 hx23 hx24 hsp hhi hmem
    let cur := instrStartIdx ctx.m fnIdx pc + jitFuelPrefixLen
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iCbz .X11 (relBytes 28)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hg4 : (lowerMod ctx.m)[cur + 4]? = some (iLdr64 .X12 (.reg .X9) 0) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hg5 : (lowerMod ctx.m)[cur + 5]? = some (iStr64 (.reg .X12) (.reg .X10) 0) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hg6 : (lowerMod ctx.m)[cur + 6]? = some (iAddImm (.reg .X9) (.reg .X9) 8) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hg7 : (lowerMod ctx.m)[cur + 7]? = some (iAddImm (.reg .X10) (.reg .X10) 8) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hg8 : (lowerMod ctx.m)[cur + 8]? = some (iSubImm (.reg .X11) (.reg .X11) 1) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hg9 : (lowerMod ctx.m)[cur + 9]? = some (iB (relBytes (-24))) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hstep3 := step_cbz hctx hg3 hpc (toIdx := cur + 10) (by omega)
    have hnz : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = false := by
      change (ms.data.regs.X11.toBitVec == 0#64) = false
      rw [hx11, beq_eq_false_iff_ne]; intro h
      have := congrArg BitVec.toNat h
      rw [UInt64.toBitVec_ofNat'] at this
      dsimp only [maxRegs] at hdstBd
      simp only [BitVec.toNat_ofNat] at this; omega
    rw [hnz] at hstep3; simp only [Bool.false_eq_true, ↓reduceIte] at hstep3
    refine ev_step1 hstep3 ?_
    -- Step 4: LDR X12, [X9, #0]
    let srcSlot := jitFrameHdrWords + jitFrameWords * d + srcIdx
    have hsrcEq := hfwRegs srcIdx (by omega)
    have hsrcLt : srcSlot < fw.length := (List.getElem?_eq_some_iff.mp hsrcEq).1
    have hsrcVal : fw[srcSlot] = BitVec.ofNat 64 (nthNat regs srcIdx) :=
      (List.getElem?_eq_some_iff.mp hsrcEq).2
    obtain ⟨zSrc, hzSrc, hbvSrc⟩ := jitMemInv_load_frame hmem hsrcLt
    have haddrSrc : (ms.data.regs.getXReg .X9).toBitVec + BitVec.ofNat 64 0 =
        ctx.frameBase + BitVec.ofNat 64 (8 * srcSlot) := by
      change ms.data.regs.X9.toBitVec + 0#64 = _
      rw [hx9, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
    have hstep4 := step_ldr64_reg hctx hg4
      (ms := { data := ms.data, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 4)) })
      rfl (by rw [haddrSrc]; exact hzSrc)
    rw [hbvSrc, hsrcVal] at hstep4
    refine ev_step1_bind hstep4 fun ms1 hms1 => ?_
    let vArg := BitVec.ofNat 64 (nthNat regs srcIdx)
    let dstSlot := jitFrameHdrWords + jitFrameWords * (d + 1) + dstIdx
    have hdstLt : dstSlot < fw.length := by
      rw [hfwLen]; unfold jitFrameBufWords
      dsimp only [dstSlot, jitFrameHdrWords, jitFrameWords, maxRegs] at *
      have := Nat.mul_le_mul_left 256 hd; omega
    have hmem_1 : JitMemInv ctx mem fw ms1.data.dmem := by rw [hms1]; exact hmem
    obtain ⟨⟨zDst, hzDst⟩, hmem1⟩ := jitMemInv_store_frame (idx := dstSlot) vArg hmem_1 hdstLt
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 5)) := by rw [hms1]
    have hx9_1 : ms1.data.regs.X9 = ms.data.regs.X9 := by rw [hms1]; rfl
    have hx10_1 : ms1.data.regs.X10 = ms.data.regs.X10 := by rw [hms1]; rfl
    have hx11_1 : ms1.data.regs.X11 = ms.data.regs.X11 := by rw [hms1]; rfl
    have hx12_1 : ms1.data.regs.X12 = UInt64.ofBitVec vArg := by rw [hms1]; rfl
    have hx19_1 : ms1.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms1]; exact hx19
    have hx20_1 : ms1.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms1]; exact hx20
    have hx21_1 : ms1.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms1]; exact hx21
    have hx22_1 : ms1.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * d)) := by
      rw [hms1]; exact hx22
    have hx23_1 : ms1.data.regs.X23 = UInt64.ofNat (ctx.m.maxDepth - d) := by rw [hms1]; exact hx23
    have hx24_1 : ms1.data.regs.X24 = UInt64.ofNat fuel := by rw [hms1]; exact hx24
    have hsp1 : ms1.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms1]; exact hsp
    have hhi1 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms1]; exact callee_hi_setXReg hhi (by simp)
    clear hms1
    -- Step 5: STR X12, [X10, #0]
    have haddrDst : (ms1.data.regs.getXReg .X10).toBitVec + BitVec.ofNat 64 0 =
        ctx.frameBase + BitVec.ofNat 64 (8 * dstSlot) := by
      change ms1.data.regs.X10.toBitVec + 0#64 = _
      rw [hx10_1, hx10, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
    have hstep5 := step_str64_reg hctx hg5 hpc1 (by rw [haddrDst]; exact hzDst)
    refine ev_step1_bind hstep5 fun ms2 hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 6)) := by rw [hms2]
    have hregs2 : ms2.data.regs = ms1.data.regs := by rw [hms2]
    have hmem2 : JitMemInv ctx mem (fw.set dstSlot vArg) ms2.data.dmem := by
      have hv12 : ms1.data.regs.getRegOrZr64 (.reg .X12) = vArg := by
        change ms1.data.regs.X12.toBitVec = _; rw [hx12_1, UInt64.toBitVec_ofBitVec]
      rw [hms2]; dsimp only; rw [haddrDst, hv12]; exact hmem1
    clear hms2
    -- Step 6: ADD X9, X9, #8
    refine ev_step1_bind (step_addImm hctx hg6 hpc2) fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 7)) := by rw [hms3]
    have hx9_3 : ms3.data.regs.X9 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (8 * (jitFrameHdrWords + jitFrameWords * d + (srcIdx + 1)))) := by
      rw [hms3]; change UInt64.ofBitVec (ms2.data.regs.X9.toBitVec + BitVec.ofNat 64 8) = _
      rw [hregs2, hx9_1, hx9, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg UInt64.ofBitVec
        (congrArg (ctx.frameBase + ·) (congrArg (BitVec.ofNat 64) (by omega)))
    have hx10_3 : ms3.data.regs.X10 = ms1.data.regs.X10 := by
      rw [hms3]; dsimp only; rw [hregs2]; rfl
    have hx11_3 : ms3.data.regs.X11 = ms1.data.regs.X11 := by
      rw [hms3]; dsimp only; rw [hregs2]; rfl
    have hx19_3 : ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx19_1
    have hx20_3 : ms3.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx20_1
    have hx21_3 : ms3.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx21_1
    have hx22_3 : ms3.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * d)) := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx22_1
    have hx23_3 : ms3.data.regs.X23 = UInt64.ofNat (ctx.m.maxDepth - d) := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx23_1
    have hx24_3 : ms3.data.regs.X24 = UInt64.ofNat fuel := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx24_1
    have hsp3 : ms3.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hsp1
    have hhi3 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms3]; dsimp only; rw [hregs2]; exact callee_hi_setXReg hhi1 (by simp)
    have hmem3 : JitMemInv ctx mem (fw.set dstSlot vArg) ms3.data.dmem := by rw [hms3]; exact hmem2
    clear hms3
    -- Step 7: ADD X10, X10, #8
    refine ev_step1_bind (step_addImm hctx hg7 hpc3) fun ms4 hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 8)) := by rw [hms4]
    have hx9_4 : ms4.data.regs.X9 = ms3.data.regs.X9 := by rw [hms4]; rfl
    have hx10_4 : ms4.data.regs.X10 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * (d + 1) + (dstIdx + 1)))) := by
      rw [hms4]; change UInt64.ofBitVec (ms3.data.regs.X10.toBitVec + BitVec.ofNat 64 8) = _
      rw [hx10_3, hx10_1, hx10, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg UInt64.ofBitVec
        (congrArg (ctx.frameBase + ·) (congrArg (BitVec.ofNat 64) (by omega)))
    have hx11_4 : ms4.data.regs.X11 = ms3.data.regs.X11 := by rw [hms4]; rfl
    have hx19_4 : ms4.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms4]; exact hx19_3
    have hx20_4 : ms4.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms4]; exact hx20_3
    have hx21_4 : ms4.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms4]; exact hx21_3
    have hx22_4 : ms4.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * d)) := by
      rw [hms4]; exact hx22_3
    have hx23_4 : ms4.data.regs.X23 = UInt64.ofNat (ctx.m.maxDepth - d) := by
      rw [hms4]; exact hx23_3
    have hx24_4 : ms4.data.regs.X24 = UInt64.ofNat fuel := by rw [hms4]; exact hx24_3
    have hsp4 : ms4.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms4]; exact hsp3
    have hhi4 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms4.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms4]; exact callee_hi_setXReg hhi3 (by simp)
    have hmem4 : JitMemInv ctx mem (fw.set dstSlot vArg) ms4.data.dmem := by rw [hms4]; exact hmem3
    clear hms4
    -- Step 8: SUB X11, X11, #1
    refine ev_step1_bind (step_subImm hctx hg8 hpc4) fun ms5 hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 9)) := by rw [hms5]
    have hx9_5 : ms5.data.regs.X9 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (8 * (jitFrameHdrWords + jitFrameWords * d + (srcIdx + 1)))) := by
      rw [hms5]; change ms4.data.regs.X9 = _; rw [hx9_4, hx9_3]
    have hx10_5 : ms5.data.regs.X10 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * (d + 1) + (dstIdx + 1)))) := by
      rw [hms5]; exact hx10_4
    have hx11_5 : ms5.data.regs.X11 = UInt64.ofNat rem' := by
      rw [hms5]
      change UInt64.ofBitVec (ms4.data.regs.X11.toBitVec - BitVec.ofNat 64 1) = UInt64.ofNat rem'
      rw [hx11_4, hx11_3, hx11_1, hx11]
      apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat']
      apply BitVec.eq_of_toNat_eq
      dsimp only [maxRegs] at hdstBd
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
      omega
    have hx19_5 : ms5.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms5]; exact hx19_4
    have hx20_5 : ms5.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms5]; exact hx20_4
    have hx21_5 : ms5.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms5]; exact hx21_4
    have hx22_5 : ms5.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * d)) := by
      rw [hms5]; exact hx22_4
    have hx23_5 : ms5.data.regs.X23 = UInt64.ofNat (ctx.m.maxDepth - d) := by
      rw [hms5]; exact hx23_4
    have hx24_5 : ms5.data.regs.X24 = UInt64.ofNat fuel := by rw [hms5]; exact hx24_4
    have hsp5 : ms5.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms5]; exact hsp4
    have hhi5 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms5.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms5]; exact callee_hi_setXReg hhi4 (by simp)
    have hmem5 : JitMemInv ctx mem (fw.set dstSlot vArg) ms5.data.dmem := by rw [hms5]; exact hmem4
    clear hms5
    -- Step 9: B -24 (back to cur + 3)
    refine ev_step1 (step_b_relBytes hctx hg9 hpc5 (toIdx := cur + 3) (by omega)) ?_
    have hfwRegs' : ∀ r < regs.length,
        (fw.set dstSlot vArg)[jitFrameHdrWords + jitFrameWords * d + r]? =
          some (BitVec.ofNat 64 (nthNat regs r)) := by
      intro r hr
      rw [List.getElem?_set_ne (by
        dsimp only [dstSlot, jitFrameHdrWords, jitFrameWords, maxRegs] at *; omega)]
      exact hfwRegs r hr
    have hev := ih (srcIdx + 1) (dstIdx + 1) (fw.set dstSlot vArg)
      { data := ms5.data, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) }
      (by omega) (by omega) (by rw [List.length_set]; exact hfwLen) hfwRegs' rfl
      hx9_5 hx10_5 hx11_5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hsp5 hhi5 hmem5
    refine eventually_weaken _ _ _ _ (fun ms' h => ?_) hev
    obtain ⟨fw', hfw'Len, hpre', hcopied', hrest⟩ := h
    refine ⟨fw', hfw'Len, ?_, ?_, hrest⟩
    · intro j hj
      rw [hpre' j (by omega), List.getElem?_set_ne (by dsimp only [dstSlot]; omega)]
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [hpre' dstSlot (by dsimp only [dstSlot]; omega), List.getElem?_set_self hdstLt]
      | succ i' =>
        rw [show dstIdx + (i' + 1) = (dstIdx + 1) + i' by omega,
          show srcIdx + (i' + 1) = (srcIdx + 1) + i' by omega]
        exact hcopied' i' (by omega)

private theorem sim_call {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn callee : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .call)
    (hcal : getFn? ctx.m.fns ins.imm = some callee)
    (hval : instrValidRaw ctx.m.fns fn ins = true)
    (hnextGuard : GuardInv ctx.m
      { fnIdx := ins.imm, pc := 0
        regs := sliceRegs st.regs ins.src1 ins.src2 ++
          List.replicate (callee.numRegs - callee.numArgs) 0
        mem := st.mem
        frames := { fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := ins.dst, regs := st.regs } ::
          st.frames
        remDepth := st.remDepth - 1 }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { fnIdx := ins.imm, pc := 0
          regs := sliceRegs st.regs ins.src1 ins.src2 ++
            List.replicate (callee.numRegs - callee.numArgs) 0
          mem := st.mem
          frames := { fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := ins.dst, regs := st.regs } ::
            st.frames
          remDepth := st.remDepth - 1 } fuel) ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have ⟨_, hcalArgsLe, hcalNr⟩ := jitModuleOk_getFn hctx.mod_ok hcal
  obtain ⟨fn', ins', hfn', hins', hrl, _, _, hdepPos⟩ := hinv.guard
  rw [hf] at hfn'; cases hfn'
  rw [hi] at hins'; cases hins'
  have hremPos : 0 < st.remDepth := hdepPos hk
  have hdLe : st.frames.length + 1 ≤ ctx.m.maxDepth := by have := hinv.depth_eq; omega
  unfold instrValidRaw at hval; rw [hk] at hval; dsimp only at hval
  split at hval
  · rename_i hdstB
    rw [Nat.ble_eq] at hdstB
    rw [hcal] at hval
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hval
    obtain ⟨hsrc2Eq, hsrcBd⟩ := hval
    obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
    let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
    have hg0 :
        (lowerMod ctx.m)[cur + 0]? = some (iAddImm (.reg .X9) (.reg .X22) (8 * ins.src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hg1 :
        (lowerMod ctx.m)[cur + 1]? = some (iAddImm (.reg .X10) (.reg .X22) jitFrameBytes) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iMovz .X11 (ins.src2 % 65536) .LSL0) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hg10 :
        (lowerMod ctx.m)[cur + 10]? = some (iAddImm (.reg .X22) (.reg .X22) jitFrameBytes) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hg11 : (lowerMod ctx.m)[cur + 11]? = some (iSubImm (.reg .X23) (.reg .X23) 1) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk]
    have hg12 : (lowerMod ctx.m)[cur + 12]? =
        some (iBl (relDelta (cur + 12) (fnStartIdx ctx.m ins.imm))) := by
      rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
      simp [lowerInstrBodyAt, hk, cur]
    -- Steps 0, 1, 2 via opaque state bindings (zero nested Reg64s expansion)
    refine ev_step1_bind (step_addImm hctx (by simpa using hg0) hinv.pc_eq) fun m1 hm1 => ?_
    have hpc_m1 : m1.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 1)) := by rw [hm1]
    have hx9_m1 : m1.data.regs.X9 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * st.frames.length + ins.src1))) := by
      rw [hm1]
      change UInt64.ofBitVec (ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (8 * ins.src1)) = _
      rw [hinv.x22, UInt64.toBitVec_ofBitVec]
      exact congrArg UInt64.ofBitVec (frameSlot_addr ctx.frameBase st.frames.length ins.src1)
    have hx19_m1 : m1.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hm1]; exact hinv.x19
    have hx20_m1 : m1.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hm1]; exact hinv.x20
    have hx21_m1 : m1.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hm1]; exact hinv.x21
    have hx22_m1 : m1.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
      rw [hm1]; exact hinv.x22
    have hx23_m1 : m1.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hm1]; exact hinv.x23
    have hx24_m1 : m1.data.regs.X24 = UInt64.ofNat fuel := by rw [hm1]; exact hinv.x24
    have hsp_m1 : m1.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hm1]; exact hinv.sp
    have hhi_m1 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        m1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hm1]; exact callee_hi_setXReg hinv.callee_hi (by simp)
    have hmem_m1 : JitMemInv ctx st.mem fw m1.data.dmem := by rw [hm1]; exact hmem
    clear hm1
    refine ev_step1_bind (step_addImm hctx hg1 hpc_m1) fun m2 hm2 => ?_
    generalize hvm2 :
      m1.data.regs.getRegOrSp64 (.reg .X22) + BitVec.ofNat 64 jitFrameBytes = vm2 at hm2
    have hpc_m2 : m2.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 2)) := by rw [hm2]
    have hx9_m2 : m2.data.regs.X9 = m1.data.regs.X9 := by rw [hm2]; rfl
    have hx10_m2 : m2.data.regs.X10 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * (st.frames.length + 1) + 0))) := by
      rw [hm2]; change UInt64.ofBitVec vm2 = _; rw [← hvm2]
      change UInt64.ofBitVec (m1.data.regs.X22.toBitVec + BitVec.ofNat 64 jitFrameBytes) = _
      rw [hx22_m1, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply congrArg UInt64.ofBitVec; apply congrArg (ctx.frameBase + ·)
      apply congrArg (BitVec.ofNat 64)
      dsimp only [jitFrameHdrBytes, jitFrameBytes, jitFrameHdrWords, jitFrameWords]; omega
    have hx19_m2 : m2.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hm2]; exact hx19_m1
    have hx20_m2 : m2.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hm2]; exact hx20_m1
    have hx21_m2 : m2.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hm2]; exact hx21_m1
    have hx22_m2 : m2.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
      rw [hm2]; exact hx22_m1
    have hx23_m2 : m2.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hm2]; exact hx23_m1
    have hx24_m2 : m2.data.regs.X24 = UInt64.ofNat fuel := by rw [hm2]; exact hx24_m1
    have hsp_m2 : m2.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hm2]; exact hsp_m1
    have hhi_m2 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        m2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hm2]; exact callee_hi_setXReg hhi_m1 (by simp)
    have hmem_m2 : JitMemInv ctx st.mem fw m2.data.dmem := by rw [hm2]; exact hmem_m1
    clear hm2 hvm2
    refine ev_step1_bind (step_movz hctx hg2 hpc_m2) fun m3 hm3 => ?_
    have hpc_m3 : m3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) := by rw [hm3]
    have hx9_m3 : m3.data.regs.X9 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * st.frames.length + ins.src1))) := by
      rw [hm3]; change m2.data.regs.X9 = _; rw [hx9_m2, hx9_m1]
    have hx10_m3 : m3.data.regs.X10 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * (st.frames.length + 1) + 0))) := by
      rw [hm3]; exact hx10_m2
    have hx11_m3 : m3.data.regs.X11 = UInt64.ofNat ins.src2 := by
      rw [hm3]
      change UInt64.ofBitVec
        ((BitVec.ofInt 64 (Int64.ofNat (ins.src2 % 65536)).toInt &&& 0xFFFF#64) <<<
          MovShift.toNat (w := .W64) .LSL0) = UInt64.ofNat ins.src2
      dsimp only [MovShift.toNat]
      apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', BitVec.shiftLeft_zero]
      have hlt65 : ins.src2 < 65536 := by dsimp only [maxRegs] at hnr; omega
      rw [Nat.mod_eq_of_lt hlt65, bv64_ofInt_ofNat_small]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
      have h1 : ins.src2 % 2 ^ 64 = ins.src2 := Nat.mod_eq_of_lt (by omega)
      have h2 : (0xFFFF : Nat) % 2 ^ 64 = 2 ^ 16 - 1 := by decide
      rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    have hx19_m3 : m3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hm3]; exact hx19_m2
    have hx20_m3 : m3.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hm3]; exact hx20_m2
    have hx21_m3 : m3.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hm3]; exact hx21_m2
    have hx22_m3 : m3.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
      rw [hm3]; exact hx22_m2
    have hx23_m3 : m3.data.regs.X23 = UInt64.ofNat (ctx.m.maxDepth - st.frames.length) := by
      rw [hm3]; change m2.data.regs.X23 = _
      rw [hx23_m2,
        show ctx.m.maxDepth - st.frames.length = st.remDepth by have := hinv.depth_eq; omega]
    have hx24_m3 : m3.data.regs.X24 = UInt64.ofNat fuel := by rw [hm3]; exact hx24_m2
    have hsp_m3 : m3.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hm3]; exact hsp_m2
    have hhi_m3 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        m3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hm3]; exact callee_hi_setXReg hhi_m2 (by simp)
    have hmem_m3 : JitMemInv ctx st.mem fw m3.data.dmem := by rw [hm3]; exact hmem_m2
    clear hm3
    -- Steps 3..9: copy args loop
    have hloop := sim_copy_args hctx hf hi hk hdLe (by omega : st.regs.length ≤ maxRegs)
      ins.src2 ins.src1 0 fw m3
      (by omega) (by omega) hfwLen hfwRegs hpc_m3 hx9_m3 hx10_m3 hx11_m3
      hx19_m3 hx20_m3 hx21_m3 hx22_m3 hx23_m3 hx24_m3 hsp_m3 hhi_m3 hmem_m3
    refine eventually_trans _ _ _ _ hloop ?_
    intro ms1 h1
    obtain ⟨fw1, hfw1Len, hpre1, hcopied1, hpc1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1,
      hsp1, hhi1, hmem1⟩ := h1
    -- Steps 10, 11, 12 via opaque state bindings
    refine ev_step1_bind (step_addImm hctx hg10 hpc1) fun ms2 hms2 => ?_
    generalize hvms2 :
      ms1.data.regs.getRegOrSp64 (.reg .X22) + BitVec.ofNat 64 jitFrameBytes = vms2 at hms2
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 11)) := by rw [hms2]
    have hx19_2 : ms2.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms2]; exact hx19_1
    have hx20_2 : ms2.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms2]; exact hx20_1
    have hx21_2 : ms2.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms2]; exact hx21_1
    have hx22_2 : ms2.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64
          (jitFrameHdrBytes + jitFrameBytes * (st.frames.length + 1))) := by
      rw [hms2]; change UInt64.ofBitVec vms2 = _; rw [← hvms2]
      change UInt64.ofBitVec (ms1.data.regs.X22.toBitVec + BitVec.ofNat 64 jitFrameBytes) = _
      rw [hx22_1, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply congrArg UInt64.ofBitVec; apply congrArg (ctx.frameBase + ·)
      apply congrArg (BitVec.ofNat 64)
      dsimp only [jitFrameHdrBytes, jitFrameBytes]; omega
    have hx23_2 : ms2.data.regs.X23 = UInt64.ofNat (ctx.m.maxDepth - st.frames.length) := by
      rw [hms2]; exact hx23_1
    have hx24_2 : ms2.data.regs.X24 = UInt64.ofNat fuel := by rw [hms2]; exact hx24_1
    have hsp2 : ms2.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms2]; exact hsp1
    have hhi2 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms2]; exact callee_hi_setXReg hhi1 (by simp)
    have hmem2 : JitMemInv ctx st.mem fw1 ms2.data.dmem := by rw [hms2]; exact hmem1
    clear hms2 hvms2
    refine ev_step1_bind (step_subImm hctx hg11 hpc2) fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 12)) := by rw [hms3]
    have hx19_3 : ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms3]; exact hx19_2
    have hx20_3 : ms3.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms3]; exact hx20_2
    have hx21_3 : ms3.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms3]; exact hx21_2
    have hx22_3 : ms3.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64
          (jitFrameHdrBytes + jitFrameBytes * (st.frames.length + 1))) := by
      rw [hms3]; exact hx22_2
    have hx23_3 : ms3.data.regs.X23 = UInt64.ofNat (st.remDepth - 1) := by
      rw [hms3]; change UInt64.ofBitVec (ms2.data.regs.X23.toBitVec - BitVec.ofNat 64 1) = _
      rw [hx23_2]
      apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat']
      apply BitVec.eq_of_toNat_eq
      have hmd := (jitModuleOk_header hctx.mod_ok).2.1
      have hdep := hinv.depth_eq
      dsimp only [maxAllowedDepth] at hmd
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : ctx.m.maxDepth - st.frames.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : st.remDepth - 1 < 2 ^ 64)]
      omega
    have hx24_3 : ms3.data.regs.X24 = UInt64.ofNat fuel := by rw [hms3]; exact hx24_2
    have hsp3 : ms3.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms3]; exact hsp2
    have hhi3 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms3]; exact callee_hi_setXReg hhi2 (by simp)
    have hmem3 : JitMemInv ctx st.mem fw1 ms3.data.dmem := by rw [hms3]; exact hmem2
    clear hms3
    refine ev_step1_bind (step_bl_relDelta hctx hg12 hpc3) fun ms4 hms4 => ?_
    let curLr' := (ctx.baseAddr + Int64.ofNat (4 * (cur + 13))).toBitVec
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (4 * fnStartIdx ctx.m ins.imm) := by rw [hms4]
    have hx30_4 : ms4.data.regs.X30 = UInt64.ofBitVec curLr' := by rw [hms4]; rfl
    have hx19_4 : ms4.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms4]; exact hx19_3
    have hx20_4 : ms4.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms4]; exact hx20_3
    have hx21_4 : ms4.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms4]; exact hx21_3
    have hx22_4 : ms4.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64
          (jitFrameHdrBytes + jitFrameBytes * (st.frames.length + 1))) := by
      rw [hms4]; exact hx22_3
    have hx23_4 : ms4.data.regs.X23 = UInt64.ofNat (st.remDepth - 1) := by rw [hms4]; exact hx23_3
    have hx24_4 : ms4.data.regs.X24 = UInt64.ofNat fuel := by rw [hms4]; exact hx24_3
    have hsp4 : ms4.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms4]; exact hsp3
    have hhi4 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms4.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms4]; exact callee_hi_setXReg hhi3 (by simp)
    have hmem4 : JitMemInv ctx st.mem fw1 ms4.data.dmem := by rw [hms4]; exact hmem3
    clear hms4
    have hcs' : CallStackRel ctx.m ctx.baseAddr fw1
        ({ fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := ins.dst, regs := st.regs } :: st.frames)
        (st.frames.length + 1) curLr' := by
      refine .cons (callerLr := curLr) hf hi hk rfl rfl hrl hnr (by dsimp only; omega) ?_ ?_ ?_
      · intro r hr
        rw [hpre1 _ (by
          dsimp only [jitFrameHdrWords, jitFrameWords, maxRegs] at *; omega)]
        exact hfwRegs r hr
      · rw [hpre1 _ (by dsimp only [jitFrameHdrWords, jitFrameWords, jitFrameLrSlot]; omega)]
        exact hfwLr
      · exact hcs.mono_hi (fun i hi => hpre1 i (by
          dsimp only [jitFrameHdrWords, jitFrameWords] at *; omega))
    let stNext : ExecState :=
      { fnIdx := ins.imm, pc := 0
        regs := sliceRegs st.regs ins.src1 ins.src2 ++
          List.replicate (callee.numRegs - callee.numArgs) 0
        mem := st.mem
        frames := { fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := ins.dst, regs := st.regs } ::
          st.frames
        remDepth := st.remDepth - 1 }
    have hregsForm : stNext.regs =
        stNext.regs.take callee.numArgs ++ List.replicate (callee.numRegs - callee.numArgs) 0 := by
      dsimp only [stNext]
      rw [List.take_append_of_le_length (by rw [sliceRegs_length, hsrc2Eq]; exact Nat.le_refl _),
        List.take_of_length_le (by rw [sliceRegs_length, hsrc2Eq]; exact Nat.le_refl _)]
    have hargsNext : ∀ r < callee.numArgs,
        fw1[jitFrameHdrWords + jitFrameWords * stNext.frames.length + r]? =
          some (BitVec.ofNat 64 (nthNat stNext.regs r)) := by
      intro r hr
      dsimp only [stNext, List.length_cons]
      have hc := hcopied1 r (by omega)
      rw [Nat.zero_add] at hc
      rw [hc, nthNat_append_left (by rw [sliceRegs_length, hsrc2Eq]; exact hr),
        nthNat_sliceRegs st.regs ins.src1 ins.src2 r (by omega)]
    exact sim_fnPrologue hctx (st := stNext) hnextGuard hcal rfl hregsForm hinv.mem_len
      (by dsimp only [stNext, List.length_cons]; have := hinv.depth_eq; omega)
      hfw1Len hargsNext hcs' hpc4 hx30_4 hx19_4 hx20_4 hx21_4 hx22_4 hx23_4 hx24_4 hinv.fuel_lt
      hsp4 hhi4 hmem4
  · cases hval

private theorem sim_ret {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .ret)
    (hval : instrValidRaw ctx.m.fns fn ins = true)
    (hpres : ∀ st', stepUnchecked ctx.m st = .cont st' → GuardInv ctx.m st') :
    match st.frames with
    | [] =>
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (JitAtOk ctx (nthNat st.regs ins.src1 % u64Mod) st.mem) ms
    | fr :: rest =>
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (JitStateInv ctx
          { fnIdx := fr.fnIdx
            pc := fr.pc
            regs := setNat fr.regs fr.dstReg (nthNat st.regs ins.src1 % u64Mod)
            mem := st.mem
            frames := rest
            remDepth := st.remDepth + 1 } fuel) ms := by
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  simp only [instrValidRaw, hk, Nat.ble_eq] at hval
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  let rv := nthNat st.regs ins.src1 % u64Mod
  have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X0 (.reg .X22) (8 * ins.src1)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X30 (.reg .X22) jitFrameLrOff) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg2 : (lowerMod ctx.m)[cur + 2]? = some iRet := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  -- Step 0: LDR X0, [X22, #(8 * ins.src1)]
  have hstep0 := step_load_vreg hctx (by simpa using hg0) hinv.pc_eq hinv.x22
    (hfwRegs ins.src1 (by omega)) hmem
  -- Step 1: LDR X30, [X22, #2040]
  let lrSlot := jitFrameHdrWords + jitFrameWords * st.frames.length + jitFrameLrSlot
  have hlrLt : lrSlot < fw.length := (List.getElem?_eq_some_iff.mp hfwLr).1
  have hlrVal : fw[lrSlot] = curLr := (List.getElem?_eq_some_iff.mp hfwLr).2
  obtain ⟨zLr, hzLr, hbvLr⟩ := jitMemInv_load_frame hmem hlrLt
  let d1 : MachineData := { ms.data with
    regs := ms.data.regs.setXReg .X0 (BitVec.ofNat 64 (nthNat st.regs ins.src1)) }
  have hlrAddr : (d1.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 jitFrameLrOff =
      ctx.frameBase + BitVec.ofNat 64 (8 * lrSlot) := by
    change ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (8 * jitFrameLrSlot) = _
    rw [hinv.x22, UInt64.toBitVec_ofBitVec]
    exact frameSlot_addr ctx.frameBase st.frames.length jitFrameLrSlot
  have hstep1 := step_ldr64_reg hctx hg1
    (ms := { data := d1, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 1)) })
    rfl (by rw [hlrAddr]; exact hzLr)
  rw [hbvLr, hlrVal] at hstep1
  let d2 : MachineData := { d1 with regs := d1.regs.setXReg .X30 curLr }
  have hstep2 := step_ret hctx hg2
    (ms := { data := d2, pc := ctx.baseAddr + Int64.ofNat (4 * (cur + 2)) }) rfl
  have hhi2 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      d2.regs.getXReg r = ctx.sEntry.regs.getXReg r :=
    callee_hi_setXReg (callee_hi_setXReg hinv.callee_hi (by simp)) (by simp)
  have hx0 : d2.regs.X0 = UInt64.ofNat rv := by
    change UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs ins.src1)) = UInt64.ofNat rv
    rw [u64_ofNat_eq_ofBitVec, bv64_ofNat_mod_u64]
  cases hframes : st.frames with
  | nil =>
    have hcs0 : CallStackRel ctx.m ctx.baseAddr fw [] 0 curLr := by
      simpa [hframes] using hcs
    cases hcs0
    refine ev_step1 hstep0 (ev_step1 hstep1 (ev_step1 hstep2 (.done _ ?_)))
    have hpcOk : Int64.ofInt d2.regs.X30.toBitVec.signed =
        ctx.baseAddr + Int64.ofNat (4 * jitOkIdx) := by
      change Int64.ofInt (ctx.baseAddr + Int64.ofNat (4 * jitOkIdx)).toBitVec.signed = _
      exact int64_ofInt_signed _
    exact ⟨hpcOk, hx0, hinv.mem_len, hinv.x21, hinv.sp, hhi2, fw, hfwLen, hmem⟩
  | cons fr rest =>
    have hcs1 : CallStackRel ctx.m ctx.baseAddr fw (fr :: rest) (rest.length + 1) curLr := by
      simpa [hframes] using hcs
    cases hcs1 with
    | @cons _ _ _ callerLr callerFn callPc callIns
        hcfn hcpc hck hcdst hfrpc hfrLen hcfnNr hfrDst hfrRegs hfrLr hcsRest =>
      have hnextGuard : GuardInv ctx.m
          { fnIdx := fr.fnIdx
            pc := fr.pc
            regs := setNat fr.regs fr.dstReg rv
            mem := st.mem
            frames := rest
            remDepth := st.remDepth + 1 } := by
        apply hpres
        simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk, hframes, rv]
      let callCur := instrStartIdx ctx.m fr.fnIdx callPc + jitFuelPrefixLen
      have hcallNext := (instrStartIdx_bound hcfn hcpc).2.2
      simp only [instrArmLen, instrBodyArmLen, hck] at hcallNext
      have hpcRet : Int64.ofInt d2.regs.X30.toBitVec.signed =
          ctx.baseAddr + Int64.ofNat (4 * (callCur + 13)) := by
        change Int64.ofInt (ctx.baseAddr + Int64.ofNat (4 * (callCur + 13))).toBitVec.signed = _
        exact int64_ofInt_signed _
      refine ev_step1 hstep0 (ev_step1 hstep1 (ev_step1 hstep2 ?_))
      have hg13 : (lowerMod ctx.m)[callCur + 13]? =
          some (iSubImm (.reg .X22) (.reg .X22) jitFrameBytes) := by
        rw [lowerMod_instrBody_getElem? hcfn hcpc (by simp [instrBodyArmLen, hck])]
        simp [lowerInstrBodyAt, hck]
      have hg14 : (lowerMod ctx.m)[callCur + 14]? = some (iAddImm (.reg .X23) (.reg .X23) 1) := by
        rw [lowerMod_instrBody_getElem? hcfn hcpc (by simp [instrBodyArmLen, hck])]
        simp [lowerInstrBodyAt, hck]
      have hg15 : (lowerMod ctx.m)[callCur + 15]? =
          some (iStr64 (.reg .X0) (.reg .X22) (8 * fr.dstReg)) := by
        rw [lowerMod_instrBody_getElem? hcfn hcpc (by simp [instrBodyArmLen, hck])]
        simp [lowerInstrBodyAt, hck, hcdst]
      -- Step callCur + 13: SUB X22, X22, #2048
      refine ev_step1_bind (step_subImm hctx hg13 hpcRet) fun ms3 hms3 => ?_
      generalize hsub22 :
        (d2.regs.getRegOrSp64 (.reg .X22) - BitVec.ofNat 64 jitFrameBytes) = v22 at hms3
      have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (callCur + 14)) := by rw [hms3]
      have hx0_3 : ms3.data.regs.X0 = UInt64.ofNat rv := by rw [hms3]; exact hx0
      have hx19_3 : ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
        rw [hms3]; exact hinv.x19
      have hx20_3 : ms3.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms3]; exact hinv.x20
      have hx21_3 : ms3.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by
        rw [hms3]; exact hinv.x21
      have hx22_3 : ms3.data.regs.X22 = UInt64.ofBitVec
          (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * rest.length)) := by
        rw [hms3]; change UInt64.ofBitVec v22 = _; rw [← hsub22]
        change UInt64.ofBitVec (ms.data.regs.X22.toBitVec - BitVec.ofNat 64 jitFrameBytes) = _
        rw [hinv.x22, hframes, List.length_cons, UInt64.toBitVec_ofBitVec]
        apply congrArg UInt64.ofBitVec
        have hsum : jitFrameHdrBytes + jitFrameBytes * (rest.length + 1) =
            (jitFrameHdrBytes + jitFrameBytes * rest.length) + jitFrameBytes := by
          dsimp only [jitFrameHdrBytes, jitFrameBytes]; omega
        rw [hsum, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      have hx23_3 : ms3.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms3]; exact hinv.x23
      have hx24_3 : ms3.data.regs.X24 = UInt64.ofNat fuel := by rw [hms3]; exact hinv.x24
      have hsp3 : ms3.data.regs.SP = UInt64.ofBitVec
          (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
        rw [hms3]; exact hinv.sp
      have hhi3 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
          ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
        rw [hms3]; exact callee_hi_setXReg hhi2 (by simp)
      have hmem3 : JitMemInv ctx st.mem fw ms3.data.dmem := by rw [hms3]; exact hmem
      clear hms3 hsub22
      -- Step callCur + 14: ADD X23, X23, #1
      refine ev_step1_bind (step_addImm hctx hg14 hpc3) fun ms4 hms4 => ?_
      have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (4 * (callCur + 15)) := by rw [hms4]
      have hx0_4 : ms4.data.regs.X0 = UInt64.ofNat rv := by rw [hms4]; exact hx0_3
      have hx19_4 : ms4.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms4]; exact hx19_3
      have hx20_4 : ms4.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms4]; exact hx20_3
      have hx21_4 : ms4.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms4]; exact hx21_3
      have hx22_4 : ms4.data.regs.X22 = UInt64.ofBitVec
          (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * rest.length)) := by
        rw [hms4]; exact hx22_3
      have hx23_4 : ms4.data.regs.X23 = UInt64.ofNat (st.remDepth + 1) := by
        rw [hms4]; change UInt64.ofBitVec (ms3.data.regs.X23.toBitVec + BitVec.ofNat 64 1) = _
        rw [hx23_3]
        apply UInt64.toBitVec_inj.mp
        rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat']
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hmd := (jitModuleOk_header hctx.mod_ok).2.1
        have hdep := hinv.depth_eq
        dsimp only [maxAllowedDepth] at hmd
        omega
      have hx24_4 : ms4.data.regs.X24 = UInt64.ofNat fuel := by rw [hms4]; exact hx24_3
      have hsp4 : ms4.data.regs.SP = UInt64.ofBitVec
          (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms4]; exact hsp3
      have hhi4 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
          ms4.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
        rw [hms4]; exact callee_hi_setXReg hhi3 (by simp)
      have hmem4 : JitMemInv ctx st.mem fw ms4.data.dmem := by rw [hms4]; exact hmem3
      clear hms4
      -- Step callCur + 15: STR X0, [X22, #(8 * fr.dstReg)]
      let dstSlot := jitFrameHdrWords + jitFrameWords * rest.length + fr.dstReg
      have hdstLt : dstSlot < fw.length := by
        rw [hfwLen]; unfold jitFrameBufWords
        dsimp only [dstSlot, jitFrameHdrWords, jitFrameWords, maxRegs] at *
        have hdep := hinv.depth_eq
        rw [hframes, List.length_cons] at hdep
        have := Nat.mul_le_mul_left 256 (show rest.length ≤ ctx.m.maxDepth by omega)
        omega
      obtain ⟨⟨zDst, hzDst⟩, hmem'⟩ :=
        jitMemInv_store_frame (idx := dstSlot) (BitVec.ofNat 64 rv) hmem4 hdstLt
      have hdstAddr : (ms4.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 (8 * fr.dstReg) =
          ctx.frameBase + BitVec.ofNat 64 (8 * dstSlot) := by
        change ms4.data.regs.X22.toBitVec + BitVec.ofNat 64 (8 * fr.dstReg) = _
        rw [hx22_4, UInt64.toBitVec_ofBitVec]
        exact frameSlot_addr ctx.frameBase rest.length fr.dstReg
      refine ev_step1 (step_str64_reg hctx hg15 hpc4 (by rw [hdstAddr]; exact hzDst)) (.done _ ?_)
      have hv0 : ms4.data.regs.getRegOrZr64 (.reg .X0) = BitVec.ofNat 64 rv := by
        change ms4.data.regs.X0.toBitVec = _; rw [hx0_4, UInt64.toBitVec_ofNat']
      have hmem'' : JitMemInv ctx st.mem (fw.set dstSlot (BitVec.ofNat 64 rv))
          (Mem.storeInt ms4.data.dmem
            ((ms4.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 (8 * fr.dstReg)) 8
            (ms4.data.regs.getRegOrZr64 (.reg .X0)).toInt) := by
        rw [hdstAddr, hv0]; exact hmem'
      have hpcNextCall : callCur + 15 + 1 = instrStartIdx ctx.m fr.fnIdx fr.pc := by
        rw [hfrpc]; dsimp only [callCur]; omega
      refine ⟨hnextGuard, by rw [hpcNextCall], hinv.mem_len,
        hx19_4, hx20_4, hx21_4, hx22_4, hx23_4, hx24_4, hinv.fuel_lt, hsp4, hhi4,
        by dsimp only; have := hinv.depth_eq; rw [hframes, List.length_cons] at this; omega,
        fw.set dstSlot (BitVec.ofNat 64 rv), callerLr, by rw [List.length_set]; exact hfwLen,
        ?_, ?_, ?_, hmem''⟩
      · intro r hr
        rw [setNat_length] at hr
        by_cases heq : r = fr.dstReg
        · subst heq
          rw [List.getElem?_set_self hdstLt, nthNat_setNat_eq fr.regs fr.dstReg rv (by omega)]
        · rw [List.getElem?_set_ne (by dsimp only [dstSlot]; omega),
            nthNat_setNat_ne fr.regs fr.dstReg r rv (Ne.symm heq)]
          exact hfrRegs r hr
      · rw [List.getElem?_set_ne (by dsimp only [dstSlot, jitFrameLrSlot, maxRegs] at *; omega)]
        exact hfrLr
      · exact hcsRest.mono_hi (fun i hi => List.getElem?_set_ne (by dsimp only [dstSlot]; omega))

private theorem sim_checkMem {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .checkMem)
    (hval : instrValidRaw ctx.m.fns fn ins = true)
    (hpres : ∀ st', stepUnchecked ctx.m st = .cont st' → GuardInv ctx.m st') :
    if inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) ins.imm then
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (JitStateInv ctx { st with pc := st.pc + 1 } fuel) ms
    else
      Eventually (byteStep1 ctx.img ctx.baseAddr) (JitAtTrap ctx) ms := by
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  simp only [instrValidRaw, hk, Nat.ble_eq] at hval
  have hnextIdx := (instrStartIdx_bound hf hi).2.2
  simp only [instrArmLen, instrBodyArmLen, hk] at hnextIdx
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  let wEff := if ins.imm < u32Mod then ins.imm else maxArenaLen + 1
  have hwEffLt : wEff < u32Mod := by
    dsimp only [wEff, u32Mod, maxArenaLen]; split <;> omega
  have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * ins.src1)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iMovz .X10 (wEff % 65536) .LSL0) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk, wEff]
  have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iMovk .X10 ((wEff / 65536) % 65536) .LSL16) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk, wEff]
  have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iSubsReg (.reg .X11) .X20 .X10) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg4 : (lowerMod ctx.m)[cur + 4]? = some (iBcond .CS (relBytes 8)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg5 : (lowerMod ctx.m)[cur + 5]? = some (iB (relDelta (cur + 5) jitTrapIdx)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk, cur]
  have hg6 : (lowerMod ctx.m)[cur + 6]? = some (iSubsReg .XZR .X11 .X9) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg7 : (lowerMod ctx.m)[cur + 7]? = some (iBcond .CS (relBytes 8)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg8 : (lowerMod ctx.m)[cur + 8]? = some (iB (relDelta (cur + 8) jitTrapIdx)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk, cur]
  have hx10Eq :
      ((((BitVec.ofInt 64 (Int64.ofNat (wEff % 65536)).toInt &&& 0xFFFF#64) <<< 0) &&&
        ~~~(0xFFFF#64 <<< 16)) |||
        ((BitVec.ofInt 64 (Int64.ofNat ((wEff / 65536) % 65536)).toInt &&& 0xFFFF#64) <<< 16)) =
      BitVec.ofNat 64 wEff := by
    rw [bv64_constLo_eq wEff, Nat.mod_eq_of_lt hwEffLt]
  have hiff := inBounds_wEff_iff (arenaLen := ctx.arenaLen)
    (addr := nthNat st.regs ins.src1) (w := ins.imm) hctx.arena_le
  have harenaLt64 : ctx.arenaLen < 2 ^ 64 := by
    have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
  have hwEffLt64 : wEff < 2 ^ 64 := by dsimp only [u32Mod] at hwEffLt; omega
  have hstep0 := step_load_vreg hctx (by simpa using hg0) hinv.pc_eq hinv.x22
    (hfwRegs ins.src1 (by omega)) hmem
  have hdiffEq : (ms.data.regs.X20.toBitVec - BitVec.ofNat 64 wEff).toNat =
      if wEff ≤ ctx.arenaLen then ctx.arenaLen - wEff else 2 ^ 64 + ctx.arenaLen - wEff := by
    rw [hinv.x20, UInt64.toBitVec_ofNat', BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt harenaLt64, Nat.mod_eq_of_lt hwEffLt64]
    split <;> omega
  -- Common prefix: steps 0..3 (LDR X9, MOVZ/MOVK X10 := wEff, SUBS X11 := X20 - X10)
  let execPrefix :
      ∀ {P : MachineState → Prop},
        (∀ ms4 : MachineState,
          ms4.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 4)) →
          ms4.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs ins.src1)) →
          ms4.data.regs.X11 = UInt64.ofBitVec (ms.data.regs.X20.toBitVec - BitVec.ofNat 64 wEff) →
          ms4.data.status = StatusFlags.subs (ms.data.regs.X20.toBitVec - BitVec.ofNat 64 wEff)
            ms.data.regs.X20.toBitVec (BitVec.ofNat 64 wEff) →
          ms4.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
          ms4.data.regs.X20 = UInt64.ofNat ctx.arenaLen →
          ms4.data.regs.X21 = UInt64.ofBitVec ctx.frameBase →
          ms4.data.regs.X22 = UInt64.ofBitVec
            (ctx.frameBase +
              BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) →
          ms4.data.regs.X23 = UInt64.ofNat st.remDepth →
          ms4.data.regs.X24 = UInt64.ofNat fuel →
          ms4.data.regs.SP = UInt64.ofBitVec
            (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) →
          (∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
            ms4.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
          JitMemInv ctx st.mem fw ms4.data.dmem →
          Eventually (byteStep1 ctx.img ctx.baseAddr) P ms4) →
        Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
    intro P hcont
    refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 1)) := by rw [hms1]
    have hx9_1 : ms1.data.regs.X9 =
        UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs ins.src1)) := by rw [hms1]; rfl
    have hx19_1 : ms1.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms1]; exact hinv.x19
    have hx20_1 : ms1.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms1]; exact hinv.x20
    have hx21_1 : ms1.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms1]; exact hinv.x21
    have hx22_1 : ms1.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
      rw [hms1]; exact hinv.x22
    have hx23_1 : ms1.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms1]; exact hinv.x23
    have hx24_1 : ms1.data.regs.X24 = UInt64.ofNat fuel := by rw [hms1]; exact hinv.x24
    have hsp1 : ms1.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms1]; exact hinv.sp
    have hhi1 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms1]; exact callee_hi_setXReg hinv.callee_hi (by simp)
    have hmem1 : JitMemInv ctx st.mem fw ms1.data.dmem := by rw [hms1]; exact hmem
    clear hms1
    refine ev_step1_bind (step_movz hctx hg1 hpc1) fun ms2 hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 2)) := by rw [hms2]
    have hx9_2 : ms2.data.regs.X9 = ms1.data.regs.X9 := by rw [hms2]; rfl
    have hx10_2 : ms2.data.regs.X10 = UInt64.ofBitVec
        ((BitVec.ofInt 64 (Int64.ofNat (wEff % 65536)).toInt &&& 0xFFFF#64) <<< 0) := by
      rw [hms2]; rfl
    have hx19_2 : ms2.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms2]; exact hx19_1
    have hx20_2 : ms2.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms2]; exact hx20_1
    have hx21_2 : ms2.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms2]; exact hx21_1
    have hx22_2 : ms2.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
      rw [hms2]; exact hx22_1
    have hx23_2 : ms2.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms2]; exact hx23_1
    have hx24_2 : ms2.data.regs.X24 = UInt64.ofNat fuel := by rw [hms2]; exact hx24_1
    have hsp2 : ms2.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms2]; exact hsp1
    have hhi2 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms2]; exact callee_hi_setXReg hhi1 (by simp)
    have hmem2 : JitMemInv ctx st.mem fw ms2.data.dmem := by rw [hms2]; exact hmem1
    clear hms2
    refine ev_step1_bind (step_movk hctx hg2 hpc2) fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) := by rw [hms3]
    have hx9_3 : ms3.data.regs.X9 = ms1.data.regs.X9 := by rw [hms3]; exact hx9_2
    have hx10_3 : ms3.data.regs.X10 = UInt64.ofBitVec (BitVec.ofNat 64 wEff) := by
      rw [hms3]; change UInt64.ofBitVec ((ms2.data.regs.X10.toBitVec &&& ~~~(0xFFFF#64 <<< 16)) |||
        ((BitVec.ofInt 64 (Int64.ofNat ((wEff / 65536) % 65536)).toInt &&& 0xFFFF#64) <<< 16)) = _
      rw [hx10_2, UInt64.toBitVec_ofBitVec, hx10Eq]
    have hx19_3 : ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms3]; exact hx19_2
    have hx20_3 : ms3.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms3]; exact hx20_2
    have hx21_3 : ms3.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms3]; exact hx21_2
    have hx22_3 : ms3.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
      rw [hms3]; exact hx22_2
    have hx23_3 : ms3.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms3]; exact hx23_2
    have hx24_3 : ms3.data.regs.X24 = UInt64.ofNat fuel := by rw [hms3]; exact hx24_2
    have hsp3 : ms3.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms3]; exact hsp2
    have hhi3 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms3]; exact callee_hi_setXReg hhi2 (by simp)
    have hmem3 : JitMemInv ctx st.mem fw ms3.data.dmem := by rw [hms3]; exact hmem2
    clear hms3
    refine ev_step1_bind (step_subsReg hctx hg3 hpc3) fun ms4 hms4 => ?_
    have hx20_eq : (ms3.data.regs.getXReg .X20).toBitVec = ms.data.regs.X20.toBitVec := by
      change ms3.data.regs.X20.toBitVec = _; rw [hx20_3, hinv.x20]
    have hx10_eq : (ms3.data.regs.getXReg .X10).toBitVec = BitVec.ofNat 64 wEff := by
      change ms3.data.regs.X10.toBitVec = _; rw [hx10_3, UInt64.toBitVec_ofBitVec]
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 4)) := by rw [hms4]
    have hx9_4 :
        ms4.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs ins.src1)) := by
      rw [hms4]; change ms3.data.regs.X9 = _; rw [hx9_3, hx9_1]
    have hx11_4 :
        ms4.data.regs.X11 = UInt64.ofBitVec (ms.data.regs.X20.toBitVec - BitVec.ofNat 64 wEff) := by
      rw [hms4]
      change UInt64.ofBitVec
        ((ms3.data.regs.getXReg .X20).toBitVec - (ms3.data.regs.getXReg .X10).toBitVec) = _
      rw [hx20_eq, hx10_eq]
    have hst4 : ms4.data.status =
        StatusFlags.subs (ms.data.regs.X20.toBitVec - BitVec.ofNat 64 wEff)
        ms.data.regs.X20.toBitVec (BitVec.ofNat 64 wEff) := by
      rw [hms4]; dsimp only; rw [hx20_eq, hx10_eq]
    have hx19_4 : ms4.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms4]; exact hx19_3
    have hx20_4 : ms4.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms4]; exact hx20_3
    have hx21_4 : ms4.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms4]; exact hx21_3
    have hx22_4 : ms4.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
      rw [hms4]; exact hx22_3
    have hx23_4 : ms4.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms4]; exact hx23_3
    have hx24_4 : ms4.data.regs.X24 = UInt64.ofNat fuel := by rw [hms4]; exact hx24_3
    have hsp4 : ms4.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms4]; exact hsp3
    have hhi4 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms4.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms4]; exact callee_hi_setXReg hhi3 (by simp)
    have hmem4 : JitMemInv ctx st.mem fw ms4.data.dmem := by rw [hms4]; exact hmem3
    exact hcont ms4 hpc4 hx9_4 hx11_4 hst4 hx19_4 hx20_4 hx21_4 hx22_4 hx23_4 hx24_4 hsp4 hhi4
      hmem4
  split
  · rename_i hokB
    rw [hinv.mem_len] at hokB
    have ⟨hle1, hle2⟩ := hiff.mpr hokB
    have hnextGuard : GuardInv ctx.m { st with pc := st.pc + 1 } := by
      apply hpres
      rw [← hinv.mem_len] at hokB
      simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk, hokB]
    refine execPrefix fun ms4 hpc4 hx9_4 hx11_4 hst4
        hx19_4 hx20_4 hx21_4 hx22_4 hx23_4 hx24_4 hsp4 hhi4 hmem4 => ?_
    have hcs1 : CondCode.CS.interp ms4.data.status = true := by
      rw [hst4]; simp only [CondCode.interp, bv64_subs_c_iff, hinv.x20, UInt64.toBitVec_ofNat',
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt harenaLt64, Nat.mod_eq_of_lt hwEffLt64]
      exact decide_eq_true hle1
    have hstep4 := step_bcond hctx hg4 hpc4 (toIdx := cur + 6) (by omega)
    rw [hcs1] at hstep4; simp only [↓reduceIte] at hstep4
    refine ev_step1 hstep4 ?_
    refine ev_step1_bind (step_subsReg hctx hg6 (ms := { data := ms4.data, pc := _ }) rfl)
      fun ms7 hms7 => ?_
    have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 7)) := by rw [hms7]
    have hdiff :
        (ms.data.regs.X20.toBitVec - BitVec.ofNat 64 wEff).toNat = ctx.arenaLen - wEff := by
      rw [hdiffEq, ite_eq_left hle1]
    have hcs2 : CondCode.CS.interp ms7.data.status = true := by
      rw [hms7]; dsimp only
      have h11 :
          (ms4.data.regs.getXReg .X11).toBitVec =
            ms.data.regs.X20.toBitVec - BitVec.ofNat 64 wEff := by
        change ms4.data.regs.X11.toBitVec = _; rw [hx11_4, UInt64.toBitVec_ofBitVec]
      have h9 :
          (ms4.data.regs.getXReg .X9).toBitVec = BitVec.ofNat 64 (nthNat st.regs ins.src1) := by
        change ms4.data.regs.X9.toBitVec = _; rw [hx9_4, UInt64.toBitVec_ofBitVec]
      rw [h11, h9]; simp only [CondCode.interp, bv64_subs_c_iff, hdiff, BitVec.toNat_ofNat]
      exact decide_eq_true hle2
    have hstep7 := step_bcond hctx hg7 hpc7 (toIdx := cur + 9) (by omega)
    rw [hcs2] at hstep7; simp only [↓reduceIte] at hstep7
    refine ev_step1 hstep7 (.done _ ?_)
    have hregs7 : ms7.data.regs = ms4.data.regs := by rw [hms7]; rfl
    have hmem7 : JitMemInv ctx st.mem fw ms7.data.dmem := by rw [hms7]; exact hmem4
    exact ⟨hnextGuard,
      by rw [hnextIdx]; dsimp only [cur]; rw [Nat.add_assoc],
      hinv.mem_len, by rw [hregs7]; exact hx19_4,
      by rw [hregs7]; exact hx20_4, by rw [hregs7]; exact hx21_4, by rw [hregs7]; exact hx22_4,
      by rw [hregs7]; exact hx23_4, by rw [hregs7]; exact hx24_4, hinv.fuel_lt,
      by rw [hregs7]; exact hsp4, by rw [hregs7]; exact hhi4,
      hinv.depth_eq, fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem7⟩
  · rename_i hfailB
    rw [hinv.mem_len] at hfailB
    have hnot : ¬ (wEff ≤ ctx.arenaLen ∧ nthNat st.regs ins.src1 % u64Mod ≤ ctx.arenaLen - wEff) :=
      fun h => hfailB (hiff.mp h)
    refine execPrefix fun ms4 hpc4 hx9_4 hx11_4 hst4 _ _ hx21_4 _ _ _ hsp4 hhi4 hmem4 => ?_
    by_cases hle1 : wEff ≤ ctx.arenaLen
    · have hle2F : ¬ nthNat st.regs ins.src1 % u64Mod ≤ ctx.arenaLen - wEff :=
        fun h => hnot ⟨hle1, h⟩
      have hcs1 : CondCode.CS.interp ms4.data.status = true := by
        rw [hst4]; simp only [CondCode.interp, bv64_subs_c_iff, hinv.x20, UInt64.toBitVec_ofNat',
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt harenaLt64, Nat.mod_eq_of_lt hwEffLt64]
        exact decide_eq_true hle1
      have hstep4 := step_bcond hctx hg4 hpc4 (toIdx := cur + 6) (by omega)
      rw [hcs1] at hstep4; simp only [↓reduceIte] at hstep4
      refine ev_step1 hstep4 ?_
      refine ev_step1_bind (step_subsReg hctx hg6 (ms := { data := ms4.data, pc := _ }) rfl)
        fun ms7 hms7 => ?_
      have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 7)) := by rw [hms7]
      have hdiff :
          (ms.data.regs.X20.toBitVec - BitVec.ofNat 64 wEff).toNat = ctx.arenaLen - wEff := by
        rw [hdiffEq, ite_eq_left hle1]
      have hcs2 : CondCode.CS.interp ms7.data.status = false := by
        rw [hms7]; dsimp only
        have h11 :
            (ms4.data.regs.getXReg .X11).toBitVec =
              ms.data.regs.X20.toBitVec - BitVec.ofNat 64 wEff := by
          change ms4.data.regs.X11.toBitVec = _; rw [hx11_4, UInt64.toBitVec_ofBitVec]
        have h9 :
            (ms4.data.regs.getXReg .X9).toBitVec = BitVec.ofNat 64 (nthNat st.regs ins.src1) := by
          change ms4.data.regs.X9.toBitVec = _; rw [hx9_4, UInt64.toBitVec_ofBitVec]
        rw [h11, h9]; simp only [CondCode.interp, bv64_subs_c_iff, hdiff, BitVec.toNat_ofNat]
        exact decide_eq_false hle2F
      have hstep7 := step_bcond hctx hg7 hpc7 (toIdx := cur + 9) (by omega)
      rw [hcs2] at hstep7; simp only [Bool.false_eq_true, ↓reduceIte] at hstep7
      refine ev_step1 hstep7 (ev_step1 (step_b_relDelta hctx hg8 rfl) (.done _ ?_))
      have hregs7 : ms7.data.regs = ms4.data.regs := by rw [hms7]; rfl
      have hmem7 : JitMemInv ctx st.mem fw ms7.data.dmem := by rw [hms7]; exact hmem4
      exact ⟨rfl, by rw [hregs7]; exact hx21_4, by rw [hregs7]; exact hsp4,
        by rw [hregs7]; exact hhi4, st.mem, fw, hinv.mem_len, hfwLen, hmem7⟩
    · have hcs1 : CondCode.CS.interp ms4.data.status = false := by
        rw [hst4]; simp only [CondCode.interp, bv64_subs_c_iff, hinv.x20, UInt64.toBitVec_ofNat',
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt harenaLt64, Nat.mod_eq_of_lt hwEffLt64]
        exact decide_eq_false hle1
      have hstep4 := step_bcond hctx hg4 hpc4 (toIdx := cur + 6) (by omega)
      rw [hcs1] at hstep4; simp only [Bool.false_eq_true, ↓reduceIte] at hstep4
      refine ev_step1 hstep4 (ev_step1 (step_b_relDelta hctx hg5 rfl) (.done _ ?_))
      exact ⟨rfl, hx21_4, hsp4, hhi4, st.mem, fw, hinv.mem_len, hfwLen, hmem4⟩

private theorem sim_checkDepth {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .checkDepth)
    (hpres : ∀ st', stepUnchecked ctx.m st = .cont st' → GuardInv ctx.m st') :
    if Nat.ble 1 st.remDepth then
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (JitStateInv ctx { st with pc := st.pc + 1 } fuel) ms
    else
      Eventually (byteStep1 ctx.img ctx.baseAddr) (JitAtTrap ctx) ms := by
  have hnextIdx := (instrStartIdx_bound hf hi).2.2
  simp only [instrArmLen, instrBodyArmLen, hk] at hnextIdx
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iCbnz .X23 (relBytes 8)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iB (relDelta (cur + 1) jitTrapIdx)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk, cur]
  have hstep0 := step_cbnz hctx (by simpa using hg0) hinv.pc_eq (toIdx := cur + 2) (by omega)
  have hmd := (jitModuleOk_header hctx.mod_ok).2.1
  have hdep := hinv.depth_eq
  dsimp only [maxAllowedDepth] at hmd
  split
  · rename_i hok
    have hpos : 1 ≤ st.remDepth := Nat.ble_eq.mp hok
    have hnz : ((ms.data.regs.getXReg .X23).toBitVec != 0#64) = true := by
      change (ms.data.regs.X23.toBitVec != 0#64) = true
      rw [hinv.x23, UInt64.toBitVec_ofNat', bne_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [hnz] at hstep0; simp only [↓reduceIte] at hstep0
    have hnextGuard : GuardInv ctx.m { st with pc := st.pc + 1 } := by
      apply hpres; simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk, hok]
    refine ev_step1 hstep0 (.done _ ?_)
    exact ⟨hnextGuard,
      by rw [hnextIdx]; dsimp only [cur]; rw [Nat.add_assoc],
      hinv.mem_len, hinv.x19, hinv.x20, hinv.x21,
      hinv.x22, hinv.x23, hinv.x24, hinv.fuel_lt, hinv.sp, hinv.callee_hi, hinv.depth_eq,
      hinv.fw_ex⟩
  · rename_i hfail
    have hz : st.remDepth = 0 := by
      cases h : st.remDepth with
      | zero => rfl
      | succ k => exact absurd (Nat.ble_eq.mpr (by omega) : Nat.ble 1 (k + 1) = true) (h ▸ hfail)
    have hzero : ((ms.data.regs.getXReg .X23).toBitVec != 0#64) = false := by
      change (ms.data.regs.X23.toBitVec != 0#64) = false
      rw [hinv.x23, hz]; rfl
    rw [hzero] at hstep0; simp only [Bool.false_eq_true, ↓reduceIte] at hstep0
    obtain ⟨fw, _, hfwLen, _, _, _, hmem⟩ := hinv.fw_ex
    refine ev_step1 hstep0 (ev_step1 (step_b_relDelta hctx hg1 rfl) (.done _ ?_))
    exact ⟨rfl, hinv.x21, hinv.sp, hinv.callee_hi, st.mem, fw, hinv.mem_len, hfwLen, hmem⟩

private theorem sim_trap {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .trap) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (JitAtTrap ctx) ms := by
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iB (relDelta cur jitTrapIdx)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk, cur]
  obtain ⟨fw, _, hfwLen, _, _, _, hmem⟩ := hinv.fw_ex
  refine ev_step1 (step_b_relDelta hctx (by simpa using hg0) hinv.pc_eq) (.done _ ?_)
  exact ⟨rfl, hinv.x21, hinv.sp, hinv.callee_hi, st.mem, fw, hinv.mem_len, hfwLen, hmem⟩

/-! ## 4. Complete Single-Step Simulation Theorem (`sim_stepUnchecked`) -/

/-- **Complete 30-Opcode Single-Step Simulation (`sim_stepUnchecked`):**
From any valid `JitStateInv ctx st ms`, executing the lowered AArch64 instructions under
`byteStep1 ctx.img ctx.baseAddr` reaches:
- `JitStateInv ctx st'` when `stepUnchecked ctx.m st = .cont st'`,
- `JitAtOk ctx rc mem'` when `stepUnchecked ctx.m st = .halt rc mem'`,
- `JitAtTrap ctx` when `stepUnchecked ctx.m st = .stuck`. -/
theorem sim_stepUnchecked {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState}
    {fuel : Nat} {ms : MachineState} (hinv : JitBodyInv ctx st fuel ms) :
    match stepUnchecked ctx.m st with
    | .cont st' => Eventually (byteStep1 ctx.img ctx.baseAddr) (JitStateInv ctx st' fuel) ms
    | .halt rc mem' => Eventually (byteStep1 ctx.img ctx.baseAddr) (JitAtOk ctx rc mem') ms
    | .stuck => Eventually (byteStep1 ctx.img ctx.baseAddr) (JitAtTrap ctx) ms := by
  obtain ⟨_, heqSafe, hpresSafe⟩ := guardInv_step_safe hctx.mod_ok hinv.guard
  have hpres : ∀ st', stepUnchecked ctx.m st = .cont st' → GuardInv ctx.m st' :=
    fun st' hs => hpresSafe st' (heqSafe.symm.trans hs)
  obtain ⟨fn, ins, hf, hi, _, _, _, _⟩ := hinv.guard
  have ⟨hfnOk, _, _⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have ⟨hval, _, _⟩ := jitFnOk_at hfnOk hi
  unfold stepUnchecked
  rw [hf]; dsimp only
  rw [hi]; dsimp only
  unfold stepUncheckedInstr
  cases hk : opKind ins.op with
  | constLo =>
    exact sim_constLo hctx hinv hf hi hk hval
      (hpres _ (by simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk]))
  | constHi =>
    exact sim_constHi hctx hinv hf hi hk hval
      (hpres _ (by simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk]))
  | mov =>
    exact sim_mov hctx hinv hf hi hk hval
      (hpres _ (by simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk]))
  | binOp =>
    exact sim_binOp hctx hinv hf hi hk hval
      (hpres _ (by simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk]))
  | load =>
    exact sim_load hctx hinv hf hi hk hval
      (hpres _ (by simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk]))
  | store =>
    exact sim_store hctx hinv hf hi hk hval
      (hpres _ (by simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk]))
  | jmp =>
    exact sim_jmp hctx hinv hf hi hk
      (hpres _ (by simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk]))
  | jnz =>
    exact sim_jnz hctx hinv hf hi hk hval
      (hpres _ (by simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk]))
  | call =>
    unfold instrValidRaw at hval; rw [hk] at hval; dsimp only at hval
    split at hval
    · cases hcal : getFn? ctx.m.fns ins.imm with
      | none => rw [hcal] at hval; cases hval
      | some callee =>
        dsimp only
        have hvalOrig : instrValidRaw ctx.m.fns fn ins = true := by
          unfold instrValidRaw; rw [hk]; dsimp only; split
          · rw [hcal] at hval; rw [hcal]; exact hval
          · contradiction
        exact sim_call hctx hinv hf hi hk hcal hvalOrig
          (hpres _ (by simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk, hcal]))
    · cases hval
  | ret =>
    have hret := sim_ret hctx hinv hf hi hk hval hpres
    cases hfr : st.frames with
    | nil => simpa [hfr] using hret
    | cons fr rest => simpa [hfr] using hret
  | checkMem =>
    have hcm := sim_checkMem hctx hinv hf hi hk hval hpres
    split at hcm
    · rename_i hok; simp only [hok, ↓reduceIte]; exact hcm
    · rename_i hfail
      have hf' : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) ins.imm = false := by
        cases h : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) ins.imm
        · rfl
        · exact absurd h hfail
      simp only [hf', Bool.false_eq_true, ↓reduceIte]; exact hcm
  | checkDepth =>
    have hcd := sim_checkDepth hctx hinv hf hi hk hpres
    split at hcd
    · rename_i hok; simp only [hok, ↓reduceIte]; exact hcd
    · rename_i hfail
      have hf' : Nat.ble 1 st.remDepth = false := by
        cases h : Nat.ble 1 st.remDepth
        · rfl
        · exact absurd h hfail
      simp only [hf', Bool.false_eq_true, ↓reduceIte]; exact hcd
  | trap =>
    exact sim_trap hctx hinv hf hi hk
  | bad =>
    simp [instrValidRaw, hk] at hval

/-! ## 5. Per-Step Runtime Fuel Prefix Simulation (`sim_fuel_zero`, `sim_fuel_succ`) -/

/-- When runtime fuel `X24 = 0`, the 3-instruction fuel prefix branches directly to `JitAtOof`. -/
theorem sim_fuel_zero {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {ms : MachineState}
    (hinv : JitStateInv ctx st 0 ms) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (JitAtOof ctx) ms := by
  obtain ⟨fn, ins, hf, hi, _, _, _, _⟩ := hinv.guard
  let cur := instrStartIdx ctx.m st.fnIdx st.pc
  have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iCbnz .X24 (relBytes 8)) := by
    rw [lowerMod_instrPrefix_getElem? hf hi (by decide)]; rfl
  have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iB (relDelta (cur + 1) jitOofIdx)) := by
    rw [lowerMod_instrPrefix_getElem? hf hi (by decide)]; rfl
  have hstep0 := step_cbnz hctx (by simpa using hg0) hinv.pc_eq (toIdx := cur + 2) (by omega)
  have hzero : ((ms.data.regs.getXReg .X24).toBitVec != 0#64) = false := by
    change (ms.data.regs.X24.toBitVec != 0#64) = false
    rw [hinv.x24]; rfl
  rw [hzero] at hstep0; simp only [Bool.false_eq_true, ↓reduceIte] at hstep0
  obtain ⟨fw, _, hfwLen, _, _, _, hmem⟩ := hinv.fw_ex
  refine ev_step1 hstep0 (ev_step1 (step_b_relDelta hctx hg1 rfl) (.done _ ?_))
  exact ⟨rfl, hinv.x21, hinv.sp, hinv.callee_hi, st.mem, fw, hinv.mem_len, hfwLen, hmem⟩

/-- When runtime fuel `X24 = fuel + 1 < 2^64`, the 3-instruction fuel prefix decrements `X24` to
`fuel` and lands at `JitBodyInv ctx st fuel`. -/
theorem sim_fuel_succ {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fuel : Nat}
    {ms : MachineState} (hinv : JitStateInv ctx st (fuel + 1) ms) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (JitBodyInv ctx st fuel) ms := by
  obtain ⟨fn, ins, hf, hi, _, _, _, _⟩ := hinv.guard
  let cur := instrStartIdx ctx.m st.fnIdx st.pc
  have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iCbnz .X24 (relBytes 8)) := by
    rw [lowerMod_instrPrefix_getElem? hf hi (by decide)]; rfl
  have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iSubImm (.reg .X24) (.reg .X24) 1) := by
    rw [lowerMod_instrPrefix_getElem? hf hi (by decide)]; rfl
  have hstep0 := step_cbnz hctx (by simpa using hg0) hinv.pc_eq (toIdx := cur + 2) (by omega)
  have hfl := hinv.fuel_lt
  have hnz : ((ms.data.regs.getXReg .X24).toBitVec != 0#64) = true := by
    change (ms.data.regs.X24.toBitVec != 0#64) = true
    rw [hinv.x24, UInt64.toBitVec_ofNat', bne_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    dsimp only [u64Mod] at hfl
    omega
  rw [hnz] at hstep0; simp only [↓reduceIte] at hstep0
  refine ev_step1 hstep0 ?_
  refine ev_step1_bind (step_subImm hctx hg2 (ms := { data := ms.data, pc := _ }) rfl)
    fun ms1 hms1 => .done _ ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + jitFuelPrefixLen)) := by
    rw [hms1]; rfl
  have hx24_1 : ms1.data.regs.X24 = UInt64.ofNat fuel := by
    rw [hms1]
    change UInt64.ofBitVec (ms.data.regs.X24.toBitVec - BitVec.ofNat 64 1) = UInt64.ofNat fuel
    rw [hinv.x24]
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat']
    apply BitVec.eq_of_toNat_eq
    dsimp only [u64Mod] at hfl
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : fuel + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : fuel < 2 ^ 64)]
    omega
  have hhi1 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms1]; exact callee_hi_setXReg hinv.callee_hi (by simp)
  exact ⟨hinv.guard, hpc1, hinv.mem_len, by rw [hms1]; exact hinv.x19,
    by rw [hms1]; exact hinv.x20, by rw [hms1]; exact hinv.x21, by rw [hms1]; exact hinv.x22,
    by rw [hms1]; exact hinv.x23, hx24_1, by omega, by rw [hms1]; exact hinv.sp, hhi1,
    hinv.depth_eq, by rw [hms1]; exact hinv.fw_ex⟩

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
