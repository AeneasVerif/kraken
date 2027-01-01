/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.ProofsOpArith

/-!
# Control-Flow, Call/Ret, SFI Guard, & Single-Step Simulation (`JitX64.ProofsOp`)

Completes the 30-opcode x86-64 `byteStep1` simulation (`jmp`, `jnz`, `call`, `ret`, `sfiCheckMem`,
`sfiCheckDepth`, `trap`) and exports the unified single-step theorem `sim_stepUnchecked`
connecting `SfiWrap.stepUnchecked` (and `GuardInv`) directly to `Eventually (byteStep1 ...)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open Kraken.X64

public section

/-! ## 1. Small Stack-Pointer & Instruction-Length Helpers -/

private theorem bv64_sub_sub_8 (a : BitVec 64) (k : Nat) :
    (a - BitVec.ofNat 64 k) - 8#64 = a - BitVec.ofNat 64 (k + 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have ha := a.isLt
  omega

private theorem bv64_sub_add_8 (a : BitVec 64) (k : Nat) :
    (a - BitVec.ofNat 64 (k + 8)) + 8#64 = a - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have ha := a.isLt
  omega

private theorem jb_lea_rsi_r15_frame :
    jitInstrBytes (iLeaOff64 .rsi .r15 jitFrameBytes) = 7 := rfl
private theorem jb_cmpImm0_rcx : jitInstrBytes (iCmpImm0 .rcx) = 4 := rfl
private theorem jb_load64_rax_rdi : jitInstrBytes (iLoad64 .rax .rdi 0) = 3 := rfl
private theorem jb_store64_rsi_rax : jitInstrBytes (iStore64 .rsi .rax 0) = 3 := rfl
private theorem jb_addImm64_rdi_8 : jitInstrBytes (iAddImm64 .rdi 8) = 4 := rfl
private theorem jb_addImm64_rsi_8 : jitInstrBytes (iAddImm64 .rsi 8) = 4 := rfl
private theorem jb_subImm64_rcx_1 : jitInstrBytes (iSubImm64 .rcx 1) = 4 := rfl
private theorem jb_addImm64_r15_frame :
    jitInstrBytes (iAddImm64 .r15 jitFrameBytes) = 7 := rfl
private theorem jb_subImm64_r12_1 : jitInstrBytes (iSubImm64 .r12 1) = 4 := rfl
private theorem jb_subImm64_r15_frame :
    jitInstrBytes (iSubImm64 .r15 jitFrameBytes) = 7 := rfl
private theorem jb_addImm64_r12_1 : jitInstrBytes (iAddImm64 .r12 1) = 4 := rfl

/-! ## 2. Control-Flow (`jmp`, `jnz`) -/

private theorem sim_jmp {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .jmp)
    (hnextGuard : GuardInv ctx.m { st with pc := ins.imm }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx { st with pc := ins.imm } fuel) ms := by
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ins =
      [iJmpRel cur (instrStartOff ctx.m st.fnIdx ins.imm)] := by
    unfold lowerInstrBodyAt; rw [hk]
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur
      (iJmpRel cur (instrStartOff ctx.m st.fnIdx ins.imm)) :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  refine ev_step1 (step_jmpRel hctx hat0 hinv.pc_eq) (.done _ ?_)
  exact ⟨hnextGuard, rfl, hinv.mem_len, hinv.fuel_lt, hinv.rbx, hinv.rbp, hinv.r12, hinv.r13,
    hinv.r14, hinv.r15, hinv.rsp, hinv.depth_eq, hinv.fw_ex⟩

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
            if Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 then
              st.pc + 1
            else ins.imm } fuel) ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
  have hnextOff := (instrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let j0 := iLoad64 .rax .r15 (slotOff ins.src1)
  let j1 := iCmpImm0 .rax
  let j2 := iJccRel .nz (instrStartOff ctx.m st.fnIdx ins.imm)
  have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ins = [j0, j1, j2] := by
    unfold lowerInstrBodyAt; rw [hk]
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
  have hlenSum : cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 =
      instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff]; unfold instrX64Bytes
    rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ins, hlow]
    dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]; try rfl
  refine ev_step1_bind (step_load_vreg hctx hat0 hinv.pc_eq
    (by dsimp only [maxRegs] at hnr; omega) hinv.r15 (hfwRegs ins.src1 (by omega)) hmem)
    fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs ins.src1) := by
    rw [hms1]; dsimp only; rw [reg64_get_set_eq]
  have hpin1 : PinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (PinnedOk.of_inv hinv).set_scratch
  have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  refine ev_step1_bind (step_cmpImm0 hctx hat1 hpc1) fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0 + jitInstrBytes j1) := by
    rw [hms2]
  have hst2 : ms2.data.status = x64SubFlags (BitVec.ofNat 64 (nthNat st.regs ins.src1)) 0#64 := by
    rw [hms2]; dsimp only; rw [hrax1]
  have hpin2 : PinnedOk ctx st ms2.data.regs := by rw [hms2]; exact hpin1
  have hmem2 : JitMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem := by
    rw [hms2]; exact hmem1
  clear hms2
  have hstep2 := step_jccRel hctx hat2 hpc2
  by_cases hz : nthNat st.regs ins.src1 % u64Mod = 0
  · have hbeq : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 = true := Nat.beq_eq.mpr hz
    have hbv0 : BitVec.ofNat 64 (nthNat st.regs ins.src1) = 0#64 :=
      BitVec.eq_of_toNat_eq (by simpa [u64Mod] using hz)
    have hnz : CondCode.nz.interp ms2.data.status = false := by
      rw [hst2, hbv0]; simp only [CondCode.interp, x64SubFlags_zf_iff]; decide
    rw [hnz] at hstep2; simp only [Bool.false_eq_true, ↓reduceIte] at hstep2
    refine ev_step1 hstep2 (.done _ ?_)
    exact ⟨hnextGuard, by dsimp only; rw [hbeq]; simp only [↓reduceIte]; rw [hlenSum],
      hinv.mem_len, hinv.fuel_lt, hpin2.rbx, hpin2.rbp, hpin2.r12, hpin2.r13, hpin2.r14, hpin2.r15,
      hpin2.rsp, hinv.depth_eq, fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem2⟩
  · have hbeq : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 = false := by
      cases h : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0
      · rfl
      · exact absurd (Nat.beq_eq.mp h) hz
    have hbvNe : BitVec.ofNat 64 (nthNat st.regs ins.src1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
      exact hz this
    have hnz : CondCode.nz.interp ms2.data.status = true := by
      rw [hst2]; simp only [CondCode.interp, x64SubFlags_zf_iff, decide_eq_false hbvNe]; rfl
    rw [hnz] at hstep2; simp only [↓reduceIte] at hstep2
    refine ev_step1 hstep2 (.done _ ?_)
    exact ⟨hnextGuard, by simp only [hbeq, Bool.false_eq_true, ↓reduceIte], hinv.mem_len,
      hinv.fuel_lt, hpin2.rbx, hpin2.rbp, hpin2.r12, hpin2.r13, hpin2.r14, hpin2.r15, hpin2.rsp,
      hinv.depth_eq, fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem2⟩

/-! ## 3. Function Calls & Returns (`call`, `ret`) -/

private theorem sim_copy_args {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState}
    {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .call)
    (hd : st.frames.length + 1 ≤ ctx.m.maxDepth)
    (hnr : st.regs.length ≤ maxRegs)
    {raStack : List (BitVec 64)} :
    let checkOff :=
      instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes + 15 + slotDispBytes ins.src1
    let afterCopyOff := checkOff + 33
    ∀ (rem srcIdx dstIdx : Nat) (fw : List (BitVec 64)) (ms : MachineState),
      srcIdx + rem ≤ st.regs.length →
      dstIdx + rem ≤ maxRegs →
      fw.length = jitFrameBufWords ctx.m.maxDepth →
      (∀ r < st.regs.length,
        fw[jitFrameHdrWords + jitFrameWords * st.frames.length + r]? =
          some (BitVec.ofNat 64 (nthNat st.regs r))) →
      ms.pc = ctx.baseAddr + Int64.ofNat checkOff →
      ms.data.regs.get64 .rdi =
        ctx.frameBase +
          BitVec.ofNat 64 (8 * (jitFrameHdrWords + jitFrameWords * st.frames.length + srcIdx)) →
      ms.data.regs.get64 .rsi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * (st.frames.length + 1) + dstIdx)) →
      ms.data.regs.get64 .rcx = BitVec.ofNat 64 rem →
      PinnedOk ctx st ms.data.regs →
      JitMemInv ctx st.mem fw st.remDepth raStack ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' => ∃ fw' : List (BitVec 64),
          fw'.length = jitFrameBufWords ctx.m.maxDepth ∧
          (∀ j < jitFrameHdrWords + jitFrameWords * (st.frames.length + 1) + dstIdx,
            fw'[j]? = fw[j]?) ∧
          (∀ i < rem,
            fw'[jitFrameHdrWords + jitFrameWords * (st.frames.length + 1) + (dstIdx + i)]? =
              some (BitVec.ofNat 64 (nthNat st.regs (srcIdx + i)))) ∧
          ms'.pc = ctx.baseAddr + Int64.ofNat afterCopyOff ∧
          PinnedOk ctx st ms'.data.regs ∧
          JitMemInv ctx st.mem fw' st.remDepth raStack ms'.data.dmem) ms := by
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let checkOff := cur + 15 + slotDispBytes ins.src1
  let afterCopyOff := checkOff + 33
  have hpre02 :
      cur + jitInstrBytes (iLeaOff64 .rdi .r15 (slotOff ins.src1)) +
        jitInstrBytes (iLeaOff64 .rsi .r15 jitFrameBytes) +
        jitInstrBytes (iMovImm32 .rcx (ins.src2 % u32Mod)) = checkOff := by
    rw [jitInstrBytes_iLeaOff64_r15, jb_lea_rsi_r15_frame, jitInstrBytes_iMovImm32_rcx]
    dsimp only [checkOff]; omega
  have hmk : ∀ {off : Nat} {ji : JitInstr},
      AtByteOff
        [ iCmpImm0 .rcx, iJccRel .z afterCopyOff, iLoad64 .rax .rdi 0, iStore64 .rsi .rax 0
        , iAddImm64 .rdi 8, iAddImm64 .rsi 8, iSubImm64 .rcx 1
        , iJmpRel (checkOff + 28) checkOff
        , iAddImm64 .r15 jitFrameBytes, iSubImm64 .r12 1
        , iCallRel (afterCopyOff + 11) (fnStartOff ctx.m ins.imm)
        , iSubImm64 .r15 jitFrameBytes, iAddImm64 .r12 1
        , iStore64 .r15 .rax (slotOff ins.dst) ] checkOff off ji →
      AtByteOff (lowerMod ctx.m) 0 off ji := by
    intro off ji htail
    refine lowerMod_at_instrBody hf hi ?_
    unfold lowerInstrBodyAt; rw [hk]
    exact atByteOff_tail (atByteOff_tail (atByteOff_step hpre02 htail))
  have hat3 : AtByteOff (lowerMod ctx.m) 0 checkOff (iCmpImm0 .rcx) :=
    hmk atByteOff_head
  have hat4 : AtByteOff (lowerMod ctx.m) 0 (checkOff + 4) (iJccRel .z afterCopyOff) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx]) atByteOff_head)
  have hat5 : AtByteOff (lowerMod ctx.m) 0 (checkOff + 10) (iLoad64 .rax .rdi 0) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel]) atByteOff_head))
  have hat6 : AtByteOff (lowerMod ctx.m) 0 (checkOff + 13) (iStore64 .rsi .rax 0) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_load64_rax_rdi]) atByteOff_head)))
  have hat7 : AtByteOff (lowerMod ctx.m) 0 (checkOff + 16) (iAddImm64 .rdi 8) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_load64_rax_rdi])
          (atByteOff_step (by rw [jb_store64_rsi_rax]) atByteOff_head))))
  have hat8 : AtByteOff (lowerMod ctx.m) 0 (checkOff + 20) (iAddImm64 .rsi 8) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_load64_rax_rdi])
          (atByteOff_step (by rw [jb_store64_rsi_rax])
            (atByteOff_step (by rw [jb_addImm64_rdi_8]) atByteOff_head)))))
  have hat9 : AtByteOff (lowerMod ctx.m) 0 (checkOff + 24) (iSubImm64 .rcx 1) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_load64_rax_rdi])
          (atByteOff_step (by rw [jb_store64_rsi_rax])
            (atByteOff_step (by rw [jb_addImm64_rdi_8])
              (atByteOff_step (by rw [jb_addImm64_rsi_8]) atByteOff_head))))))
  have hat10 : AtByteOff (lowerMod ctx.m) 0 (checkOff + 28) (iJmpRel (checkOff + 28) checkOff) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_load64_rax_rdi])
          (atByteOff_step (by rw [jb_store64_rsi_rax])
            (atByteOff_step (by rw [jb_addImm64_rdi_8])
              (atByteOff_step (by rw [jb_addImm64_rsi_8])
                (atByteOff_step (by rw [jb_subImm64_rcx_1]) atByteOff_head)))))))
  dsimp only
  intro rem
  induction rem with
  | zero =>
    intro srcIdx dstIdx fw ms _ _ hfwLen _ hpc _ _ hrcx hpin hmem
    have hstep3 := step_cmpImm0 hctx hat3 hpc
    rw [jb_cmpImm0_rcx] at hstep3
    refine ev_step1 hstep3 ?_
    have hstep4 := step_jccRel hctx hat4
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat (checkOff + 4) }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = true := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]; decide
    rw [hzf] at hstep4; simp only [↓reduceIte] at hstep4
    exact ev_step1 hstep4 (.done _ ⟨fw, hfwLen, fun _ _ => rfl, fun _ hi0 => by omega,
      rfl, hpin, hmem⟩)
  | succ rem' ih =>
    intro srcIdx dstIdx fw ms hsrcBd hdstBd hfwLen hfwRegs hpc hrdi hrsi hrcx hpin hmem
    have hstep3 := step_cmpImm0 hctx hat3 hpc
    rw [jb_cmpImm0_rcx] at hstep3
    refine ev_step1 hstep3 ?_
    have hstep4 := step_jccRel hctx hat4
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat (checkOff + 4) }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = false := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]
      apply decide_eq_false
      intro h; have hn := congrArg BitVec.toNat h
      dsimp only [maxRegs] at hdstBd
      simp only [BitVec.toNat_ofNat] at hn; omega
    rw [hzf, jitInstrBytes_iJccRel] at hstep4
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep4
    refine ev_step1 hstep4 ?_
    let ms0 : MachineState :=
      { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
        pc := ctx.baseAddr + Int64.ofNat (checkOff + 10) }
    -- Step 5: MOV rax, [rdi + 0]
    let srcSlot := jitFrameHdrWords + jitFrameWords * st.frames.length + srcIdx
    have hsrcEq := hfwRegs srcIdx (by omega)
    have hsrcLt : srcSlot < fw.length := (List.getElem?_eq_some_iff.mp hsrcEq).1
    have hsrcVal : fw[srcSlot] = BitVec.ofNat 64 (nthNat st.regs srcIdx) :=
      (List.getElem?_eq_some_iff.mp hsrcEq).2
    obtain ⟨zSrc, hzSrc, hbvSrc⟩ := jitMemInv_load_frame hmem hsrcLt
    have haddrSrc : ms0.data.regs.get64 .rdi + BitVec.ofNat 64 0 =
        ctx.frameBase + BitVec.ofNat 64 (8 * srcSlot) := by
      dsimp only [ms0]; rw [hrdi, BitVec.add_zero]
    have hstep5 := step_load64 hctx hat5 (ms := ms0) rfl (by rw [haddrSrc]; exact hzSrc)
    rw [jb_load64_rax_rdi, hbvSrc, hsrcVal] at hstep5
    refine ev_step1_bind hstep5 fun ms1 hms1 => ?_
    let vArg := BitVec.ofNat 64 (nthNat st.regs srcIdx)
    let dstSlot := jitFrameHdrWords + jitFrameWords * (st.frames.length + 1) + dstIdx
    have hdstLt : dstSlot < fw.length := by
      rw [hfwLen]; unfold jitFrameBufWords
      dsimp only [dstSlot, jitFrameHdrWords, jitFrameWords, maxRegs] at *
      have := Nat.mul_le_mul_left 256 hd; omega
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (checkOff + 13) := by rw [hms1]
    have hrax1 : ms1.data.regs.get64 .rax = vArg := by
      rw [hms1]; dsimp only; rw [reg64_get_set_eq]
    have hrdi1 : ms1.data.regs.get64 .rdi = ms.data.regs.get64 .rdi := by
      rw [hms1]; dsimp only [ms0]; rw [reg64_get_set_ne _ (by decide)]
    have hrsi1 : ms1.data.regs.get64 .rsi = ms.data.regs.get64 .rsi := by
      rw [hms1]; dsimp only [ms0]; rw [reg64_get_set_ne _ (by decide)]
    have hrcx1 : ms1.data.regs.get64 .rcx = ms.data.regs.get64 .rcx := by
      rw [hms1]; dsimp only [ms0]; rw [reg64_get_set_ne _ (by decide)]
    have hpin1 : PinnedOk ctx st ms1.data.regs := by
      rw [hms1]; dsimp only [ms0]; exact hpin.set_scratch
    have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by
      rw [hms1]; exact hmem
    clear hms1
    -- Step 6: MOV [rsi + 0], rax
    obtain ⟨⟨zDst, hzDst⟩, hmemSt⟩ := jitMemInv_store_frame (idx := dstSlot) vArg hmem1 hdstLt
    have haddrDst : ms1.data.regs.get64 .rsi + BitVec.ofNat 64 0 =
        ctx.frameBase + BitVec.ofNat 64 (8 * dstSlot) := by
      rw [hrsi1, hrsi, BitVec.add_zero]
    have hstep6 := step_store64 hctx hat6 hpc1 (by rw [haddrDst]; exact hzDst)
    rw [jb_store64_rsi_rax] at hstep6
    refine ev_step1_bind hstep6 fun ms2 hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (checkOff + 16) := by rw [hms2]
    have hregs2 : ms2.data.regs = ms1.data.regs := by rw [hms2]
    have hmem2 : JitMemInv ctx st.mem (fw.set dstSlot vArg) st.remDepth raStack ms2.data.dmem := by
      rw [hms2]; dsimp only; rw [haddrDst, hrax1]; exact hmemSt
    clear hms2
    -- Step 7: ADD rdi, 8
    have hstep7 := step_addImm64 hctx hat7 hpc2
    rw [jb_addImm64_rdi_8] at hstep7
    refine ev_step1_flags_bind hstep7 fun ms3 _ hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (checkOff + 20) := by rw [hms3]
    have hrdi3 : ms3.data.regs.get64 .rdi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * st.frames.length + (srcIdx + 1))) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq, hregs2, hrdi1, hrdi, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
    have hrsi3 : ms3.data.regs.get64 .rsi = ms.data.regs.get64 .rsi := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs2, hrsi1]
    have hrcx3 : ms3.data.regs.get64 .rcx = ms.data.regs.get64 .rcx := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs2, hrcx1]
    have hpin3 : PinnedOk ctx st ms3.data.regs := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hpin1.set_scratch
    have hmem3 : JitMemInv ctx st.mem (fw.set dstSlot vArg) st.remDepth raStack ms3.data.dmem := by
      rw [hms3]; exact hmem2
    clear hms3
    -- Step 8: ADD rsi, 8
    have hstep8 := step_addImm64 hctx hat8 hpc3
    rw [jb_addImm64_rsi_8] at hstep8
    refine ev_step1_flags_bind hstep8 fun ms4 _ hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (checkOff + 24) := by rw [hms4]
    have hrdi4 : ms4.data.regs.get64 .rdi = ms3.data.regs.get64 .rdi := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide)]
    have hrsi4 : ms4.data.regs.get64 .rsi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * (st.frames.length + 1) + (dstIdx + 1))) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_eq, hrsi3, hrsi, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
    have hrcx4 : ms4.data.regs.get64 .rcx = ms.data.regs.get64 .rcx := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx3]
    have hpin4 : PinnedOk ctx st ms4.data.regs := by
      rw [hms4]; dsimp only; exact hpin3.set_scratch
    have hmem4 : JitMemInv ctx st.mem (fw.set dstSlot vArg) st.remDepth raStack ms4.data.dmem := by
      rw [hms4]; exact hmem3
    clear hms4
    -- Step 9: SUB rcx, 1
    have hstep9 := step_subImm64 hctx hat9 hpc4
    rw [jb_subImm64_rcx_1] at hstep9
    refine ev_step1_flags_bind hstep9 fun ms5 _ hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (checkOff + 28) := by rw [hms5]
    have hrdi5 : ms5.data.regs.get64 .rdi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * st.frames.length + (srcIdx + 1))) := by
      rw [hms5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi4, hrdi3]
    have hrsi5 : ms5.data.regs.get64 .rsi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * (st.frames.length + 1) + (dstIdx + 1))) := by
      rw [hms5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsi4]
    have hrcx5 : ms5.data.regs.get64 .rcx = BitVec.ofNat 64 rem' := by
      rw [hms5]; dsimp only; rw [reg64_get_set_eq, hrcx4, hrcx, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hpin5 : PinnedOk ctx st ms5.data.regs := by
      rw [hms5]; dsimp only; exact hpin4.set_scratch
    have hmem5 : JitMemInv ctx st.mem (fw.set dstSlot vArg) st.remDepth raStack ms5.data.dmem := by
      rw [hms5]; exact hmem4
    clear hms5
    -- Step 10: JMP checkOff
    refine ev_step1 (step_jmpRel hctx hat10 hpc5) ?_
    have hfwRegs' : ∀ r < st.regs.length,
        (fw.set dstSlot vArg)[jitFrameHdrWords + jitFrameWords * st.frames.length + r]? =
          some (BitVec.ofNat 64 (nthNat st.regs r)) := by
      intro r hr
      rw [List.getElem?_set_ne (by
        dsimp only [dstSlot, jitFrameHdrWords, jitFrameWords, maxRegs] at *; omega)]
      exact hfwRegs r hr
    have hev := ih (srcIdx + 1) (dstIdx + 1) (fw.set dstSlot vArg)
      { data := ms5.data, pc := ctx.baseAddr + Int64.ofNat checkOff }
      (by omega) (by omega) (by rw [List.length_set]; exact hfwLen) hfwRegs' rfl
      hrdi5 hrsi5 hrcx5 hpin5 hmem5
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
    obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
    let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
    let checkOff := cur + 15 + slotDispBytes ins.src1
    let afterCopyOff := checkOff + 33
    let callOff := afterCopyOff + 11
    have h01 : cur + jitInstrBytes (iLeaOff64 .rdi .r15 (slotOff ins.src1)) =
        cur + 3 + slotDispBytes ins.src1 := by
      rw [jitInstrBytes_iLeaOff64_r15]; omega
    have h02 : cur + 3 + slotDispBytes ins.src1 +
        jitInstrBytes (iLeaOff64 .rsi .r15 jitFrameBytes) = cur + 10 + slotDispBytes ins.src1 := by
      rw [jb_lea_rsi_r15_frame]; omega
    have h03 : cur + 10 + slotDispBytes ins.src1 +
        jitInstrBytes (iMovImm32 .rcx (ins.src2 % u32Mod)) = checkOff := by
      rw [jitInstrBytes_iMovImm32_rcx]; dsimp only [checkOff]; omega
    have hat0 : AtByteOff (lowerMod ctx.m) 0 cur (iLeaOff64 .rdi .r15 (slotOff ins.src1)) :=
      lowerMod_at_instrBody hf hi (by unfold lowerInstrBodyAt; rw [hk]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + 3 + slotDispBytes ins.src1)
        (iLeaOff64 .rsi .r15 jitFrameBytes) :=
      lowerMod_at_instrBody hf hi (by
        unfold lowerInstrBodyAt; rw [hk]; exact atByteOff_step h01 atByteOff_head)
    have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + 10 + slotDispBytes ins.src1)
        (iMovImm32 .rcx (ins.src2 % u32Mod)) :=
      lowerMod_at_instrBody hf hi (by
        unfold lowerInstrBodyAt; rw [hk]
        exact atByteOff_step h01 (atByteOff_step h02 atByteOff_head))
    have hmkAfter : ∀ {off : Nat} {ji : JitInstr},
        AtByteOff
          [ iAddImm64 .r15 jitFrameBytes, iSubImm64 .r12 1
          , iCallRel callOff (fnStartOff ctx.m ins.imm)
          , iSubImm64 .r15 jitFrameBytes, iAddImm64 .r12 1
          , iStore64 .r15 .rax (slotOff ins.dst) ] afterCopyOff off ji →
        AtByteOff (lowerMod ctx.m) 0 off ji := by
      intro off ji htail
      refine lowerMod_at_instrBody hf hi ?_
      unfold lowerInstrBodyAt; rw [hk]
      exact atByteOff_step h01 (atByteOff_step h02 (atByteOff_step h03
        (atByteOff_step (by rw [jb_cmpImm0_rcx])
          (atByteOff_step (by rw [jitInstrBytes_iJccRel])
            (atByteOff_step (by rw [jb_load64_rax_rdi])
              (atByteOff_step (by rw [jb_store64_rsi_rax])
                (atByteOff_step (by rw [jb_addImm64_rdi_8])
                  (atByteOff_step (by rw [jb_addImm64_rsi_8])
                    (atByteOff_step (by rw [jb_subImm64_rcx_1])
                      (atByteOff_step (cur' := afterCopyOff)
                        (by rw [jitInstrBytes_iJmpRel]) htail))))))))))
    have hat11 : AtByteOff (lowerMod ctx.m) 0 afterCopyOff (iAddImm64 .r15 jitFrameBytes) :=
      hmkAfter atByteOff_head
    have hat12 : AtByteOff (lowerMod ctx.m) 0 (afterCopyOff + 7) (iSubImm64 .r12 1) :=
      hmkAfter (atByteOff_step (by rw [jb_addImm64_r15_frame]) atByteOff_head)
    have hat13 : AtByteOff (lowerMod ctx.m) 0 callOff
        (iCallRel callOff (fnStartOff ctx.m ins.imm)) :=
      hmkAfter (atByteOff_step (by rw [jb_addImm64_r15_frame])
        (atByteOff_step (by rw [jb_subImm64_r12_1]) atByteOff_head))
    -- Step 0: LEA rdi, [r15 + slotOff ins.src1]
    have hstep0 := step_leaOff64 hctx hat0 hinv.pc_eq
    rw [h01] at hstep0
    refine ev_step1_bind hstep0 fun m1 hm1 => ?_
    have hpc1 : m1.pc = ctx.baseAddr + Int64.ofNat (cur + 3 + slotDispBytes ins.src1) := by rw [hm1]
    have hrdi1 : m1.data.regs.get64 .rdi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * st.frames.length + ins.src1)) := by
      rw [hm1]; dsimp only
      rw [reg64_get_set_eq, hinv.r15,
        slotOff_eq_of_lt (by dsimp only [maxRegs] at hnr; omega)]
      exact frameSlot_addr ctx.frameBase st.frames.length ins.src1
    have hpin1 : PinnedOk ctx st m1.data.regs := by
      rw [hm1]; dsimp only; exact (PinnedOk.of_inv hinv).set_scratch
    have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack m1.data.dmem := by rw [hm1]; exact hmem
    clear hm1
    -- Step 1: LEA rsi, [r15 + jitFrameBytes]
    have hstep1 := step_leaOff64 hctx hat1 hpc1
    rw [h02] at hstep1
    refine ev_step1_bind hstep1 fun m2 hm2 => ?_
    have hpc2 : m2.pc = ctx.baseAddr + Int64.ofNat (cur + 10 + slotDispBytes ins.src1) := by
      rw [hm2]
    have hrdi2 : m2.data.regs.get64 .rdi = m1.data.regs.get64 .rdi := by
      rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide)]
    have hrsi2 : m2.data.regs.get64 .rsi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * (st.frames.length + 1) + 0)) := by
      rw [hm2]; dsimp only
      rw [reg64_get_set_eq, hpin1.r15, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply congrArg (ctx.frameBase + ·); apply congrArg (BitVec.ofNat 64)
      dsimp only [jitFrameHdrBytes, jitFrameBytes, jitFrameHdrWords, jitFrameWords]; omega
    have hpin2 : PinnedOk ctx st m2.data.regs := by
      rw [hm2]; dsimp only; exact hpin1.set_scratch
    have hmem2 : JitMemInv ctx st.mem fw st.remDepth raStack m2.data.dmem := by
      rw [hm2]; exact hmem1
    clear hm2
    -- Step 2: MOV ecx, ins.src2 % u32Mod
    have hstep2 := step_movImm32 hctx hat2 hpc2
    rw [h03] at hstep2
    refine ev_step1_bind hstep2 fun m3 hm3 => ?_
    have hpc3 : m3.pc = ctx.baseAddr + Int64.ofNat checkOff := by rw [hm3]
    have hrdi3 : m3.data.regs.get64 .rdi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * st.frames.length + ins.src1)) := by
      rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi2, hrdi1]
    have hrsi3 : m3.data.regs.get64 .rsi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitFrameHdrWords + jitFrameWords * (st.frames.length + 1) + 0)) := by
      rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsi2]
    have hrcx3 : m3.data.regs.get64 .rcx = BitVec.ofNat 64 ins.src2 := by
      rw [hm3]; dsimp only
      rw [reg64_get_set_eq, Nat.mod_mod,
        Nat.mod_eq_of_lt (by dsimp only [maxRegs, u32Mod] at hnr ⊢; omega)]
    have hpin3 : PinnedOk ctx st m3.data.regs := by
      rw [hm3]; dsimp only; exact hpin2.set_scratch
    have hmem3 : JitMemInv ctx st.mem fw st.remDepth raStack m3.data.dmem := by
      rw [hm3]; exact hmem2
    clear hm3
    -- Steps 3..10: copy argument loop
    have hloop := sim_copy_args hctx hf hi hk hdLe (by omega) ins.src2 ins.src1 0 fw m3
      (by omega) (by omega) hfwLen hfwRegs hpc3 hrdi3 hrsi3 hrcx3 hpin3 hmem3
    refine eventually_trans _ _ _ _ hloop ?_
    intro ms1 h1
    obtain ⟨fw1, hfw1Len, hpre1, hcopied1, hpc_ms1, hpin_ms1, hmem_ms1⟩ := h1
    -- Step 11: ADD r15, jitFrameBytes
    have hstep11 := step_addImm64 hctx hat11 hpc_ms1
    rw [jb_addImm64_r15_frame] at hstep11
    refine ev_step1_flags_bind hstep11 fun ms2 _ hms2 => ?_
    have hpc_ms2 : ms2.pc = ctx.baseAddr + Int64.ofNat (afterCopyOff + 7) := by rw [hms2]
    have hrbx2 : ms2.data.regs.get64 .rbx = ctx.arenaBase := by
      rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin_ms1.rbx]
    have hrbp2 : ms2.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
      rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin_ms1.rbp]
    have hr12_2 : ms2.data.regs.get64 .r12 = BitVec.ofNat 64 st.remDepth := by
      rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin_ms1.r12]
    have hr13_2 : ms2.data.regs.get64 .r13 =
        ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
      rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin_ms1.r13]
    have hr14_2 : ms2.data.regs.get64 .r14 = ctx.frameBase := by
      rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin_ms1.r14]
    have hr15_2 : ms2.data.regs.get64 .r15 =
        ctx.frameBase + BitVec.ofNat 64
          (jitFrameHdrBytes + jitFrameBytes * (st.frames.length + 1)) := by
      rw [hms2]; dsimp only
      rw [reg64_get_set_eq, hpin_ms1.r15, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply congrArg (ctx.frameBase + ·); apply congrArg (BitVec.ofNat 64)
      dsimp only [jitFrameHdrBytes, jitFrameBytes]; omega
    have hrsp2 : ms2.data.regs.get64 .rsp =
        ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (st.frames.length + 1)) := by
      rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin_ms1.rsp]
    have hmem_ms2 : JitMemInv ctx st.mem fw1 st.remDepth raStack ms2.data.dmem := by
      rw [hms2]; exact hmem_ms1
    clear hms2
    -- Step 12: SUB r12, 1
    have hstep12 := step_subImm64 hctx hat12 hpc_ms2
    rw [jb_subImm64_r12_1] at hstep12
    refine ev_step1_flags_bind hstep12 fun ms3 _ hms3 => ?_
    have hpc_ms3 : ms3.pc = ctx.baseAddr + Int64.ofNat callOff := by rw [hms3]
    have hrbx3 : ms3.data.regs.get64 .rbx = ctx.arenaBase := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx2]
    have hrbp3 : ms3.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbp2]
    have hr12_3 : ms3.data.regs.get64 .r12 = BitVec.ofNat 64 (st.remDepth - 1) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq, hr12_2]
      have hsplit : st.remDepth = (st.remDepth - 1) + 1 := by omega
      conv => lhs; rw [hsplit, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hr13_3 : ms3.data.regs.get64 .r13 =
        ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr13_2]
    have hr14_3 : ms3.data.regs.get64 .r14 = ctx.frameBase := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr14_2]
    have hr15_3 : ms3.data.regs.get64 .r15 =
        ctx.frameBase + BitVec.ofNat 64
          (jitFrameHdrBytes + jitFrameBytes * (st.frames.length + 1)) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr15_2]
    have hrsp3 : ms3.data.regs.get64 .rsp =
        ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (st.frames.length + 1)) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsp2]
    have hmem_ms3 : JitMemInv ctx st.mem fw1 st.remDepth raStack ms3.data.dmem := by
      rw [hms3]; exact hmem_ms2
    clear hms3
    -- Step 13: CALL fnStartOff ctx.m ins.imm (pushes callRetOff onto hardware stack)
    have hretOffEq : callOff + 5 = callRetOff ctx.m st.fnIdx st.pc ins := by
      dsimp only [callOff, afterCopyOff, checkOff, callRetOff, cur]; omega
    let raNew := (ctx.baseAddr + Int64.ofNat (callRetOff ctx.m st.fnIdx st.pc ins)).toBitVec
    have hremSplit : st.remDepth = (st.remDepth - 1) + 1 := by omega
    have hraLen : raStack.length = st.frames.length + 1 := hcs.length_eq
    have hsumRa : raStack.length + ((st.remDepth - 1) + 1) = ctx.m.maxDepth + 1 := by
      have := hinv.depth_eq; omega
    have hmem_ms3' : JitMemInv ctx st.mem fw1 ((st.remDepth - 1) + 1) raStack ms3.data.dmem := by
      rw [← hremSplit]; exact hmem_ms3
    obtain ⟨⟨zPush, hzPush⟩, hmemPushed⟩ := jitMemInv_push_ra hctx raNew hsumRa hmem_ms3'
    have hrspSub : ms3.data.regs.get64 .rsp - 8#64 =
        ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (raStack.length + 1)) := by
      rw [hrsp3, bv64_sub_sub_8, hraLen]; congr 2
    have hstep13 := step_callRel hctx hat13 hpc_ms3 (by rw [hrspSub]; exact hzPush)
    refine ev_step1_bind hstep13 fun ms4 hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (fnStartOff ctx.m ins.imm) := by rw [hms4]
    have hrbx4 : ms4.data.regs.get64 .rbx = ctx.arenaBase := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx3]
    have hrbp4 : ms4.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbp3]
    have hr12_4 : ms4.data.regs.get64 .r12 = BitVec.ofNat 64 (st.remDepth - 1) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr12_3]
    have hr13_4 : ms4.data.regs.get64 .r13 =
        ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr13_3]
    have hr14_4 : ms4.data.regs.get64 .r14 = ctx.frameBase := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr14_3]
    have hr15_4 : ms4.data.regs.get64 .r15 =
        ctx.frameBase + BitVec.ofNat 64
          (jitFrameHdrBytes + jitFrameBytes * (st.frames.length + 1)) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr15_3]
    have hrsp4 : ms4.data.regs.get64 .rsp =
        ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (st.frames.length + 1 + 1)) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_eq, hrspSub, hraLen]
    have hmem4 : JitMemInv ctx st.mem fw1 (st.remDepth - 1) (raNew :: raStack) ms4.data.dmem := by
      rw [hms4]; dsimp only; rw [hrspSub, hretOffEq]; exact hmemPushed
    clear hms4
    have hcs' : CallStackRel ctx.m ctx.baseAddr fw1
        ({ fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := ins.dst, regs := st.regs } :: st.frames)
        (st.frames.length + 1) (raNew :: raStack) := by
      refine .cons hf hi hk rfl rfl hrl hnr (by dsimp only; omega) ?_ ?_
      · intro r hr
        rw [hpre1 _ (by dsimp only [jitFrameHdrWords, jitFrameWords, maxRegs] at *; omega)]
        exact hfwRegs r hr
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
    have hfw1Fuel : fw1[1]? = some (BitVec.ofNat 64 fuel) := by
      rw [hpre1 1 (by dsimp only [jitFrameHdrWords]; omega)]; exact hfwFuel
    exact sim_fnPrologue hctx (st := stNext) hnextGuard hcal rfl hregsForm hinv.mem_len
      hinv.fuel_lt (by dsimp only [stNext, List.length_cons]; have := hinv.depth_eq; omega)
      hfw1Len hfw1Fuel hargsNext hcs' hpc4 hrbx4 hrbp4 hr12_4 hr13_4 hr14_4 hr15_4 hrsp4 hmem4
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
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  simp only [instrValidRaw, hk, Nat.ble_eq] at hval
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let rv := nthNat st.regs ins.src1 % u64Mod
  let j0 := iLoad64 .rax .r15 (slotOff ins.src1)
  have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ins = [j0, iRet] := by
    unfold lowerInstrBodyAt; rw [hk]
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) iRet :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  -- Step 0: MOV rax, [r15 + slotOff ins.src1]
  have hstep0 := step_load_vreg hctx hat0 hinv.pc_eq
    (by dsimp only [maxRegs] at hnr; omega) hinv.r15 (hfwRegs ins.src1 (by omega)) hmem
  cases hframes : st.frames with
  | nil =>
    have hcs0 : CallStackRel ctx.m ctx.baseAddr fw [] 0 raStack := by
      simpa [hframes] using hcs
    cases hcs0
    have hdep0 : st.remDepth = ctx.m.maxDepth := by
      have := hinv.depth_eq; rw [hframes] at this; simp at this; exact this
    refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
    have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 rv := by
      rw [hms1]; dsimp only; rw [reg64_get_set_eq, bv64_ofNat_mod_u64]
    have hpin1 : PinnedOk ctx st ms1.data.regs := by
      rw [hms1]; dsimp only; exact (PinnedOk.of_inv hinv).set_scratch
    have hmem1 : JitMemInv ctx st.mem fw st.remDepth
        [(ctx.baseAddr + Int64.ofNat jitOkOff).toBitVec] ms1.data.dmem := by
      rw [hms1]; exact hmem
    clear hms1
    obtain ⟨⟨zRa, hzRa, hbvRa⟩, hmemPop⟩ := jitMemInv_pop_ra hctx
      (by simp [hdep0]; omega) hmem1
    have hrsp1 : ms1.data.regs.get64 .rsp =
        ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (0 + 1)) := by
      rw [hpin1.rsp, hframes]; rfl
    have hstep1 := step_ret hctx hat1 hpc1 (by rw [hrsp1]; exact hzRa)
    refine ev_step1 hstep1 (.done _ ?_)
    have hpcOk : Int64.ofBitVec (BitVec.ofInt 64 zRa) = ctx.baseAddr + Int64.ofNat jitOkOff := by
      rw [hbvRa, int64_ofBitVec_toBitVec]
    have hrspOk : ms1.data.regs.get64 .rsp + 8#64 =
        ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
      rw [hrsp1]; exact bv64_sub_add_8 _ _
    have hmemOk : JitMemInv ctx st.mem fw (ctx.m.maxDepth + 1) [] ms1.data.dmem := by
      rw [← hdep0]; exact hmemPop
    exact ⟨hpcOk, by dsimp only; rw [reg64_get_set_ne _ (by decide), hrax1], hinv.mem_len,
      by dsimp only; rw [reg64_get_set_ne _ (by decide), hpin1.r14],
      by dsimp only; rw [reg64_get_set_eq, hrspOk], fw, hfwLen, hmemOk⟩
  | cons fr rest =>
    have hcs1 : CallStackRel ctx.m ctx.baseAddr fw (fr :: rest) (rest.length + 1) raStack := by
      simpa [hframes] using hcs
    cases hcs1 with
    | @cons _ _ _ restRa callerFn callPc callIns
        hcfn hcpc hck hcdst hfrpc hfrLen hcfnNr hfrDst hfrRegs hcsRest =>
      have hnextGuard : GuardInv ctx.m
          { fnIdx := fr.fnIdx, pc := fr.pc, regs := setNat fr.regs fr.dstReg rv
            mem := st.mem, frames := rest, remDepth := st.remDepth + 1 } := by
        apply hpres
        simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk, hframes, rv]
      let callCur := instrStartOff ctx.m fr.fnIdx callPc + jitFuelPrefixBytes
      let cCheckOff := callCur + 15 + slotDispBytes callIns.src1
      let cAfterOff := cCheckOff + 33
      let cCallOff := cAfterOff + 11
      let cRetOff := callRetOff ctx.m fr.fnIdx callPc callIns
      have hcNextOff := (instrStartOff_bound hcfn hcpc).2.2
      have hc01 : callCur + jitInstrBytes (iLeaOff64 .rdi .r15 (slotOff callIns.src1)) =
          callCur + 3 + slotDispBytes callIns.src1 := by
        rw [jitInstrBytes_iLeaOff64_r15]; omega
      have hc02 : callCur + 3 + slotDispBytes callIns.src1 +
          jitInstrBytes (iLeaOff64 .rsi .r15 jitFrameBytes) =
          callCur + 10 + slotDispBytes callIns.src1 := by
        rw [jb_lea_rsi_r15_frame]; omega
      have hc03 : callCur + 10 + slotDispBytes callIns.src1 +
          jitInstrBytes (iMovImm32 .rcx (callIns.src2 % u32Mod)) = cCheckOff := by
        rw [jitInstrBytes_iMovImm32_rcx]; dsimp only [cCheckOff]; omega
      have hc13 : cAfterOff + 7 + 4 + 5 = cRetOff := by
        dsimp only [cRetOff, callRetOff, cAfterOff, cCheckOff, callCur]; omega
      have hmkPost : ∀ {off : Nat} {ji : JitInstr},
          AtByteOff
            [ iSubImm64 .r15 jitFrameBytes, iAddImm64 .r12 1
            , iStore64 .r15 .rax (slotOff callIns.dst) ] cRetOff off ji →
          AtByteOff (lowerMod ctx.m) 0 off ji := by
        intro off ji htail
        refine lowerMod_at_instrBody hcfn hcpc ?_
        unfold lowerInstrBodyAt; rw [hck]
        exact atByteOff_step hc01 (atByteOff_step hc02 (atByteOff_step hc03
          (atByteOff_step (by rw [jb_cmpImm0_rcx])
            (atByteOff_step (by rw [jitInstrBytes_iJccRel])
              (atByteOff_step (by rw [jb_load64_rax_rdi])
                (atByteOff_step (by rw [jb_store64_rsi_rax])
                  (atByteOff_step (by rw [jb_addImm64_rdi_8])
                    (atByteOff_step (by rw [jb_addImm64_rsi_8])
                      (atByteOff_step (by rw [jb_subImm64_rcx_1])
                        (atByteOff_step (cur' := cAfterOff)
                          (by rw [jitInstrBytes_iJmpRel])
                          (atByteOff_step (by rw [jb_addImm64_r15_frame])
                            (atByteOff_step (by rw [jb_subImm64_r12_1])
                              (atByteOff_step (cur' := cRetOff)
                                (by rw [jitInstrBytes_iCallRel]; exact hc13)
                                htail)))))))))))))
      have hat14 : AtByteOff (lowerMod ctx.m) 0 cRetOff (iSubImm64 .r15 jitFrameBytes) :=
        hmkPost atByteOff_head
      have hat15 : AtByteOff (lowerMod ctx.m) 0 (cRetOff + 7) (iAddImm64 .r12 1) :=
        hmkPost (atByteOff_step (by rw [jb_subImm64_r15_frame]) atByteOff_head)
      have hat16 : AtByteOff (lowerMod ctx.m) 0 (cRetOff + 11)
          (iStore64 .r15 .rax (slotOff fr.dstReg)) := by
        rw [← hcdst]
        exact hmkPost (atByteOff_step (by rw [jb_subImm64_r15_frame])
          (atByteOff_step (by rw [jb_addImm64_r12_1]) atByteOff_head))
      refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
      have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
      have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 rv := by
        rw [hms1]; dsimp only; rw [reg64_get_set_eq, bv64_ofNat_mod_u64]
      have hpin1 : PinnedOk ctx st ms1.data.regs := by
        rw [hms1]; dsimp only; exact (PinnedOk.of_inv hinv).set_scratch
      have hmem1 : JitMemInv ctx st.mem fw st.remDepth
          ((ctx.baseAddr + Int64.ofNat cRetOff).toBitVec :: restRa) ms1.data.dmem := by
        rw [hms1]; exact hmem
      clear hms1
      -- Step 1: RET (pops cRetOff from hardware stack)
      have hrestRaLen : restRa.length = rest.length + 1 := hcsRest.length_eq
      have hsumPop :
          ((ctx.baseAddr + Int64.ofNat cRetOff).toBitVec :: restRa).length + st.remDepth =
            ctx.m.maxDepth + 1 := by
        have hdep := hinv.depth_eq; rw [hframes, List.length_cons] at hdep
        simp only [List.length_cons, hrestRaLen]; omega
      obtain ⟨⟨zRa, hzRa, hbvRa⟩, hmemPop⟩ := jitMemInv_pop_ra hctx hsumPop hmem1
      have hrsp1 : ms1.data.regs.get64 .rsp =
          ctx.sEntry.regs.get64 .rsp -
            BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (restRa.length + 1)) := by
        rw [hpin1.rsp, hframes, List.length_cons, hrestRaLen]
      have hstep1 := step_ret hctx hat1 hpc1 (by rw [hrsp1]; exact hzRa)
      refine ev_step1_bind hstep1 fun ms2 hms2 => ?_
      have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat cRetOff := by
        rw [hms2]; dsimp only; rw [hbvRa, int64_ofBitVec_toBitVec]
      have hrax2 : ms2.data.regs.get64 .rax = BitVec.ofNat 64 rv := by
        rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax1]
      have hrbx2 : ms2.data.regs.get64 .rbx = ctx.arenaBase := by
        rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin1.rbx]
      have hrbp2 : ms2.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
        rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin1.rbp]
      have hr12_2 : ms2.data.regs.get64 .r12 = BitVec.ofNat 64 st.remDepth := by
        rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin1.r12]
      have hr13_2 : ms2.data.regs.get64 .r13 =
          ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
        rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin1.r13]
      have hr14_2 : ms2.data.regs.get64 .r14 = ctx.frameBase := by
        rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin1.r14]
      have hr15_2 : ms2.data.regs.get64 .r15 =
          ctx.frameBase + BitVec.ofNat 64
            (jitFrameHdrBytes + jitFrameBytes * (rest.length + 1)) := by
        rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin1.r15, hframes,
          List.length_cons]
      have hrsp2 : ms2.data.regs.get64 .rsp =
          ctx.sEntry.regs.get64 .rsp -
            BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (rest.length + 1)) := by
        rw [hms2]; dsimp only; rw [reg64_get_set_eq, hrsp1, hrestRaLen]
        have h8 : jitSavedRegsBytes + 8 * (rest.length + 1 + 1) =
            (jitSavedRegsBytes + 8 * (rest.length + 1)) + 8 := by omega
        rw [h8, bv64_sub_add_8]
      have hmem2 : JitMemInv ctx st.mem fw (st.remDepth + 1) restRa ms2.data.dmem := by
        rw [hms2]; exact hmemPop
      clear hms2
      -- Step 14: SUB r15, jitFrameBytes
      have hstep14 := step_subImm64 hctx hat14 hpc2
      rw [jb_subImm64_r15_frame] at hstep14
      refine ev_step1_flags_bind hstep14 fun ms3 _ hms3 => ?_
      have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (cRetOff + 7) := by rw [hms3]
      have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 rv := by
        rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax2]
      have hrbx3 : ms3.data.regs.get64 .rbx = ctx.arenaBase := by
        rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx2]
      have hrbp3 : ms3.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
        rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbp2]
      have hr12_3 : ms3.data.regs.get64 .r12 = BitVec.ofNat 64 st.remDepth := by
        rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr12_2]
      have hr13_3 : ms3.data.regs.get64 .r13 =
          ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
        rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr13_2]
      have hr14_3 : ms3.data.regs.get64 .r14 = ctx.frameBase := by
        rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr14_2]
      have hr15_3 : ms3.data.regs.get64 .r15 =
          ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * rest.length) := by
        rw [hms3]; dsimp only; rw [reg64_get_set_eq, hr15_2]
        have hsum : jitFrameHdrBytes + jitFrameBytes * (rest.length + 1) =
            (jitFrameHdrBytes + jitFrameBytes * rest.length) + jitFrameBytes := by
          dsimp only [jitFrameHdrBytes, jitFrameBytes]; omega
        rw [hsum, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      have hrsp3 : ms3.data.regs.get64 .rsp =
          ctx.sEntry.regs.get64 .rsp -
            BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (rest.length + 1)) := by
        rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsp2]
      have hmem3 : JitMemInv ctx st.mem fw (st.remDepth + 1) restRa ms3.data.dmem := by
        rw [hms3]; exact hmem2
      clear hms3
      -- Step 15: ADD r12, 1
      have hstep15 := step_addImm64 hctx hat15 hpc3
      rw [jb_addImm64_r12_1] at hstep15
      refine ev_step1_flags_bind hstep15 fun ms4 _ hms4 => ?_
      have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (cRetOff + 11) := by rw [hms4]
      have hrax4 : ms4.data.regs.get64 .rax = BitVec.ofNat 64 rv := by
        rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax3]
      have hrbx4 : ms4.data.regs.get64 .rbx = ctx.arenaBase := by
        rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx3]
      have hrbp4 : ms4.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
        rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbp3]
      have hr12_4 : ms4.data.regs.get64 .r12 = BitVec.ofNat 64 (st.remDepth + 1) := by
        rw [hms4]; dsimp only; rw [reg64_get_set_eq, hr12_3, ← BitVec.ofNat_add]
      have hr13_4 : ms4.data.regs.get64 .r13 =
          ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
        rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr13_3]
      have hr14_4 : ms4.data.regs.get64 .r14 = ctx.frameBase := by
        rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr14_3]
      have hr15_4 : ms4.data.regs.get64 .r15 =
          ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * rest.length) := by
        rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr15_3]
      have hrsp4 : ms4.data.regs.get64 .rsp =
          ctx.sEntry.regs.get64 .rsp -
            BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (rest.length + 1)) := by
        rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsp3]
      have hmem4 : JitMemInv ctx st.mem fw (st.remDepth + 1) restRa ms4.data.dmem := by
        rw [hms4]; exact hmem3
      clear hms4
      -- Step 16: MOV [r15 + slotOff fr.dstReg], rax
      let dstSlot := jitFrameHdrWords + jitFrameWords * rest.length + fr.dstReg
      have hdstLt : dstSlot < fw.length := by
        rw [hfwLen]; unfold jitFrameBufWords
        dsimp only [dstSlot, jitFrameHdrWords, jitFrameWords, maxRegs] at *
        have hdep := hinv.depth_eq; rw [hframes, List.length_cons] at hdep
        have := Nat.mul_le_mul_left 256 (show rest.length ≤ ctx.m.maxDepth by omega)
        omega
      obtain ⟨⟨zDst, hzDst⟩, hmemSt⟩ :=
        jitMemInv_store_frame (idx := dstSlot) (BitVec.ofNat 64 rv) hmem4 hdstLt
      have hdstAddr : ms4.data.regs.get64 .r15 + BitVec.ofNat 64 (slotOff fr.dstReg) =
          ctx.frameBase + BitVec.ofNat 64 (8 * dstSlot) := by
        rw [hr15_4, slotOff_eq_of_lt (by dsimp only [maxRegs] at hcfnNr; omega)]
        exact frameSlot_addr ctx.frameBase rest.length fr.dstReg
      have hstep16 := step_store64 hctx hat16 hpc4 (by rw [hdstAddr]; exact hzDst)
      rw [jitInstrBytes_iStore64_r15] at hstep16
      have hpcEnd : cRetOff + 11 + (3 + slotDispBytes fr.dstReg) =
          instrStartOff ctx.m fr.fnIdx fr.pc := by
        rw [hfrpc, hcNextOff, ← hcdst]
        dsimp only [cRetOff, callRetOff, instrX64Bytes, instrBodyX64Bytes, callCur]
        rw [hck]; dsimp only; omega
      refine ev_step1 hstep16 (.done _ ?_)
      have hmemFinal : JitMemInv ctx st.mem (fw.set dstSlot (BitVec.ofNat 64 rv))
          (st.remDepth + 1) restRa
          (Mem.storeInt ms4.data.dmem
            (ms4.data.regs.get64 .r15 + BitVec.ofNat 64 (slotOff fr.dstReg)) 8
            (ms4.data.regs.get64 .rax).toInt) := by
        rw [hdstAddr, hrax4]; exact hmemSt
      have hfwFuel' : (fw.set dstSlot (BitVec.ofNat 64 rv))[1]? = some (BitVec.ofNat 64 fuel) := by
        rw [List.getElem?_set_ne (by dsimp only [dstSlot, jitFrameHdrWords]; omega)]; exact hfwFuel
      refine ⟨hnextGuard, by dsimp only; rw [hpcEnd], hinv.mem_len, hinv.fuel_lt, hrbx4, hrbp4,
        hr12_4, hr13_4, hr14_4, hr15_4, hrsp4,
        by dsimp only; have := hinv.depth_eq; rw [hframes, List.length_cons] at this; omega,
        fw.set dstSlot (BitVec.ofNat 64 rv), restRa, by rw [List.length_set]; exact hfwLen,
        hfwFuel', ?_, ?_, hmemFinal⟩
      · intro r hr
        rw [setNat_length] at hr
        by_cases heq : r = fr.dstReg
        · subst heq
          rw [List.getElem?_set_self hdstLt, nthNat_setNat_eq fr.regs fr.dstReg rv (by omega)]
        · rw [List.getElem?_set_ne (by dsimp only [dstSlot]; omega),
            nthNat_setNat_ne fr.regs fr.dstReg r rv (Ne.symm heq)]
          exact hfrRegs r hr
      · exact hcsRest.mono_hi (fun i hi => List.getElem?_set_ne (by dsimp only [dstSlot]; omega))

/-! ## 4. SFI Guards & Trap (`checkMem`, `checkDepth`, `trap`) -/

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
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  simp only [instrValidRaw, hk, Nat.ble_eq] at hval
  have hnextOff := (instrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  have hraSum : raStack.length + st.remDepth = ctx.m.maxDepth + 1 := by
    rw [hcs.length_eq]; have := hinv.depth_eq; omega
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let wEff := if ins.imm < u32Mod then ins.imm else maxArenaLen + 1
  have hwEffLt : wEff < u32Mod := by
    dsimp only [wEff, u32Mod, maxArenaLen]; split <;> omega
  let j0 := iLoad64 .rax .r15 (slotOff ins.src1)
  let j1 := iMovImm32 .rdx wEff
  let j2 := iMovReg64 .rcx .rbp
  let j3 := iSubReg64 .rcx .rdx
  let j4 := iJccRel .c jitTrapOff
  let j5 := iCmpReg64 .rcx .rax
  let j6 := iJccRel .c jitTrapOff
  have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ins = [j0, j1, j2, j3, j4, j5, j6] := by
    unfold lowerInstrBodyAt; rw [hk]
  let o1 := cur + jitInstrBytes j0
  let o2 := o1 + jitInstrBytes j1
  let o3 := o2 + jitInstrBytes j2
  let o4 := o3 + jitInstrBytes j3
  let o5 := o4 + jitInstrBytes j4
  let o6 := o5 + jitInstrBytes j5
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 o1 j1 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hat2 : AtByteOff (lowerMod ctx.m) 0 o2 j2 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
  have hat3 : AtByteOff (lowerMod ctx.m) 0 o3 j3 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
  have hat4 : AtByteOff (lowerMod ctx.m) 0 o4 j4 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))
  have hat5 : AtByteOff (lowerMod ctx.m) 0 o5 j5 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_tail (atByteOff_tail (atByteOff_tail
        (atByteOff_tail (atByteOff_tail atByteOff_head)))))
  have hat6 : AtByteOff (lowerMod ctx.m) 0 o6 j6 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_tail (atByteOff_tail (atByteOff_tail
        (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))))
  have hlenSum : o6 + jitInstrBytes j6 = instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff]; unfold instrX64Bytes
    rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ins, hlow]
    dsimp only [o6, o5, o4, o3, o2, o1, cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]
  have hiff := inBounds_wEff_iff (arenaLen := ctx.arenaLen)
    (addr := nthNat st.regs ins.src1) (w := ins.imm) hctx.arena_le
  have harenaLt64 : ctx.arenaLen < 2 ^ 64 := by
    have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
  have hwEffLt64 : wEff < 2 ^ 64 := by dsimp only [u32Mod] at hwEffLt; omega
  have hdiffEq : (BitVec.ofNat 64 ctx.arenaLen - BitVec.ofNat 64 wEff).toNat =
      if wEff ≤ ctx.arenaLen then ctx.arenaLen - wEff else 2 ^ 64 + ctx.arenaLen - wEff := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt harenaLt64, Nat.mod_eq_of_lt hwEffLt64]
    split <;> omega
  -- Shared 4-instruction prefix (`j0..j3`): rax := addr, rdx := wEff, rcx := arenaLen - wEff
  let execPrefix :
      ∀ {P : MachineState → Prop},
        (∀ ms4 : MachineState,
          ms4.pc = ctx.baseAddr + Int64.ofNat o4 →
          ms4.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs ins.src1) →
          ms4.data.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen - BitVec.ofNat 64 wEff →
          ms4.data.status = x64SubFlags (BitVec.ofNat 64 ctx.arenaLen) (BitVec.ofNat 64 wEff) →
          PinnedOk ctx st ms4.data.regs →
          JitMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem →
          Eventually (byteStep1 ctx.img ctx.baseAddr) P ms4) →
        Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
    intro P hcont
    refine ev_step1_bind (step_load_vreg hctx hat0 hinv.pc_eq
      (by dsimp only [maxRegs] at hnr; omega) hinv.r15 (hfwRegs ins.src1 (by omega)) hmem)
      fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat o1 := by rw [hms1]
    have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs ins.src1) := by
      rw [hms1]; dsimp only; rw [reg64_get_set_eq]
    have hpin1 : PinnedOk ctx st ms1.data.regs := by
      rw [hms1]; dsimp only; exact (PinnedOk.of_inv hinv).set_scratch
    have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by
      rw [hms1]; exact hmem
    clear hms1
    refine ev_step1_bind (step_movImm32 hctx hat1 hpc1) fun ms2 hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat o2 := by rw [hms2]
    have hrax2 : ms2.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs ins.src1) := by
      rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax1]
    have hrdx2 : ms2.data.regs.get64 .rdx = BitVec.ofNat 64 wEff := by
      rw [hms2]; dsimp only; rw [reg64_get_set_eq, Nat.mod_eq_of_lt hwEffLt]
    have hpin2 : PinnedOk ctx st ms2.data.regs := by
      rw [hms2]; dsimp only; exact hpin1.set_scratch
    have hmem2 : JitMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem := by
      rw [hms2]; exact hmem1
    clear hms2
    refine ev_step1_bind (step_movReg64 hctx hat2 hpc2) fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat o3 := by rw [hms3]
    have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs ins.src1) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax2]
    have hrdx3 : ms3.data.regs.get64 .rdx = BitVec.ofNat 64 wEff := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx2]
    have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq, hpin2.rbp]
    have hpin3 : PinnedOk ctx st ms3.data.regs := by
      rw [hms3]; dsimp only; exact hpin2.set_scratch
    have hmem3 : JitMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by
      rw [hms3]; exact hmem2
    clear hms3
    refine ev_step1_bind (step_subReg64 hctx hat3 hpc3) fun ms4 hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat o4 := by rw [hms4]
    have hrax4 : ms4.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs ins.src1) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax3]
    have hrcx4 : ms4.data.regs.get64 .rcx =
        BitVec.ofNat 64 ctx.arenaLen - BitVec.ofNat 64 wEff := by
      rw [hms4]; dsimp only; rw [reg64_get_set_eq, hrcx3, hrdx3]
    have hst4 : ms4.data.status =
        x64SubFlags (BitVec.ofNat 64 ctx.arenaLen) (BitVec.ofNat 64 wEff) := by
      rw [hms4]; dsimp only; rw [hrcx3, hrdx3]
    have hpin4 : PinnedOk ctx st ms4.data.regs := by
      rw [hms4]; dsimp only; exact hpin3.set_scratch
    have hmem4 : JitMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem := by
      rw [hms4]; exact hmem3
    exact hcont ms4 hpc4 hrax4 hrcx4 hst4 hpin4 hmem4
  split
  · rename_i hokB
    rw [hinv.mem_len] at hokB
    have ⟨hle1, hle2⟩ := hiff.mpr hokB
    have hnextGuard : GuardInv ctx.m { st with pc := st.pc + 1 } := by
      apply hpres
      rw [← hinv.mem_len] at hokB
      simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk, hokB]
    refine execPrefix fun ms4 hpc4 hrax4 hrcx4 hst4 hpin4 hmem4 => ?_
    have hcf1 : CondCode.c.interp ms4.data.status = false := by
      rw [hst4]
      simp only [CondCode.interp, x64SubFlags_cf_iff, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt harenaLt64, Nat.mod_eq_of_lt hwEffLt64]
      exact decide_eq_false (by omega)
    have hstep4 := step_jccRel hctx hat4 hpc4
    rw [hcf1] at hstep4; simp only [Bool.false_eq_true, ↓reduceIte] at hstep4
    refine ev_step1 hstep4 ?_
    refine ev_step1_bind (step_cmpReg64 hctx hat5
      (ms := { data := ms4.data, pc := ctx.baseAddr + Int64.ofNat o5 }) rfl) fun ms6 hms6 => ?_
    have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat o6 := by rw [hms6]
    have hdiff : (BitVec.ofNat 64 ctx.arenaLen - BitVec.ofNat 64 wEff).toNat =
        ctx.arenaLen - wEff := by rw [hdiffEq, ite_eq_left hle1]
    have hcf2 : CondCode.c.interp ms6.data.status = false := by
      rw [hms6]; dsimp only; rw [hrcx4, hrax4]
      simp only [CondCode.interp, x64SubFlags_cf_iff, hdiff, BitVec.toNat_ofNat]
      exact decide_eq_false (by dsimp only [u64Mod] at hle2; omega)
    have hstep6 := step_jccRel hctx hat6 hpc6
    rw [hcf2] at hstep6; simp only [Bool.false_eq_true, ↓reduceIte] at hstep6
    refine ev_step1 hstep6 (.done _ ?_)
    have hpin6 : PinnedOk ctx st ms6.data.regs := by rw [hms6]; exact hpin4
    have hmem6 : JitMemInv ctx st.mem fw st.remDepth raStack ms6.data.dmem := by
      rw [hms6]; exact hmem4
    exact ⟨hnextGuard, by dsimp only; rw [hlenSum], hinv.mem_len, hinv.fuel_lt, hpin6.rbx,
      hpin6.rbp, hpin6.r12, hpin6.r13, hpin6.r14, hpin6.r15, hpin6.rsp, hinv.depth_eq,
      fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem6⟩
  · rename_i hfailB
    rw [hinv.mem_len] at hfailB
    have hnot : ¬ (wEff ≤ ctx.arenaLen ∧ nthNat st.regs ins.src1 % u64Mod ≤ ctx.arenaLen - wEff) :=
      fun h => hfailB (hiff.mp h)
    refine execPrefix fun ms4 hpc4 hrax4 hrcx4 hst4 hpin4 hmem4 => ?_
    by_cases hle1 : wEff ≤ ctx.arenaLen
    · have hle2F : ¬ nthNat st.regs ins.src1 % u64Mod ≤ ctx.arenaLen - wEff :=
        fun h => hnot ⟨hle1, h⟩
      have hcf1 : CondCode.c.interp ms4.data.status = false := by
        rw [hst4]
        simp only [CondCode.interp, x64SubFlags_cf_iff, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt harenaLt64, Nat.mod_eq_of_lt hwEffLt64]
        exact decide_eq_false (by omega)
      have hstep4 := step_jccRel hctx hat4 hpc4
      rw [hcf1] at hstep4; simp only [Bool.false_eq_true, ↓reduceIte] at hstep4
      refine ev_step1 hstep4 ?_
      refine ev_step1_bind (step_cmpReg64 hctx hat5
        (ms := { data := ms4.data, pc := ctx.baseAddr + Int64.ofNat o5 }) rfl) fun ms6 hms6 => ?_
      have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat o6 := by rw [hms6]
      have hdiff : (BitVec.ofNat 64 ctx.arenaLen - BitVec.ofNat 64 wEff).toNat =
          ctx.arenaLen - wEff := by rw [hdiffEq, ite_eq_left hle1]
      have hcf2 : CondCode.c.interp ms6.data.status = true := by
        rw [hms6]; dsimp only; rw [hrcx4, hrax4]
        simp only [CondCode.interp, x64SubFlags_cf_iff, hdiff, BitVec.toNat_ofNat]
        exact decide_eq_true (by dsimp only [u64Mod] at hle2F; omega)
      have hstep6 := step_jccRel hctx hat6 hpc6
      rw [hcf2] at hstep6; simp only [↓reduceIte] at hstep6
      refine ev_step1 hstep6 (.done _ ?_)
      have hpin6 : PinnedOk ctx st ms6.data.regs := by rw [hms6]; exact hpin4
      have hmem6 : JitMemInv ctx st.mem fw st.remDepth raStack ms6.data.dmem := by
        rw [hms6]; exact hmem4
      exact ⟨rfl, hpin6.r13, hpin6.r14, st.mem, fw, st.remDepth, raStack,
        hinv.mem_len, hfwLen, hraSum, hmem6⟩
    · have hcf1 : CondCode.c.interp ms4.data.status = true := by
        rw [hst4]
        simp only [CondCode.interp, x64SubFlags_cf_iff, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt harenaLt64, Nat.mod_eq_of_lt hwEffLt64]
        exact decide_eq_true (by omega)
      have hstep4 := step_jccRel hctx hat4 hpc4
      rw [hcf1] at hstep4; simp only [↓reduceIte] at hstep4
      refine ev_step1 hstep4 (.done _ ?_)
      exact ⟨rfl, hpin4.r13, hpin4.r14, st.mem, fw, st.remDepth, raStack,
        hinv.mem_len, hfwLen, hraSum, hmem4⟩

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
  have hnextOff := (instrStartOff_bound hf hi).2.2
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let j0 := iCmpImm0 .r12
  let j1 := iJccRel .z jitTrapOff
  have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ins = [j0, j1] := by
    unfold lowerInstrBodyAt; rw [hk]
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hlenSum : cur + jitInstrBytes j0 + jitInstrBytes j1 =
      instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff]; unfold instrX64Bytes
    rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ins, hlow]
    dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]; try rfl
  have hmd := (jitModuleOk_header hctx.mod_ok).2.1
  have hdep := hinv.depth_eq
  dsimp only [maxAllowedDepth] at hmd
  split
  · rename_i hok
    have hpos : 1 ≤ st.remDepth := Nat.ble_eq.mp hok
    have hnextGuard : GuardInv ctx.m { st with pc := st.pc + 1 } := by
      apply hpres; simp [stepUnchecked, hf, hi, stepUncheckedInstr, hk, hok]
    refine ev_step1_bind (step_cmpImm0 hctx hat0 hinv.pc_eq) fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
    have hzf : CondCode.z.interp ms1.data.status = false := by
      rw [hms1]; dsimp only
      simp only [CondCode.interp, x64SubFlags_zf_iff, hinv.r12]
      apply decide_eq_false
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn; omega
    have hstep1 := step_jccRel hctx hat1 hpc1
    rw [hzf] at hstep1; simp only [Bool.false_eq_true, ↓reduceIte] at hstep1
    refine ev_step1 hstep1 (.done _ ?_)
    have hpin1 : PinnedOk ctx st ms1.data.regs := by
      rw [hms1]; dsimp only; exact PinnedOk.of_inv hinv
    have hfw1 : ∃ (fw raStack : List (BitVec 64)),
        fw.length = jitFrameBufWords ctx.m.maxDepth ∧
        fw[1]? = some (BitVec.ofNat 64 fuel) ∧
        (∀ r < st.regs.length,
          fw[jitFrameHdrWords + jitFrameWords * st.frames.length + r]? =
            some (BitVec.ofNat 64 (nthNat st.regs r))) ∧
        CallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length raStack ∧
        JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by
      rw [hms1]; exact hinv.fw_ex
    exact ⟨hnextGuard, by dsimp only; rw [hlenSum], hinv.mem_len, hinv.fuel_lt, hpin1.rbx,
      hpin1.rbp, hpin1.r12, hpin1.r13, hpin1.r14, hpin1.r15, hpin1.rsp, hinv.depth_eq, hfw1⟩
  · rename_i hfail
    have hz : st.remDepth = 0 := by
      cases h : st.remDepth with
      | zero => rfl
      | succ k => exact absurd (Nat.ble_eq.mpr (by omega) : Nat.ble 1 (k + 1) = true) (h ▸ hfail)
    obtain ⟨fw, raStack, hfwLen, _, _, hcs, hmem⟩ := hinv.fw_ex
    have hraSum : raStack.length + st.remDepth = ctx.m.maxDepth + 1 := by
      rw [hcs.length_eq]; omega
    refine ev_step1_bind (step_cmpImm0 hctx hat0 hinv.pc_eq) fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
    have hzf : CondCode.z.interp ms1.data.status = true := by
      rw [hms1]; dsimp only
      simp only [CondCode.interp, x64SubFlags_zf_iff, hinv.r12, hz]; decide
    have hstep1 := step_jccRel hctx hat1 hpc1
    rw [hzf] at hstep1; simp only [↓reduceIte] at hstep1
    refine ev_step1 hstep1 (.done _ ?_)
    have hpin1 : PinnedOk ctx st ms1.data.regs := by
      rw [hms1]; dsimp only; exact PinnedOk.of_inv hinv
    have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by
      rw [hms1]; exact hmem
    exact ⟨rfl, hpin1.r13, hpin1.r14, st.mem, fw, st.remDepth, raStack,
      hinv.mem_len, hfwLen, hraSum, hmem1⟩

private theorem sim_trap {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .trap) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (JitAtTrap ctx) ms := by
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur (iJmpRel cur jitTrapOff) :=
    lowerMod_at_instrBody hf hi (by unfold lowerInstrBodyAt; rw [hk]; exact atByteOff_head)
  obtain ⟨fw, raStack, hfwLen, _, _, hcs, hmem⟩ := hinv.fw_ex
  have hraSum : raStack.length + st.remDepth = ctx.m.maxDepth + 1 := by
    rw [hcs.length_eq]; have := hinv.depth_eq; omega
  refine ev_step1 (step_jmpRel hctx hat0 hinv.pc_eq) (.done _ ?_)
  exact ⟨rfl, hinv.r13, hinv.r14, st.mem, fw, st.remDepth, raStack,
    hinv.mem_len, hfwLen, hraSum, hmem⟩

/-! ## 5. Complete Single-Step Simulation Theorem (`sim_stepUnchecked`) -/

/-- **Complete 30-Opcode Single-Step Simulation (`sim_stepUnchecked`):**
From any valid `JitStateInv ctx st ms`, executing the lowered x86-64 instructions under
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

/-! ## 6. Runtime Fuel Check/Decrement Prefix (`sim_fuel_zero`, `sim_fuel_succ`) -/

private theorem jb_load64_rax_r14_8 : jitInstrBytes (iLoad64 .rax .r14 8) = 4 := rfl
private theorem jb_cmpImm0_rax : jitInstrBytes (iCmpImm0 .rax) = 4 := rfl
private theorem jb_subImm64_rax_1 : jitInstrBytes (iSubImm64 .rax 1) = 4 := rfl
private theorem jb_store64_r14_rax_8 : jitInstrBytes (iStore64 .r14 .rax 8) = 4 := rfl

private theorem callStackRel_set_hdr {m : FlatMod0} {baseAddr : Int64} {fw : List (BitVec 64)}
    {frames : List Frame} {d : Nat} {raStack : List (BitVec 64)} {v : BitVec 64}
    (h : CallStackRel m baseAddr fw frames d raStack) :
    CallStackRel m baseAddr (fw.set 1 v) frames d raStack := by
  induction h with
  | nil => exact .nil
  | @cons fr rest d' restRa fn callPc callIns
      hfn hpc hop hdst hfrpc hrl hmax hdl hregs _ ih =>
    refine .cons hfn hpc hop hdst hfrpc hrl hmax hdl ?_ ih
    intro r hr
    rw [List.getElem?_set_ne (by dsimp only [jitFrameHdrWords]; omega)]
    exact hregs r hr

/-- When `fuel = 0`, the 22-byte fuel prefix reads `[R14 + 8] = 0` and jumps to `L_oof`. -/
theorem sim_fuel_zero {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {ms : MachineState}
    (hinv : JitStateInv ctx st 0 ms) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (JitAtOof ctx) ms := by
  obtain ⟨fn, ins, hf, hi, _, _, _, _⟩ := hinv.guard
  obtain ⟨fw, raStack, hfwLen, hfwFuel, _, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartOff ctx.m st.fnIdx st.pc
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur (iLoad64 .rax .r14 8) :=
    lowerMod_at_instrPrefix hf hi (by unfold lowerFuelPrefix; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + 4) (iCmpImm0 .rax) :=
    lowerMod_at_instrPrefix hf hi (by
      unfold lowerFuelPrefix
      exact atByteOff_step (by rw [jb_load64_rax_r14_8]) atByteOff_head)
  have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + 8) (iJccRel .z jitOofOff) :=
    lowerMod_at_instrPrefix hf hi (by
      unfold lowerFuelPrefix
      exact atByteOff_step (by rw [jb_load64_rax_r14_8])
        (atByteOff_step (by rw [jb_cmpImm0_rax]) atByteOff_head))
  have h1Lt : 1 < fw.length := (List.getElem?_eq_some_iff.mp hfwFuel).1
  have h1Val : fw[1] = 0#64 := (List.getElem?_eq_some_iff.mp hfwFuel).2
  obtain ⟨z1, hz1, hbv1⟩ := jitMemInv_load_frame hmem h1Lt
  have haddr1 : ms.data.regs.get64 .r14 + BitVec.ofNat 64 8 =
      ctx.frameBase + BitVec.ofNat 64 (8 * 1) := by rw [hinv.r14]
  have hstep0 := step_load64 hctx hat0 hinv.pc_eq (by rw [haddr1]; exact hz1)
  rw [jb_load64_rax_r14_8, hbv1, h1Val] at hstep0
  refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + 4) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = 0#64 := by
    rw [hms1]; dsimp only; exact reg64_get_set_eq _ _ _
  have hr13_1 : ms1.data.regs.get64 .r13 =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hms1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hinv.r13]
  have hr14_1 : ms1.data.regs.get64 .r14 = ctx.frameBase := by
    rw [hms1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hinv.r14]
  have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  have hstep1 := step_cmpImm0 hctx hat1 hpc1
  rw [jb_cmpImm0_rax] at hstep1
  refine ev_step1_bind hstep1 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + 8) := by rw [hms2]
  have hzf : CondCode.z.interp ms2.data.status = true := by
    rw [hms2]; dsimp only; simp only [CondCode.interp, x64SubFlags_zf_iff, hrax1]; decide
  have hstep2 := step_jccRel hctx hat2 hpc2
  rw [hzf] at hstep2; simp only [↓reduceIte] at hstep2
  refine ev_step1 hstep2 (.done _ ?_)
  have hraSum : raStack.length + st.remDepth = ctx.m.maxDepth + 1 := by
    rw [hcs.length_eq]; have := hinv.depth_eq; omega
  exact ⟨rfl, by rw [hms2]; exact hr13_1, by rw [hms2]; exact hr14_1,
    st.mem, fw, st.remDepth, raStack, hinv.mem_len, hfwLen, hraSum, by rw [hms2]; exact hmem1⟩

/-- When `fuel = k + 1`, the 22-byte fuel prefix reads `[R14 + 8] = k + 1`, skips `L_oof`,
decrements to `k`, stores `[R14 + 8] := k`, and lands at `JitBodyInv ctx st k`. -/
theorem sim_fuel_succ {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fuel : Nat}
    {ms : MachineState} (hinv : JitStateInv ctx st (fuel + 1) ms) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (JitBodyInv ctx st fuel) ms := by
  obtain ⟨fn, ins, hf, hi, _, _, _, _⟩ := hinv.guard
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartOff ctx.m st.fnIdx st.pc
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur (iLoad64 .rax .r14 8) :=
    lowerMod_at_instrPrefix hf hi (by unfold lowerFuelPrefix; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + 4) (iCmpImm0 .rax) :=
    lowerMod_at_instrPrefix hf hi (by
      unfold lowerFuelPrefix
      exact atByteOff_step (by rw [jb_load64_rax_r14_8]) atByteOff_head)
  have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + 8) (iJccRel .z jitOofOff) :=
    lowerMod_at_instrPrefix hf hi (by
      unfold lowerFuelPrefix
      exact atByteOff_step (by rw [jb_load64_rax_r14_8])
        (atByteOff_step (by rw [jb_cmpImm0_rax]) atByteOff_head))
  have hat3 : AtByteOff (lowerMod ctx.m) 0 (cur + 14) (iSubImm64 .rax 1) :=
    lowerMod_at_instrPrefix hf hi (by
      unfold lowerFuelPrefix
      exact atByteOff_step (by rw [jb_load64_rax_r14_8])
        (atByteOff_step (by rw [jb_cmpImm0_rax])
          (atByteOff_step (by rw [jitInstrBytes_iJccRel]) atByteOff_head)))
  have hat4 : AtByteOff (lowerMod ctx.m) 0 (cur + 18) (iStore64 .r14 .rax 8) :=
    lowerMod_at_instrPrefix hf hi (by
      unfold lowerFuelPrefix
      exact atByteOff_step (by rw [jb_load64_rax_r14_8])
        (atByteOff_step (by rw [jb_cmpImm0_rax])
          (atByteOff_step (by rw [jitInstrBytes_iJccRel])
            (atByteOff_step (by rw [jb_subImm64_rax_1]) atByteOff_head))))
  have h1Lt : 1 < fw.length := (List.getElem?_eq_some_iff.mp hfwFuel).1
  have h1Val : fw[1] = BitVec.ofNat 64 (fuel + 1) := (List.getElem?_eq_some_iff.mp hfwFuel).2
  have hfuelLt : fuel < u64Mod := by have := hinv.fuel_lt; omega
  have hpin0 : PinnedOk ctx st ms.data.regs :=
    ⟨hinv.rbx, hinv.rbp, hinv.r12, hinv.r13, hinv.r14, hinv.r15, hinv.rsp⟩
  obtain ⟨z1, hz1, hbv1⟩ := jitMemInv_load_frame hmem h1Lt
  have haddr1 : ms.data.regs.get64 .r14 + BitVec.ofNat 64 8 =
      ctx.frameBase + BitVec.ofNat 64 (8 * 1) := by rw [hinv.r14]
  -- Step 0: MOV rax, [r14 + 8]
  have hstep0 := step_load64 hctx hat0 hinv.pc_eq (by rw [haddr1]; exact hz1)
  rw [jb_load64_rax_r14_8, hbv1, h1Val] at hstep0
  refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + 4) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (fuel + 1) := by
    rw [hms1]; dsimp only; exact reg64_get_set_eq _ _ _
  have hpin1 : PinnedOk ctx st ms1.data.regs := by rw [hms1]; dsimp only; exact hpin0.set_scratch
  have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  -- Step 1: CMP rax, 0
  have hstep1 := step_cmpImm0 hctx hat1 hpc1
  rw [jb_cmpImm0_rax] at hstep1
  refine ev_step1_bind hstep1 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + 8) := by rw [hms2]
  have hzf : CondCode.z.interp ms2.data.status = false := by
    rw [hms2]; dsimp only; simp only [CondCode.interp, x64SubFlags_zf_iff, hrax1]
    apply decide_eq_false
    intro h; have hn := congrArg BitVec.toNat h
    have hfl := hinv.fuel_lt; dsimp only [u64Mod] at hfl
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfl] at hn; omega
  -- Step 2: JZ L_oof (not taken)
  have hstep2 := step_jccRel hctx hat2 hpc2
  rw [hzf, jitInstrBytes_iJccRel] at hstep2; simp only [Bool.false_eq_true, ↓reduceIte] at hstep2
  refine ev_step1 hstep2 ?_
  -- Step 3: SUB rax, 1
  have hstep3 := step_subImm64 hctx hat3
    (ms := { data := ms2.data, pc := ctx.baseAddr + Int64.ofNat (cur + 14) }) rfl
  rw [jb_subImm64_rax_1] at hstep3
  refine ev_step1_flags_bind hstep3 fun ms3 _ hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (cur + 18) := by rw [hms3]
  have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 fuel := by
    rw [hms3]; dsimp only; rw [reg64_get_set_eq, hms2]; dsimp only; rw [hrax1]
    apply BitVec.eq_of_toNat_eq
    have hfl := hinv.fuel_lt; dsimp only [u64Mod] at hfl
    dsimp only [Width.bits]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfl,
      Nat.mod_eq_of_lt (by omega : fuel < 2 ^ 64), show (1 : Nat) % 2 ^ 64 = 1 from rfl]
    omega
  have hpin3 : PinnedOk ctx st ms3.data.regs := by
    rw [hms3]; dsimp only; rw [hms2]; dsimp only; exact hpin1.set_scratch
  have hmem3 : JitMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by
    rw [hms3]; dsimp only; rw [hms2]; exact hmem1
  clear hms2 hms3
  -- Step 4: MOV [r14 + 8], rax
  obtain ⟨⟨zSt, hzSt⟩, hmemSt⟩ :=
    jitMemInv_store_frame (idx := 1) (BitVec.ofNat 64 fuel) hmem3 h1Lt
  have haddr3 : ms3.data.regs.get64 .r14 + BitVec.ofNat 64 8 =
      ctx.frameBase + BitVec.ofNat 64 (8 * 1) := by rw [hpin3.r14]
  have hstep4 := step_store64 hctx hat4 hpc3 (by rw [haddr3]; exact hzSt)
  rw [jb_store64_r14_rax_8] at hstep4
  refine ev_step1 hstep4 (.done _ ?_)
  have hmem4 : JitMemInv ctx st.mem (fw.set 1 (BitVec.ofNat 64 fuel)) st.remDepth raStack
      (Mem.storeInt ms3.data.dmem (ms3.data.regs.get64 .r14 + BitVec.ofNat 64 8) 8
        (ms3.data.regs.get64 .rax).toInt) := by
    rw [haddr3, hrax3]; exact hmemSt
  refine ⟨hinv.guard, rfl, hinv.mem_len, hfuelLt, hpin3.rbx, hpin3.rbp, hpin3.r12, hpin3.r13,
    hpin3.r14, hpin3.r15, hpin3.rsp, hinv.depth_eq, fw.set 1 (BitVec.ofNat 64 fuel), raStack,
    by rw [List.length_set]; exact hfwLen, List.getElem?_set_self h1Lt, ?_,
    callStackRel_set_hdr hcs, hmem4⟩
  intro r hr
  rw [List.getElem?_set_ne (by dsimp only [jitFrameHdrWords]; omega)]
  exact hfwRegs r hr

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64
