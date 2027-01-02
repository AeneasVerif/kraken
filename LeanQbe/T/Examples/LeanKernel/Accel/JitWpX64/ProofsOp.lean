/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.StepRules

/-!
# Mode-V Zero-SFI, Zero-Fuel x86-64 Single-Step Simulation (`JitWpX64.ProofsOp`)

Proves the unified single-step theorem `sim_wp_step` for ALL 30 `LQB0` opcodes (`0..29`) directly
against `InterpSpec.stepMod0`:
- Zero `sfiWrap`, zero `GuardInv`, zero fuel prefix.
- `op 27` (`checkMem`) and `op 28` (`checkDepth`) lower to `[]` (`0` bytes) and simulate in
  **0 machine steps** (`.done`), while `op 29` (`trap`) and `.bad` are unreachable under
  `stepMod0 ≠ .stuck`.
- `RBP, R12, R13, R14` remain completely untouched across every opcode!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64
open Kraken.X64

public section

/-! ## 1. Shared Virtual-Register Load, Destination-Store, & Stack-Offset Helpers -/

private theorem wp_bv64_sub_sub_8 (a : BitVec 64) (k : Nat) :
    (a - BitVec.ofNat 64 k) - 8#64 = a - BitVec.ofNat 64 (k + 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have ha := a.isLt; omega

private theorem wp_bv64_sub_add_8 (a : BitVec 64) (k : Nat) :
    (a - BitVec.ofNat 64 (k + 8)) + 8#64 = a - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have ha := a.isLt; omega

theorem wp_step_load_vreg {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {rt : Reg64}
    {r : Nat} {st : ExecState} {fw : List (BitVec 64)} {raStack : List (BitVec 64)}
    {ms : MachineState}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iLoad64 rt .r15 (JitCommon.slotOff r)))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hr : r < 256)
    (hr15 : ms.data.regs.get64 .r15 =
      ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length))
    (hfwR : fw[jitWpFrameWords * st.frames.length + r]? =
      some (BitVec.ofNat 64 (nthNat st.regs r)))
    (hmem : WpMemInv ctx st.mem fw st.remDepth raStack ms.data.dmem) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 rt (BitVec.ofNat 64 (nthNat st.regs r)) }
      pc := ctx.baseAddr +
        Int64.ofNat (off + jitInstrBytes (iLoad64 rt .r15 (JitCommon.slotOff r))) }) := by
  let slot := jitWpFrameWords * st.frames.length + r
  have hslotLt : slot < fw.length := (List.getElem?_eq_some_iff.mp hfwR).1
  have hslotVal : fw[slot] = BitVec.ofNat 64 (nthNat st.regs r) :=
    (List.getElem?_eq_some_iff.mp hfwR).2
  obtain ⟨z, hz, hbv⟩ := wpMemInv_load_frame hmem hslotLt
  have haddr : ms.data.regs.get64 .r15 + BitVec.ofNat 64 (JitCommon.slotOff r) =
      ctx.frameBase + BitVec.ofNat 64 (8 * slot) := by
    rw [hr15, wpSlotOff_eq_of_lt hr]
    exact wpFrameSlot_addr ctx.frameBase st.frames.length r
  have hstep := wp_step_load64 hctx hat hpc (by rw [haddr]; exact hz)
  rw [hbv, hslotVal] at hstep
  exact hstep

theorem wp_sim_store_dst {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {rt : Reg64}
    {st : ExecState} {fn : FlatFn0} {dst newVal : Nat} {fw : List (BitVec 64)}
    {raStack : List (BitVec 64)} {ms : MachineState}
    (hfn : getFn? ctx.m.fns st.fnIdx = some fn)
    (hrl : st.regs.length = fn.numRegs)
    (hnr : fn.numRegs ≤ maxRegs)
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iStore64 .r15 rt (JitCommon.slotOff dst)))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hnextOff : off + jitInstrBytes (iStore64 .r15 rt (JitCommon.slotOff dst)) =
      wpInstrStartOff ctx.m st.fnIdx (st.pc + 1))
    (hdst : dst < fn.numRegs)
    (hmemLen : st.mem.length = ctx.arenaLen)
    (hdepth : st.frames.length + st.remDepth = ctx.m.maxDepth)
    (hrt : ms.data.regs.get64 rt = BitVec.ofNat 64 newVal)
    (hpin : WpPinnedOk ctx st ms.data.regs)
    (hfwLen : fw.length = jitWpFrameBufWords ctx.m.maxDepth)
    (hfwRegs : ∀ r < st.regs.length,
      fw[jitWpFrameWords * st.frames.length + r]? = some (BitVec.ofNat 64 (nthNat st.regs r)))
    (hcs : WpCallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length raStack)
    (hmem : WpMemInv ctx st.mem fw st.remDepth raStack ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx { st with pc := st.pc + 1, regs := setNat st.regs dst newVal }) ms := by
  let slot := jitWpFrameWords * st.frames.length + dst
  have hdst256 : dst < 256 := by dsimp only [maxRegs] at hnr; omega
  have hslotLt : slot < fw.length := by
    rw [hfwLen]; unfold jitWpFrameBufWords
    dsimp only [slot, jitWpFrameWords, JitCommon.jitFrameWords, maxRegs] at *
    have := Nat.mul_le_mul_left 256 (show st.frames.length ≤ ctx.m.maxDepth by omega)
    omega
  obtain ⟨⟨z, hz⟩, hmem'⟩ :=
    wpMemInv_store_frame (idx := slot) (BitVec.ofNat 64 newVal) hmem hslotLt
  have haddr : ms.data.regs.get64 .r15 + BitVec.ofNat 64 (JitCommon.slotOff dst) =
      ctx.frameBase + BitVec.ofNat 64 (8 * slot) := by
    rw [hpin.r15, wpSlotOff_eq_of_lt hdst256]
    exact wpFrameSlot_addr ctx.frameBase st.frames.length dst
  have hstep := wp_step_store64 hctx hat hpc (by rw [haddr]; exact hz)
  refine wp_ev_step1 hstep (.done _ ?_)
  have hmem'' : WpMemInv ctx st.mem (fw.set slot (BitVec.ofNat 64 newVal)) st.remDepth raStack
      (Mem.storeInt ms.data.dmem (ms.data.regs.get64 .r15 + BitVec.ofNat 64 (JitCommon.slotOff dst))
        8 (ms.data.regs.get64 rt).toInt) := by
    rw [haddr, hrt]; exact hmem'
  refine ⟨⟨fn, hfn, by rw [setNat_length]; exact hrl, hnr⟩, by simp [hnextOff], hmemLen,
    hpin.rbx, hpin.r15, hpin.rsp, hpin.untouched, hdepth,
    fw.set slot (BitVec.ofNat 64 newVal), raStack, by rw [List.length_set]; exact hfwLen,
    ?_, ?_, hmem''⟩
  · intro r hr
    rw [setNat_length] at hr
    by_cases heq : r = dst
    · subst heq
      rw [List.getElem?_set_self hslotLt, nthNat_setNat_eq st.regs r newVal (by omega)]
    · rw [List.getElem?_set_ne (by dsimp only [slot]; omega),
        nthNat_setNat_ne st.regs dst r newVal (Ne.symm heq)]
      exact hfwRegs r hr
  · exact hcs.mono_hi (fun i hi => List.getElem?_set_ne (by dsimp only [slot]; omega))

/-! ## 2. Constants & Register Move (`constLo`, `constHi`, `mov`) -/

private theorem sim_wp_constLo {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .constLo)
    (hdst : ins.dst < fn.numRegs) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with pc := st.pc + 1, regs := setNat st.regs ins.dst (ins.imm % u32Mod) }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hnextOff := (wpInstrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let j0 := iMovImm32 .rax (ins.imm % u32Mod)
  let j1 := iStore64 .r15 .rax (JitCommon.slotOff ins.dst)
  have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ins = [j0, j1] := by
    unfold lowerWpInstrAt; rw [hk]
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hlenSum : cur + jitInstrBytes j0 + jitInstrBytes j1 =
      wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ins, hlow]
    simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
  refine wp_ev_step1_bind (wp_step_movImm32 hctx hat0 hinv.pc_eq) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (ins.imm % u32Mod) := by
    rw [hms1]; dsimp only; rw [reg64_get_set_eq, Nat.mod_mod]
  have hpin1 : WpPinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (WpPinnedOk.of_inv hinv).set_scratch
  have hmem1 : WpMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  exact wp_sim_store_dst hctx hf hrl hnr hat1 hpc1 hlenSum hdst hinv.mem_len hinv.depth_eq
    hrax1 hpin1 hfwLen hfwRegs hcs hmem1

private theorem sim_wp_constHi {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .constHi)
    (hdst : ins.dst < fn.numRegs) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs ins.dst
            (nthNat st.regs ins.dst % u32Mod + (ins.imm % u32Mod) * u32Mod) }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hdst256 : ins.dst < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (wpInstrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let j0 := iLoad64 .rax .r15 (JitCommon.slotOff ins.dst)
  let j1 := iMovReg32 .rax .rax
  let j2 := iMovImm32 .rdx (ins.imm % u32Mod)
  let j3 := iShlImm64 .rdx 32
  let j4 := iOrReg64 .rax .rdx
  let j5 := iStore64 .r15 .rax (JitCommon.slotOff ins.dst)
  have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ins = [j0, j1, j2, j3, j4, j5] := by
    unfold lowerWpInstrAt; rw [hk]
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
  have hat3 : AtByteOff (lowerWpMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
  have hat4 : AtByteOff (lowerWpMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3) j4 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))
  have hat5 : AtByteOff (lowerWpMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4) j5 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_tail (atByteOff_tail (atByteOff_tail
        (atByteOff_tail (atByteOff_tail atByteOff_head)))))
  have hlenSum :
      cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4 + jitInstrBytes j5 = wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ins, hlow]
    simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
  let oldBv := BitVec.ofNat 64 (nthNat st.regs ins.dst)
  refine wp_ev_step1_bind (wp_step_load_vreg hctx hat0 hinv.pc_eq hdst256 hinv.r15
    (hfwRegs ins.dst (by omega)) hmem) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = oldBv := by
    rw [hms1]; dsimp only; exact reg64_get_set_eq _ _ _
  have hpin1 : WpPinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (WpPinnedOk.of_inv hinv).set_scratch
  have hmem1 : WpMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  refine wp_ev_step1_bind (wp_step_movReg32 hctx hat1 hpc1) fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0 + jitInstrBytes j1) := by
    rw [hms2]
  have hrax2 : ms2.data.regs.get64 .rax = (oldBv.take 32).zeroExtend 64 := by
    rw [hms2]; dsimp only; rw [reg64_get_set_eq, hrax1]
  have hpin2 : WpPinnedOk ctx st ms2.data.regs := by
    rw [hms2]; dsimp only; exact hpin1.set_scratch
  have hmem2 : WpMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem := by rw [hms2]; exact hmem1
  clear hms2
  refine wp_ev_step1_bind (wp_step_movImm32 hctx hat2 hpc2) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
  have hrax3 : ms3.data.regs.get64 .rax = (oldBv.take 32).zeroExtend 64 := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax2]
  have hrdx3 : ms3.data.regs.get64 .rdx = BitVec.ofNat 64 (ins.imm % u32Mod) := by
    rw [hms3]; dsimp only; rw [reg64_get_set_eq, Nat.mod_mod]
  have hpin3 : WpPinnedOk ctx st ms3.data.regs := by
    rw [hms3]; dsimp only; exact hpin2.set_scratch
  have hmem3 : WpMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by rw [hms3]; exact hmem2
  clear hms3
  refine wp_ev_step1_flags_bind (wp_step_shlImm64_32 hctx hat3 hpc3) fun ms4 _ hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3) := by
    rw [hms4]
  have hrax4 : ms4.data.regs.get64 .rax = (oldBv.take 32).zeroExtend 64 := by
    rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax3]
  have hrdx4 : ms4.data.regs.get64 .rdx = BitVec.ofNat 64 (ins.imm % u32Mod) <<< 32 := by
    rw [hms4]; dsimp only; rw [reg64_get_set_eq, hrdx3]
  have hpin4 : WpPinnedOk ctx st ms4.data.regs := by
    rw [hms4]; dsimp only; exact hpin3.set_scratch
  have hmem4 : WpMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem := by rw [hms4]; exact hmem3
  clear hms4
  refine wp_ev_step1_flags_bind (wp_step_orReg64 hctx hat4 hpc4) fun ms5 _ hms5 => ?_
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4) := by rw [hms5]
  have hrax5 : ms5.data.regs.get64 .rax =
      BitVec.ofNat 64 (nthNat st.regs ins.dst % u32Mod + (ins.imm % u32Mod) * u32Mod) := by
    rw [hms5]; dsimp only; rw [reg64_get_set_eq, hrax4, hrdx4, bv64_constHi_eq]
    have hmod : oldBv.toNat % u32Mod = nthNat st.regs ins.dst % u32Mod := by
      dsimp only [oldBv, u32Mod]; simp only [BitVec.toNat_ofNat]; omega
    rw [hmod]
  have hpin5 : WpPinnedOk ctx st ms5.data.regs := by
    rw [hms5]; dsimp only; exact hpin4.set_scratch
  have hmem5 : WpMemInv ctx st.mem fw st.remDepth raStack ms5.data.dmem := by rw [hms5]; exact hmem4
  clear hms5
  exact wp_sim_store_dst hctx hf hrl hnr hat5 hpc5 hlenSum hdst hinv.mem_len hinv.depth_eq
    hrax5 hpin5 hfwLen hfwRegs hcs hmem5

private theorem sim_wp_mov {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .mov)
    (hdst : ins.dst < fn.numRegs) (hs1 : ins.src1 < fn.numRegs) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs ins.dst (nthNat st.regs ins.src1 % u64Mod) }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hsrc256 : ins.src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (wpInstrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let j0 := iLoad64 .rax .r15 (JitCommon.slotOff ins.src1)
  let j1 := iStore64 .r15 .rax (JitCommon.slotOff ins.dst)
  have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ins = [j0, j1] := by
    unfold lowerWpInstrAt; rw [hk]
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hlenSum : cur + jitInstrBytes j0 + jitInstrBytes j1 =
      wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ins, hlow]
    simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
  refine wp_ev_step1_bind (wp_step_load_vreg hctx hat0 hinv.pc_eq hsrc256 hinv.r15
    (hfwRegs ins.src1 (by omega)) hmem) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs ins.src1 % u64Mod) := by
    rw [hms1]; dsimp only; rw [reg64_get_set_eq, bv64_ofNat_mod_u64]
  have hpin1 : WpPinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (WpPinnedOk.of_inv hinv).set_scratch
  have hmem1 : WpMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  exact wp_sim_store_dst hctx hf hrl hnr hat1 hpc1 hlenSum hdst hinv.mem_len hinv.depth_eq
    hrax1 hpin1 hfwLen hfwRegs hcs hmem1

/-! ## 3. All 14 64-bit ALU / Bitop / Shift / Compare Opcodes (`3..16`) -/

private theorem sim_wp_binOp_prefix {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState}
    {src1 src2 : Nat} {fw : List (BitVec 64)} {raStack : List (BitVec 64)}
    {ms : MachineState} {P : MachineState → Prop}
    (hinv : WpStateInv ctx st ms)
    (hs1 : src1 < 256) (hs2 : src2 < 256)
    (hat0 : AtByteOff (lowerWpMod ctx.m) 0 (wpInstrStartOff ctx.m st.fnIdx st.pc)
      (iLoad64 .rax .r15 (JitCommon.slotOff src1)))
    (hat1 : AtByteOff (lowerWpMod ctx.m) 0
      (wpInstrStartOff ctx.m st.fnIdx st.pc +
        jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)))
      (iLoad64 .rcx .r15 (JitCommon.slotOff src2)))
    (hfw1 : fw[jitWpFrameWords * st.frames.length + src1]? =
      some (BitVec.ofNat 64 (nthNat st.regs src1)))
    (hfw2 : fw[jitWpFrameWords * st.frames.length + src2]? =
      some (BitVec.ofNat 64 (nthNat st.regs src2)))
    (hmem : WpMemInv ctx st.mem fw st.remDepth raStack ms.data.dmem)
    (hcont : ∀ ms2 : MachineState,
      ms2.pc = ctx.baseAddr + Int64.ofNat
        (wpInstrStartOff ctx.m st.fnIdx st.pc +
          jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2))) →
      ms2.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) →
      ms2.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) →
      WpPinnedOk ctx st ms2.data.regs →
      WpMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr) P ms2) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let j0 := iLoad64 .rax .r15 (JitCommon.slotOff src1)
  let j1 := iLoad64 .rcx .r15 (JitCommon.slotOff src2)
  refine wp_ev_step1_bind (wp_step_load_vreg hctx hat0 hinv.pc_eq hs1 hinv.r15 hfw1 hmem)
    fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms1]; dsimp only; exact reg64_get_set_eq _ _ _
  have hpin1 : WpPinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (WpPinnedOk.of_inv hinv).set_scratch
  have hmem1 : WpMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  refine wp_ev_step1_bind (wp_step_load_vreg hctx hat1 hpc1 hs2 hpin1.r15 hfw2 hmem1)
    fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0 + jitInstrBytes j1) := by
    rw [hms2]
  have hrax2 : ms2.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax1]
  have hrcx2 : ms2.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms2]; dsimp only; exact reg64_get_set_eq _ _ _
  have hpin2 : WpPinnedOk ctx st ms2.data.regs := by
    rw [hms2]; dsimp only; exact hpin1.set_scratch
  have hmem2 : WpMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem := by rw [hms2]; exact hmem1
  clear hms2
  exact hcont ms2 hpc2 hrax2 hrcx2 hpin2 hmem2

private theorem sim_wp_binOp_alu4 {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {op dst src1 src2 imm : Nat} {j2 : JitInstr} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ⟨op, dst, src1, src2, imm⟩)
    (hlow : lowerWpInstrAt ctx.m st.fnIdx (wpInstrStartOff ctx.m st.fnIdx st.pc)
      ⟨op, dst, src1, src2, imm⟩ =
      [iLoad64 .rax .r15 (JitCommon.slotOff src1), iLoad64 .rcx .r15 (JitCommon.slotOff src2), j2,
        iStore64 .r15 .rax (JitCommon.slotOff dst)])
    (hdst : dst < fn.numRegs) (hs1 : src1 < fn.numRegs) (hs2 : src2 < fn.numRegs)
    (hmid : ∀ ms2 : MachineState,
      ms2.pc = ctx.baseAddr + Int64.ofNat
        (wpInstrStartOff ctx.m st.fnIdx st.pc +
          jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2))) →
      ms2.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) →
      ms2.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) →
      byteStep1 ctx.img ctx.baseAddr ms2 (fun ms3 => ∃ sf, ms3 = {
        data := { ms2.data with
          regs := ms2.data.regs.set64 .rax
            (BitVec.ofNat 64
              (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)))
          status := sf }
        pc := ctx.baseAddr + Int64.ofNat
          (wpInstrStartOff ctx.m st.fnIdx st.pc +
            jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
            jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2)) + jitInstrBytes j2) })) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs dst
            (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (wpInstrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let j0 := iLoad64 .rax .r15 (JitCommon.slotOff src1)
  let j1 := iLoad64 .rcx .r15 (JitCommon.slotOff src2)
  let j3 := iStore64 .r15 .rax (JitCommon.slotOff dst)
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hat3 : AtByteOff (lowerWpMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
  have hlenSum : cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
      wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ⟨op, dst, src1, src2, imm⟩, hlow]
    simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
  refine sim_wp_binOp_prefix hctx hinv hs1' hs2' hat0 hat1
    (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega)) hmem
    fun ms2 hpc2 hrax2 hrcx2 hpin2 hmem2 => ?_
  refine wp_ev_step1_flags_bind (hmid ms2 hpc2 hrax2 hrcx2) fun ms3 _ hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
  have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64
      (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
    rw [hms3]; dsimp only; exact reg64_get_set_eq _ _ _
  have hpin3 : WpPinnedOk ctx st ms3.data.regs := by
    rw [hms3]; dsimp only; exact hpin2.set_scratch
  have hmem3 : WpMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by rw [hms3]; exact hmem2
  clear hms3
  exact wp_sim_store_dst hctx hf hrl hnr hat3 hpc3 hlenSum hdst hinv.mem_len hinv.depth_eq
    hrax3 hpin3 hfwLen hfwRegs hcs hmem3

private theorem jb_cmpImm0_rcx_op : jitInstrBytes (iCmpImm0 .rcx) = 4 := rfl
private theorem jb_divReg_rcx_op : jitInstrBytes (iDivReg64 .rcx) = 3 := rfl
private theorem jb_movReg_rdx_rax_op : jitInstrBytes (iMovReg64 .rdx .rax) = 3 := rfl

private theorem sim_wp_binOp_udiv {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState}
    {fn : FlatFn0} {dst src1 src2 imm : Nat} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ⟨6, dst, src1, src2, imm⟩)
    (hdst : dst < fn.numRegs) (hs1 : src1 < fn.numRegs) (hs2 : src2 < fn.numRegs) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs dst
            (evalBinOp 6 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (wpInstrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let d1 := JitCommon.slotDispBytes src1
  let d2 := JitCommon.slotDispBytes src2
  let doneOff := cur + 29 + d1 + d2
  let j0 := iLoad64 .rcx .r15 (JitCommon.slotOff src2)
  let j1 := iMovImm32 .rax 0
  let j2 := iCmpImm0 .rcx
  let j3 := iJccRel .z doneOff
  let j4 := iLoad64 .rax .r15 (JitCommon.slotOff src1)
  let j5 := iMovImm32 .rdx 0
  let j6 := iDivReg64 .rcx
  let j7 := iStore64 .r15 .rax (JitCommon.slotOff dst)
  have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨6, dst, src1, src2, imm⟩ =
      [j0, j1, j2, j3, j4, j5, j6, j7] := rfl
  have hb0 : jitInstrBytes j0 = 3 + d2 := jitInstrBytes_wp_load64_r15 .rcx src2
  have hb1 : jitInstrBytes j1 = 5 := jitInstrBytes_iMovImm32_rax 0
  have hb2 : jitInstrBytes j2 = 4 := jb_cmpImm0_rcx_op
  have hb3 : jitInstrBytes j3 = 6 := jitInstrBytes_iJccRel .z doneOff
  have hb4 : jitInstrBytes j4 = 3 + d1 := jitInstrBytes_wp_load64_r15 .rax src1
  have hb5 : jitInstrBytes j5 = 5 := jitInstrBytes_iMovImm32_rdx 0
  have hb6 : jitInstrBytes j6 = 3 := jb_divReg_rcx_op
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + (3 + d2)) j1 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]; exact atByteOff_eq (by rw [hb0]) (atByteOff_tail atByteOff_head))
  have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 8 + d2) j2 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1]; omega) (atByteOff_tail (atByteOff_tail atByteOff_head)))
  have hat3 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 12 + d2) j3 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))
  have hat4 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 18 + d2) j4 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))))
  have hat5 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 21 + d1 + d2) j5 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail atByteOff_head))))))
  have hat6 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 26 + d1 + d2) j6 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4, hb5]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))))))
  have hat7 : AtByteOff (lowerWpMod ctx.m) 0 doneOff j7 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]; dsimp only [doneOff]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))))))
  have hdoneNext : doneOff + jitInstrBytes j7 = wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ⟨6, dst, src1, src2, imm⟩, hlow]
    simp only [listBytes, Nat.add_zero]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]; dsimp only [doneOff]; omega
  have hstep0 := wp_step_load_vreg hctx hat0 hinv.pc_eq hs2' hinv.r15 (hfwRegs src2 (by omega)) hmem
  rw [hb0] at hstep0
  refine wp_ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + (3 + d2)) := by rw [hms1]
  have hrcx1 : ms1.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms1]; dsimp only; exact reg64_get_set_eq _ _ _
  have hpin1 : WpPinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (WpPinnedOk.of_inv hinv).set_scratch
  have hmem1 : WpMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  have hstep1 := wp_step_movImm32 hctx hat1 hpc1
  rw [hb1, show cur + (3 + d2) + 5 = cur + 8 + d2 by omega] at hstep1
  refine wp_ev_step1_bind hstep1 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + 8 + d2) := by rw [hms2]
  have hrax2 : ms2.data.regs.get64 .rax = 0#64 := by
    rw [hms2]; dsimp only; rw [reg64_get_set_eq]; rfl
  have hrcx2 : ms2.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx1]
  have hpin2 : WpPinnedOk ctx st ms2.data.regs := by
    rw [hms2]; dsimp only; exact hpin1.set_scratch
  have hmem2 : WpMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem := by rw [hms2]; exact hmem1
  clear hms2
  have hstep2 := wp_step_cmpImm0 hctx hat2 hpc2
  rw [hb2, show cur + 8 + d2 + 4 = cur + 12 + d2 by omega] at hstep2
  refine wp_ev_step1_bind hstep2 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (cur + 12 + d2) := by rw [hms3]
  have hst3 : ms3.data.status = x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64 := by
    rw [hms3]; dsimp only; rw [hrcx2]
  have hrax3 : ms3.data.regs.get64 .rax = 0#64 := by rw [hms3]; exact hrax2
  have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms3]; exact hrcx2
  have hpin3 : WpPinnedOk ctx st ms3.data.regs := by rw [hms3]; exact hpin2
  have hmem3 : WpMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by rw [hms3]; exact hmem2
  clear hms3
  have hstep3 := wp_step_jccRel hctx hat3 hpc3
  rw [hst3, hb3, show cur + 12 + d2 + 6 = cur + 18 + d2 by omega] at hstep3
  by_cases hzero : nthNat st.regs src2 % u64Mod = 0
  · have hbv0 : BitVec.ofNat 64 (nthNat st.regs src2) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simpa [u64Mod] using hzero
    have hzf : CondCode.z.interp (x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64) =
        true := by simp only [CondCode.interp, x64SubFlags_zf_iff, hbv0]; decide
    rw [hzf] at hstep3; simp only [↓reduceIte] at hstep3
    refine wp_ev_step1_bind hstep3 fun ms4 hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat doneOff := by rw [hms4]
    have hrax4 : ms4.data.regs.get64 .rax = BitVec.ofNat 64
        (evalBinOp 6 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
      rw [hms4]; dsimp only; rw [hrax3]; unfold evalBinOp
      have hbeq : Nat.beq (nthNat st.regs src2 % u64Mod) 0 = true := Nat.beq_eq.mpr hzero
      rw [hbeq]; rfl
    have hpin4 : WpPinnedOk ctx st ms4.data.regs := by rw [hms4]; exact hpin3
    have hmem4 : WpMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem := by
      rw [hms4]; exact hmem3
    exact wp_sim_store_dst hctx hf hrl hnr hat7 hpc4 hdoneNext hdst hinv.mem_len hinv.depth_eq
      hrax4 hpin4 hfwLen hfwRegs hcs hmem4
  · have hbvNe : BitVec.ofNat 64 (nthNat st.regs src2) ≠ 0#64 := by
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn; exact hzero hn
    have hzf : CondCode.z.interp (x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64) =
        false := by
      simp only [CondCode.interp, x64SubFlags_zf_iff]
      exact decide_eq_false hbvNe
    rw [hzf] at hstep3; simp only [Bool.false_eq_true, ↓reduceIte] at hstep3
    refine wp_ev_step1_bind hstep3 fun ms4 hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (cur + 18 + d2) := by rw [hms4]
    have hrcx4 : ms4.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms4]; exact hrcx3
    have hpin4 : WpPinnedOk ctx st ms4.data.regs := by rw [hms4]; exact hpin3
    have hmem4 : WpMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem := by
      rw [hms4]; exact hmem3
    clear hms4
    have hstep4 := wp_step_load_vreg hctx hat4 hpc4 hs1' hpin4.r15 (hfwRegs src1 (by omega)) hmem4
    rw [hb4, show cur + 18 + d2 + (3 + d1) = cur + 21 + d1 + d2 by omega] at hstep4
    refine wp_ev_step1_bind hstep4 fun ms5 hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (cur + 21 + d1 + d2) := by rw [hms5]
    have hrax5 : ms5.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
      rw [hms5]; dsimp only; exact reg64_get_set_eq _ _ _
    have hrcx5 : ms5.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx4]
    have hpin5 : WpPinnedOk ctx st ms5.data.regs := by
      rw [hms5]; dsimp only; exact hpin4.set_scratch
    have hmem5 : WpMemInv ctx st.mem fw st.remDepth raStack ms5.data.dmem := by
      rw [hms5]; exact hmem4
    clear hms5
    have hstep5 := wp_step_movImm32 hctx hat5 hpc5
    rw [hb5, show cur + 21 + d1 + d2 + 5 = cur + 26 + d1 + d2 by omega] at hstep5
    refine wp_ev_step1_bind hstep5 fun ms6 hms6 => ?_
    have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat (cur + 26 + d1 + d2) := by rw [hms6]
    have hrax6 : ms6.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
      rw [hms6]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax5]
    have hrcx6 : ms6.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms6]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx5]
    have hrdx6 : ms6.data.regs.get64 .rdx = 0#64 := by
      rw [hms6]; dsimp only; rw [reg64_get_set_eq]; rfl
    have hpin6 : WpPinnedOk ctx st ms6.data.regs := by
      rw [hms6]; dsimp only; exact hpin5.set_scratch
    have hmem6 : WpMemInv ctx st.mem fw st.remDepth raStack ms6.data.dmem := by
      rw [hms6]; exact hmem5
    clear hms6
    have hstep6 := wp_step_divReg64 hctx hat6 hpc6 hrdx6 (by rw [hrcx6]; exact hbvNe)
    rw [hb6, show cur + 26 + d1 + d2 + 3 = doneOff by dsimp only [doneOff]; omega] at hstep6
    refine wp_ev_step1_flags_bind hstep6 fun ms7 _ hms7 => ?_
    have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat doneOff := by rw [hms7]
    have hrax7 : ms7.data.regs.get64 .rax = BitVec.ofNat 64
        (evalBinOp 6 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
      rw [hms7]; dsimp only
      rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hrax6, hrcx6]
      simpa [evalBinOp, Nat.mod_mod] using
        bv64_udiv_nonzero_eq (nthNat st.regs src1) (nthNat st.regs src2) hzero
    have hpin7 : WpPinnedOk ctx st ms7.data.regs := by
      rw [hms7]; dsimp only; exact (hpin6.set_scratch).set_scratch
    have hmem7 : WpMemInv ctx st.mem fw st.remDepth raStack ms7.data.dmem := by
      rw [hms7]; exact hmem6
    exact wp_sim_store_dst hctx hf hrl hnr hat7 hpc7 hdoneNext hdst hinv.mem_len hinv.depth_eq
      hrax7 hpin7 hfwLen hfwRegs hcs hmem7

private theorem sim_wp_binOp_umod {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState}
    {fn : FlatFn0} {dst src1 src2 imm : Nat} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ⟨7, dst, src1, src2, imm⟩)
    (hdst : dst < fn.numRegs) (hs1 : src1 < fn.numRegs) (hs2 : src2 < fn.numRegs) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs dst
            (evalBinOp 7 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (wpInstrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let d1 := JitCommon.slotDispBytes src1
  let d2 := JitCommon.slotDispBytes src2
  let doneOff := cur + 27 + d1 + d2
  let j0 := iLoad64 .rax .r15 (JitCommon.slotOff src1)
  let j1 := iLoad64 .rcx .r15 (JitCommon.slotOff src2)
  let j2 := iMovReg64 .rdx .rax
  let j3 := iCmpImm0 .rcx
  let j4 := iJccRel .z doneOff
  let j5 := iMovImm32 .rdx 0
  let j6 := iDivReg64 .rcx
  let j7 := iStore64 .r15 .rdx (JitCommon.slotOff dst)
  have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨7, dst, src1, src2, imm⟩ =
      [j0, j1, j2, j3, j4, j5, j6, j7] := rfl
  have hb0 : jitInstrBytes j0 = 3 + d1 := jitInstrBytes_wp_load64_r15 .rax src1
  have hb1 : jitInstrBytes j1 = 3 + d2 := jitInstrBytes_wp_load64_r15 .rcx src2
  have hb2 : jitInstrBytes j2 = 3 := jb_movReg_rdx_rax_op
  have hb3 : jitInstrBytes j3 = 4 := jb_cmpImm0_rcx_op
  have hb4 : jitInstrBytes j4 = 6 := jitInstrBytes_iJccRel .z doneOff
  have hb5 : jitInstrBytes j5 = 5 := jitInstrBytes_iMovImm32_rdx 0
  have hb6 : jitInstrBytes j6 = 3 := jb_divReg_rcx_op
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 6 + d1 + d2) j2 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1]; omega) (atByteOff_tail (atByteOff_tail atByteOff_head)))
  have hat3 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 9 + d1 + d2) j3 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))
  have hat4 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 13 + d1 + d2) j4 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))))
  have hat5 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 19 + d1 + d2) j5 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail atByteOff_head))))))
  have hat6 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 24 + d1 + d2) j6 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4, hb5]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))))))
  have hat7 : AtByteOff (lowerWpMod ctx.m) 0 doneOff j7 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]; dsimp only [doneOff]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))))))
  have hdoneNext : doneOff + jitInstrBytes j7 = wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ⟨7, dst, src1, src2, imm⟩, hlow]
    simp only [listBytes, Nat.add_zero]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]; dsimp only [doneOff]; omega
  refine sim_wp_binOp_prefix hctx hinv hs1' hs2' hat0 hat1
    (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega)) hmem
    fun ms2 hpc2 hrax2 hrcx2 hpin2 hmem2 => ?_
  have hpc2' : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + 6 + d1 + d2) := by
    rw [hpc2, hb0, hb1]; congr 2; omega
  have hstep2 := wp_step_movReg64 hctx hat2 hpc2'
  rw [hb2, show cur + 6 + d1 + d2 + 3 = cur + 9 + d1 + d2 by omega] at hstep2
  refine wp_ev_step1_bind hstep2 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (cur + 9 + d1 + d2) := by rw [hms3]
  have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax2]
  have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx2]
  have hrdx3 : ms3.data.regs.get64 .rdx = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms3]; dsimp only; rw [reg64_get_set_eq, hrax2]
  have hpin3 : WpPinnedOk ctx st ms3.data.regs := by
    rw [hms3]; dsimp only; exact hpin2.set_scratch
  have hmem3 : WpMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by rw [hms3]; exact hmem2
  clear hms3
  have hstep3 := wp_step_cmpImm0 hctx hat3 hpc3
  rw [hb3, show cur + 9 + d1 + d2 + 4 = cur + 13 + d1 + d2 by omega] at hstep3
  refine wp_ev_step1_bind hstep3 fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (cur + 13 + d1 + d2) := by rw [hms4]
  have hst4 : ms4.data.status = x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64 := by
    rw [hms4]; dsimp only; rw [hrcx3]
  have hrax4 : ms4.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms4]; exact hrax3
  have hrcx4 : ms4.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms4]; exact hrcx3
  have hrdx4 : ms4.data.regs.get64 .rdx = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms4]; exact hrdx3
  have hpin4 : WpPinnedOk ctx st ms4.data.regs := by rw [hms4]; exact hpin3
  have hmem4 : WpMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem := by rw [hms4]; exact hmem3
  clear hms4
  have hstep4 := wp_step_jccRel hctx hat4 hpc4
  rw [hst4, hb4, show cur + 13 + d1 + d2 + 6 = cur + 19 + d1 + d2 by omega] at hstep4
  by_cases hzero : nthNat st.regs src2 % u64Mod = 0
  · have hbv0 : BitVec.ofNat 64 (nthNat st.regs src2) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simpa [u64Mod] using hzero
    have hzf : CondCode.z.interp (x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64) =
        true := by simp only [CondCode.interp, x64SubFlags_zf_iff, hbv0]; decide
    rw [hzf] at hstep4; simp only [↓reduceIte] at hstep4
    refine wp_ev_step1_bind hstep4 fun ms5 hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat doneOff := by rw [hms5]
    have hrdx5 : ms5.data.regs.get64 .rdx = BitVec.ofNat 64
        (evalBinOp 7 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
      rw [hms5]; dsimp only; rw [hrdx4]; unfold evalBinOp
      have hbeq : Nat.beq (nthNat st.regs src2 % u64Mod) 0 = true := Nat.beq_eq.mpr hzero
      rw [hbeq]; simp only [↓reduceIte, bv64_ofNat_mod_u64]
    have hpin5 : WpPinnedOk ctx st ms5.data.regs := by rw [hms5]; exact hpin4
    have hmem5 : WpMemInv ctx st.mem fw st.remDepth raStack ms5.data.dmem := by
      rw [hms5]; exact hmem4
    exact wp_sim_store_dst hctx hf hrl hnr hat7 hpc5 hdoneNext hdst hinv.mem_len hinv.depth_eq
      hrdx5 hpin5 hfwLen hfwRegs hcs hmem5
  · have hbvNe : BitVec.ofNat 64 (nthNat st.regs src2) ≠ 0#64 := by
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn; exact hzero hn
    have hzf : CondCode.z.interp (x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64) =
        false := by
      simp only [CondCode.interp, x64SubFlags_zf_iff]
      exact decide_eq_false hbvNe
    rw [hzf] at hstep4; simp only [Bool.false_eq_true, ↓reduceIte] at hstep4
    refine wp_ev_step1_bind hstep4 fun ms5 hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (cur + 19 + d1 + d2) := by rw [hms5]
    have hrax5 : ms5.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
      rw [hms5]; exact hrax4
    have hrcx5 : ms5.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms5]; exact hrcx4
    have hpin5 : WpPinnedOk ctx st ms5.data.regs := by rw [hms5]; exact hpin4
    have hmem5 : WpMemInv ctx st.mem fw st.remDepth raStack ms5.data.dmem := by
      rw [hms5]; exact hmem4
    clear hms5
    have hstep5 := wp_step_movImm32 hctx hat5 hpc5
    rw [hb5, show cur + 19 + d1 + d2 + 5 = cur + 24 + d1 + d2 by omega] at hstep5
    refine wp_ev_step1_bind hstep5 fun ms6 hms6 => ?_
    have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat (cur + 24 + d1 + d2) := by rw [hms6]
    have hrax6 : ms6.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
      rw [hms6]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax5]
    have hrcx6 : ms6.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms6]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx5]
    have hrdx6 : ms6.data.regs.get64 .rdx = 0#64 := by
      rw [hms6]; dsimp only; rw [reg64_get_set_eq]; rfl
    have hpin6 : WpPinnedOk ctx st ms6.data.regs := by
      rw [hms6]; dsimp only; exact hpin5.set_scratch
    have hmem6 : WpMemInv ctx st.mem fw st.remDepth raStack ms6.data.dmem := by
      rw [hms6]; exact hmem5
    clear hms6
    have hstep6 := wp_step_divReg64 hctx hat6 hpc6 hrdx6 (by rw [hrcx6]; exact hbvNe)
    rw [hb6, show cur + 24 + d1 + d2 + 3 = doneOff by dsimp only [doneOff]; omega] at hstep6
    refine wp_ev_step1_flags_bind hstep6 fun ms7 _ hms7 => ?_
    have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat doneOff := by rw [hms7]
    have hrdx7 : ms7.data.regs.get64 .rdx = BitVec.ofNat 64
        (evalBinOp 7 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
      rw [hms7]; dsimp only; rw [reg64_get_set_eq, hrax6, hrcx6]
      simpa [evalBinOp, Nat.mod_mod] using
        bv64_umod_nonzero_eq (nthNat st.regs src1) (nthNat st.regs src2) hzero
    have hpin7 : WpPinnedOk ctx st ms7.data.regs := by
      rw [hms7]; dsimp only; exact (hpin6.set_scratch).set_scratch
    have hmem7 : WpMemInv ctx st.mem fw st.remDepth raStack ms7.data.dmem := by
      rw [hms7]; exact hmem6
    exact wp_sim_store_dst hctx hf hrl hnr hat7 hpc7 hdoneNext hdst hinv.mem_len hinv.depth_eq
      hrdx7 hpin7 hfwLen hfwRegs hcs hmem7

private theorem sim_wp_binOp_cmp {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {op dst src1 src2 imm : Nat} {cc : CondCode} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ⟨op, dst, src1, src2, imm⟩)
    (hlow : lowerWpInstrAt ctx.m st.fnIdx (wpInstrStartOff ctx.m st.fnIdx st.pc)
      ⟨op, dst, src1, src2, imm⟩ =
      [iLoad64 .rax .r15 (JitCommon.slotOff src1), iLoad64 .rcx .r15 (JitCommon.slotOff src2),
        iCmpReg64 .rax .rcx, iSetcc8 cc .rax, iMovzx8To64 .rax .rax,
        iStore64 .r15 .rax (JitCommon.slotOff dst)])
    (hdst : dst < fn.numRegs) (hs1 : src1 < fn.numRegs) (hs2 : src2 < fn.numRegs)
    (hres :
      (BitVec.ofNat 8 (cc.interp (x64SubFlags
        (BitVec.ofNat 64 (nthNat st.regs src1))
        (BitVec.ofNat 64 (nthNat st.regs src2)))).toNat).zeroExtend 64 =
      BitVec.ofNat 64
        (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod))) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs dst
            (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (wpInstrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let j0 := iLoad64 .rax .r15 (JitCommon.slotOff src1)
  let j1 := iLoad64 .rcx .r15 (JitCommon.slotOff src2)
  let j2 := iCmpReg64 .rax .rcx
  let j3 := iSetcc8 cc .rax
  let j4 := iMovzx8To64 .rax .rax
  let j5 := iStore64 .r15 .rax (JitCommon.slotOff dst)
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
  have hat3 : AtByteOff (lowerWpMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
  have hat4 : AtByteOff (lowerWpMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3) j4 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))
  have hat5 : AtByteOff (lowerWpMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4) j5 :=
    lowerWpMod_at_instr hf hi (by
      rw [hlow]
      exact atByteOff_tail (atByteOff_tail (atByteOff_tail
        (atByteOff_tail (atByteOff_tail atByteOff_head)))))
  have hlenSum :
      cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4 + jitInstrBytes j5 = wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ⟨op, dst, src1, src2, imm⟩, hlow]
    simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
  refine sim_wp_binOp_prefix hctx hinv hs1' hs2' hat0 hat1
    (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega)) hmem
    fun ms2 hpc2 hrax2 hrcx2 hpin2 hmem2 => ?_
  refine wp_ev_step1_bind (wp_step_cmpReg64 hctx hat2 hpc2) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
  have hst3 : ms3.data.status =
      x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src1))
        (BitVec.ofNat 64 (nthNat st.regs src2)) := by
    rw [hms3]; dsimp only; rw [hrax2, hrcx2]
  have hpin3 : WpPinnedOk ctx st ms3.data.regs := by rw [hms3]; exact hpin2
  have hmem3 : WpMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by rw [hms3]; exact hmem2
  clear hms3
  refine wp_ev_step1_bind (wp_step_setcc8 hctx hat3 hpc3) fun ms4 hms4 => ?_
  let b := BitVec.ofNat 8 (cc.interp (x64SubFlags
    (BitVec.ofNat 64 (nthNat st.regs src1)) (BitVec.ofNat 64 (nthNat st.regs src2)))).toNat
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3) := by
    rw [hms4]
  have hrax4 : (ms4.data.regs.get64 .rax).take 8 = b := by
    rw [hms4]; dsimp only; rw [reg64_get_set_eq, hst3, bv64_replaceLow_take8]
  have hpin4 : WpPinnedOk ctx st ms4.data.regs := by
    rw [hms4]; dsimp only; exact hpin3.set_scratch
  have hmem4 : WpMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem := by rw [hms4]; exact hmem3
  clear hms4
  refine wp_ev_step1_bind (wp_step_movzx8To64 hctx hat4 hpc4) fun ms5 hms5 => ?_
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4) := by rw [hms5]
  have hrax5 : ms5.data.regs.get64 .rax = BitVec.ofNat 64
      (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
    rw [hms5]; dsimp only; rw [reg64_get_set_eq, hrax4, hres]
  have hpin5 : WpPinnedOk ctx st ms5.data.regs := by
    rw [hms5]; dsimp only; exact hpin4.set_scratch
  have hmem5 : WpMemInv ctx st.mem fw st.remDepth raStack ms5.data.dmem := by rw [hms5]; exact hmem4
  clear hms5
  exact wp_sim_store_dst hctx hf hrl hnr hat5 hpc5 hlenSum hdst hinv.mem_len hinv.depth_eq
    hrax5 hpin5 hfwLen hfwRegs hcs hmem5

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
  have hopRange : 3 ≤ ins.op ∧ ins.op ≤ 16 := by
    unfold opKind at hk
    rcases ins with ⟨op, _, _, _, _⟩
    dsimp only at hk ⊢
    match op with
    | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => omega
    | 0 | 1 | 2 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => cases hk
    | _ + 30 => cases hk
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  dsimp only at hk hdst hs1 hs2 hopRange ⊢
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let a := nthNat st.regs src1
  let b := nthNat st.regs src2
  have hopCases : op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 ∨
      op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 := by omega
  rcases hopCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
  · have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨3, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (JitCommon.slotOff src1), iLoad64 .rcx .r15 (JitCommon.slotOff src2),
          iAddReg64 .rax .rcx, iStore64 .r15 .rax (JitCommon.slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2))) (iAddReg64 .rax .rcx) :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_wp_binOp_alu4 hctx hinv hf hi hlow hdst hs1 hs2 fun ms2 hpc2 hrax hrcx => by
      have hs := wp_step_addReg64 hctx hat2 hpc2
      rwa [hrax, hrcx, bv64_add_eq] at hs
  · have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨4, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (JitCommon.slotOff src1), iLoad64 .rcx .r15 (JitCommon.slotOff src2),
          iSubReg64 .rax .rcx, iStore64 .r15 .rax (JitCommon.slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2))) (iSubReg64 .rax .rcx) :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_wp_binOp_alu4 hctx hinv hf hi hlow hdst hs1 hs2 fun ms2 hpc2 hrax hrcx => by
      have hs := wp_step_subReg64 hctx hat2 hpc2
      dsimp only at hs
      rw [hrax, hrcx, bv64_sub_eq] at hs
      exact byteStep1_mono (fun _ h => ⟨_, h⟩) hs
  · have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨5, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (JitCommon.slotOff src1), iLoad64 .rcx .r15 (JitCommon.slotOff src2),
          iImulReg64 .rax .rcx, iStore64 .r15 .rax (JitCommon.slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2))) (iImulReg64 .rax .rcx) :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_wp_binOp_alu4 hctx hinv hf hi hlow hdst hs1 hs2 fun ms2 hpc2 hrax hrcx => by
      have hs := wp_step_imulReg64 hctx hat2 hpc2
      have hmul := bv64_mul_eq (nthNat st.regs src1) (nthNat st.regs src2)
      rw [BitVec.add_zero] at hmul
      rwa [hrax, hrcx, hmul] at hs
  · exact sim_wp_binOp_udiv hctx hinv hf hi hdst hs1 hs2
  · exact sim_wp_binOp_umod hctx hinv hf hi hdst hs1 hs2
  · have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨8, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (JitCommon.slotOff src1), iLoad64 .rcx .r15 (JitCommon.slotOff src2),
          iAndReg64 .rax .rcx, iStore64 .r15 .rax (JitCommon.slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2))) (iAndReg64 .rax .rcx) :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_wp_binOp_alu4 hctx hinv hf hi hlow hdst hs1 hs2 fun ms2 hpc2 hrax hrcx => by
      have hs := wp_step_andReg64 hctx hat2 hpc2
      rwa [hrax, hrcx, bv64_land_eq] at hs
  · have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨9, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (JitCommon.slotOff src1), iLoad64 .rcx .r15 (JitCommon.slotOff src2),
          iOrReg64 .rax .rcx, iStore64 .r15 .rax (JitCommon.slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2))) (iOrReg64 .rax .rcx) :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_wp_binOp_alu4 hctx hinv hf hi hlow hdst hs1 hs2 fun ms2 hpc2 hrax hrcx => by
      have hs := wp_step_orReg64 hctx hat2 hpc2
      rwa [hrax, hrcx, bv64_lor_eq] at hs
  · have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨10, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (JitCommon.slotOff src1), iLoad64 .rcx .r15 (JitCommon.slotOff src2),
          iXorReg64 .rax .rcx, iStore64 .r15 .rax (JitCommon.slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2))) (iXorReg64 .rax .rcx) :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_wp_binOp_alu4 hctx hinv hf hi hlow hdst hs1 hs2 fun ms2 hpc2 hrax hrcx => by
      have hs := wp_step_xorReg64 hctx hat2 hpc2
      rwa [hrax, hrcx, bv64_xor_eq] at hs
  · have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨11, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (JitCommon.slotOff src1), iLoad64 .rcx .r15 (JitCommon.slotOff src2),
          iShlCl64 .rax, iStore64 .r15 .rax (JitCommon.slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2))) (iShlCl64 .rax) :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_wp_binOp_alu4 hctx hinv hf hi hlow hdst hs1 hs2 fun ms2 hpc2 hrax hrcx => by
      have hs := wp_step_shlCl64 hctx hat2 hpc2
      dsimp only at hs
      rwa [hrax, hrcx, bv64_shl_eq] at hs
  · have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨12, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (JitCommon.slotOff src1), iLoad64 .rcx .r15 (JitCommon.slotOff src2),
          iShrCl64 .rax, iStore64 .r15 .rax (JitCommon.slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2))) (iShrCl64 .rax) :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_wp_binOp_alu4 hctx hinv hf hi hlow hdst hs1 hs2 fun ms2 hpc2 hrax hrcx => by
      have hs := wp_step_shrCl64 hctx hat2 hpc2
      dsimp only at hs
      rwa [hrax, hrcx, bv64_lshr_eq] at hs
  · have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨13, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (JitCommon.slotOff src1), iLoad64 .rcx .r15 (JitCommon.slotOff src2),
          iSarCl64 .rax, iStore64 .r15 .rax (JitCommon.slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (JitCommon.slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (JitCommon.slotOff src2))) (iSarCl64 .rax) :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_wp_binOp_alu4 hctx hinv hf hi hlow hdst hs1 hs2 fun ms2 hpc2 hrax hrcx => by
      have hs := wp_step_sarCl64 hctx hat2 hpc2
      dsimp only at hs
      rwa [hrax, hrcx, bv64_ashr_eq] at hs
  · exact sim_wp_binOp_cmp hctx hinv hf hi rfl hdst hs1 hs2
      (by simpa [evalBinOp, Nat.mod_mod] using bv64_cmp_ceq_eq a b)
  · exact sim_wp_binOp_cmp hctx hinv hf hi rfl hdst hs1 hs2
      (by simpa [evalBinOp, Nat.mod_mod] using bv64_cmp_cult_eq a b)
  · exact sim_wp_binOp_cmp hctx hinv hf hi rfl hdst hs1 hs2
      (by simpa [evalBinOp, Nat.mod_mod] using bv64_cmp_cslt_eq a b)

/-! ## 4. Linear-Arena Loads & Stores (`17..22`) -/

private theorem sim_wp_load {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .load)
    (hdst : ins.dst < fn.numRegs) (hs1 : ins.src1 < fn.numRegs)
    (hinB : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op) = true) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs ins.dst
            (loadLE st.mem (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op)) }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hnextOff := (wpInstrStartOff_bound hf hi).2.2
  have hbd : nthNat st.regs ins.src1 % u64Mod + memOpWidth ins.op ≤ st.mem.length := by
    unfold inBounds at hinB; simp only [Bool.and_eq_true, Nat.ble_eq] at hinB; omega
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  have hopCases : ins.op = 17 ∨ ins.op = 18 ∨ ins.op = 19 := by
    unfold opKind at hk
    rcases ins with ⟨op, _, _, _, _⟩
    dsimp only at hk ⊢
    match op with
    | 17 | 18 | 19 => omega
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
    | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => cases hk
    | _ + 30 => cases hk
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  dsimp only at hk hdst hs1 hnextOff hbd hopCases ⊢
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let addr := nthNat st.regs src1 % u64Mod
  let j0 := iLoad64 .rax .r15 (JitCommon.slotOff src1)
  let j1 := iAddReg64 .rax .rbx
  let j3 := iStore64 .r15 .rax (JitCommon.slotOff dst)
  have haddrEq :
      (BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase) + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 addr := by
    rw [BitVec.add_zero, BitVec.add_comm, ← bv64_ofNat_mod_u64]
  have execAddr : ∀ (hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0)
      (hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1)
      {P : MachineState → Prop},
      (∀ ms2 : MachineState,
        ms2.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0 + jitInstrBytes j1) →
        ms2.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase →
        WpPinnedOk ctx st ms2.data.regs →
        WpMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem →
        Eventually (byteStep1 ctx.img ctx.baseAddr) P ms2) →
      Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
    intro hat0 hat1 _ hcont
    refine wp_ev_step1_bind (wp_step_load_vreg hctx hat0 hinv.pc_eq hs1' hinv.r15
      (hfwRegs src1 (by omega)) hmem) fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
    have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
      rw [hms1]; dsimp only; exact reg64_get_set_eq _ _ _
    have hpin1 : WpPinnedOk ctx st ms1.data.regs := by
      rw [hms1]; dsimp only; exact (WpPinnedOk.of_inv hinv).set_scratch
    have hmem1 : WpMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by
      rw [hms1]; exact hmem
    clear hms1
    refine wp_ev_step1_flags_bind (wp_step_addReg64 hctx hat1 hpc1) fun ms2 _ hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0 + jitInstrBytes j1) :=
      by rw [hms2]
    have hrax2 : ms2.data.regs.get64 .rax =
        BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase := by
      rw [hms2]; dsimp only; rw [reg64_get_set_eq, hrax1, hpin1.rbx]
    have hpin2 : WpPinnedOk ctx st ms2.data.regs := by
      rw [hms2]; dsimp only; exact hpin1.set_scratch
    have hmem2 : WpMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem := by
      rw [hms2]; exact hmem1
    clear hms2
    exact hcont ms2 hpc2 hrax2 hpin2 hmem2
  rcases hopCases with rfl | rfl | rfl
  · let j2 := iLoad8Z .rax .rax 0
    have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨17, dst, src1, src2, imm⟩ = [j0, j1, j2, j3] :=
      rfl
    have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerWpMod_at_instr hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ⟨17, dst, src1, src2, imm⟩, hlow]
      simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
    refine execAddr hat0 hat1 fun ms2 hpc2 hrax2 hpin2 hmem2 => ?_
    have hld := wpMemInv_load_arena hctx hmem2 hinv.mem_len (w := 1) (addr := addr) hbd
    refine wp_ev_step1_bind (wp_step_load8Z hctx hat2 hpc2 (by rw [hrax2, haddrEq]; exact hld))
      fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
    have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 (loadLE st.mem addr 1) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq]
      exact bv_ofBytes_memToBytes_eq_loadLE (w := 1) (by decide) hbd
    exact wp_sim_store_dst hctx hf hrl hnr hat3 hpc3 hlenSum hdst hinv.mem_len hinv.depth_eq
      hrax3 (by rw [hms3]; dsimp only; exact hpin2.set_scratch)
      hfwLen hfwRegs hcs (by rw [hms3]; exact hmem2)
  · let j2 := iLoad32 .rax .rax 0
    have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨18, dst, src1, src2, imm⟩ = [j0, j1, j2, j3] :=
      rfl
    have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerWpMod_at_instr hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ⟨18, dst, src1, src2, imm⟩, hlow]
      simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
    refine execAddr hat0 hat1 fun ms2 hpc2 hrax2 hpin2 hmem2 => ?_
    have hld := wpMemInv_load_arena hctx hmem2 hinv.mem_len (w := 4) (addr := addr) hbd
    refine wp_ev_step1_bind (wp_step_load32 hctx hat2 hpc2 (by rw [hrax2, haddrEq]; exact hld))
      fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
    have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 (loadLE st.mem addr 4) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq]
      exact bv_ofBytes_memToBytes_eq_loadLE (w := 4) (by decide) hbd
    exact wp_sim_store_dst hctx hf hrl hnr hat3 hpc3 hlenSum hdst hinv.mem_len hinv.depth_eq
      hrax3 (by rw [hms3]; dsimp only; exact hpin2.set_scratch)
      hfwLen hfwRegs hcs (by rw [hms3]; exact hmem2)
  · let j2 := iLoad64 .rax .rax 0
    have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨19, dst, src1, src2, imm⟩ = [j0, j1, j2, j3] :=
      rfl
    have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerWpMod_at_instr hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ⟨19, dst, src1, src2, imm⟩, hlow]
      simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
    refine execAddr hat0 hat1 fun ms2 hpc2 hrax2 hpin2 hmem2 => ?_
    have hld := wpMemInv_load_arena hctx hmem2 hinv.mem_len (w := 8) (addr := addr) hbd
    refine wp_ev_step1_bind (wp_step_load64 hctx hat2 hpc2 (by rw [hrax2, haddrEq]; exact hld))
      fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
    have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 (loadLE st.mem addr 8) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq]
      have hz := bv_ofBytes_memToBytes_eq_loadLE (w := 8) (by decide) hbd
      simpa using hz
    exact wp_sim_store_dst hctx hf hrl hnr hat3 hpc3 hlenSum hdst hinv.mem_len hinv.depth_eq
      hrax3 (by rw [hms3]; dsimp only; exact hpin2.set_scratch)
      hfwLen hfwRegs hcs (by rw [hms3]; exact hmem2)

private theorem sim_wp_store {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .store)
    (hs1 : ins.src1 < fn.numRegs) (hs2 : ins.src2 < fn.numRegs)
    (hinB : inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op) = true) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with
          pc := st.pc + 1
          mem := storeLE st.mem (nthNat st.regs ins.src1 % u64Mod)
            (nthNat st.regs ins.src2 % u64Mod) (memOpWidth ins.op) }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hnextOff := (wpInstrStartOff_bound hf hi).2.2
  have hbd : nthNat st.regs ins.src1 % u64Mod + memOpWidth ins.op ≤ st.mem.length := by
    unfold inBounds at hinB; simp only [Bool.and_eq_true, Nat.ble_eq] at hinB; omega
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  have hopCases : ins.op = 20 ∨ ins.op = 21 ∨ ins.op = 22 := by
    unfold opKind at hk
    rcases ins with ⟨op, _, _, _, _⟩
    dsimp only at hk ⊢
    match op with
    | 20 | 21 | 22 => omega
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
    | 17 | 18 | 19 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => cases hk
    | _ + 30 => cases hk
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  dsimp only at hk hs1 hs2 hnextOff hbd hopCases ⊢
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let addr := nthNat st.regs src1 % u64Mod
  let val := nthNat st.regs src2 % u64Mod
  let j0 := iLoad64 .rax .r15 (JitCommon.slotOff src1)
  let j1 := iLoad64 .rcx .r15 (JitCommon.slotOff src2)
  let j2 := iAddReg64 .rax .rbx
  have haddrEq :
      (BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase) + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 addr := by
    rw [BitVec.add_zero, BitVec.add_comm, ← bv64_ofNat_mod_u64]
  have hvalNat : (BitVec.ofNat 64 (nthNat st.regs src2)).toNat = val := by
    simp [val, u64Mod]
  have execPrefix : ∀ (hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0)
      (hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1)
      (hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2)
      {P : MachineState → Prop},
      (∀ ms3 : MachineState,
        ms3.pc = ctx.baseAddr + Int64.ofNat
          (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) →
        ms3.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase →
        ms3.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) →
        WpPinnedOk ctx st ms3.data.regs →
        WpMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem →
        Eventually (byteStep1 ctx.img ctx.baseAddr) P ms3) →
      Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
    intro hat0 hat1 hat2 _ hcont
    refine sim_wp_binOp_prefix hctx hinv hs1' hs2' hat0 hat1
      (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega)) hmem
      fun ms2 hpc2 hrax2 hrcx2 hpin2 hmem2 => ?_
    refine wp_ev_step1_flags_bind (wp_step_addReg64 hctx hat2 hpc2) fun ms3 _ hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
    have hrax3 : ms3.data.regs.get64 .rax =
        BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq, hrax2, hpin2.rbx]
    have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx2]
    have hpin3 : WpPinnedOk ctx st ms3.data.regs := by
      rw [hms3]; dsimp only; exact hpin2.set_scratch
    have hmem3 : WpMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by
      rw [hms3]; exact hmem2
    clear hms3
    exact hcont ms3 hpc3 hrax3 hrcx3 hpin3 hmem3
  rcases hopCases with rfl | rfl | rfl
  · let j3 := iStore8 .rax .rcx 0
    have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨20, dst, src1, src2, imm⟩ = [j0, j1, j2, j3] :=
      rfl
    have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerWpMod_at_instr hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ⟨20, dst, src1, src2, imm⟩, hlow]
      simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
    refine execPrefix hat0 hat1 hat2 fun ms3 hpc3 hrax3 hrcx3 hpin3 hmem3 => ?_
    have hv : Int.toBytes 1 ((BitVec.ofNat 64 (nthNat st.regs src2)).take 8).toInt =
        Int.toBytes 1 (val : Int) := by rw [toBytes1_take8, hvalNat]
    obtain ⟨⟨z, hz⟩, hmem'⟩ := wpMemInv_store_arena hctx hmem3 hinv.mem_len hbd hv
    refine wp_ev_step1 (wp_step_store8 hctx hat3 hpc3 (by rw [hrax3, haddrEq]; exact hz))
      (.done _ ?_)
    refine ⟨⟨fn, hf, hrl, hnr⟩, by rw [hlenSum], by rw [storeLE_length]; exact hinv.mem_len,
      hpin3.rbx, hpin3.r15, hpin3.rsp, hpin3.untouched, hinv.depth_eq,
      fw, raStack, hfwLen, hfwRegs, hcs, ?_⟩
    dsimp only; rw [hrax3, hrcx3, haddrEq]; exact hmem'
  · let j3 := iStore32 .rax .rcx 0
    have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨21, dst, src1, src2, imm⟩ = [j0, j1, j2, j3] :=
      rfl
    have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerWpMod_at_instr hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ⟨21, dst, src1, src2, imm⟩, hlow]
      simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
    refine execPrefix hat0 hat1 hat2 fun ms3 hpc3 hrax3 hrcx3 hpin3 hmem3 => ?_
    have hv : Int.toBytes 4 ((BitVec.ofNat 64 (nthNat st.regs src2)).take 32).toInt =
        Int.toBytes 4 (val : Int) := by rw [toBytes4_take32, hvalNat]
    obtain ⟨⟨z, hz⟩, hmem'⟩ := wpMemInv_store_arena hctx hmem3 hinv.mem_len hbd hv
    refine wp_ev_step1 (wp_step_store32 hctx hat3 hpc3 (by rw [hrax3, haddrEq]; exact hz))
      (.done _ ?_)
    refine ⟨⟨fn, hf, hrl, hnr⟩, by rw [hlenSum], by rw [storeLE_length]; exact hinv.mem_len,
      hpin3.rbx, hpin3.r15, hpin3.rsp, hpin3.untouched, hinv.depth_eq,
      fw, raStack, hfwLen, hfwRegs, hcs, ?_⟩
    dsimp only; rw [hrax3, hrcx3, haddrEq]; exact hmem'
  · let j3 := iStore64 .rax .rcx 0
    have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ⟨22, dst, src1, src2, imm⟩ = [j0, j1, j2, j3] :=
      rfl
    have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerWpMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerWpMod_at_instr hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ⟨22, dst, src1, src2, imm⟩, hlow]
      simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
    refine execPrefix hat0 hat1 hat2 fun ms3 hpc3 hrax3 hrcx3 hpin3 hmem3 => ?_
    have hv : Int.toBytes 8 (BitVec.ofNat 64 (nthNat st.regs src2)).toInt =
        Int.toBytes 8 (val : Int) := by rw [toBytes_bv_eq_nat (w := 8), hvalNat]
    obtain ⟨⟨z, hz⟩, hmem'⟩ := wpMemInv_store_arena hctx hmem3 hinv.mem_len hbd hv
    refine wp_ev_step1 (wp_step_store64 hctx hat3 hpc3 (by rw [hrax3, haddrEq]; exact hz))
      (.done _ ?_)
    refine ⟨⟨fn, hf, hrl, hnr⟩, by rw [hlenSum], by rw [storeLE_length]; exact hinv.mem_len,
      hpin3.rbx, hpin3.r15, hpin3.rsp, hpin3.untouched, hinv.depth_eq,
      fw, raStack, hfwLen, hfwRegs, hcs, ?_⟩
    dsimp only; rw [hrax3, hrcx3, haddrEq]; exact hmem'

/-! ## 5. Control-Flow (`jmp`, `jnz`) -/

private theorem sim_wp_jmp {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .jmp)
    (hlt : ins.imm < fn.code.length) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx { st with pc := ins.imm }) ms := by
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  have htgt : wpJmpTarget ctx.m st.fnIdx cur ins.imm = wpInstrStartOff ctx.m st.fnIdx ins.imm := by
    unfold wpJmpTarget; rw [hf]; simp [hlt]
  have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ins =
      [iJmpRel cur (wpInstrStartOff ctx.m st.fnIdx ins.imm)] := by
    unfold lowerWpInstrAt; rw [hk, htgt]
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur
      (iJmpRel cur (wpInstrStartOff ctx.m st.fnIdx ins.imm)) :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
  refine wp_ev_step1 (wp_step_jmpRel hctx hat0 hinv.pc_eq) (.done _ ?_)
  exact ⟨hinv.fn_regs, rfl, hinv.mem_len, hinv.rbx, hinv.r15, hinv.rsp,
    hinv.callee_untouched, hinv.depth_eq, hinv.fw_ex⟩

private theorem sim_wp_jnz {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .jnz)
    (hs1 : ins.src1 < fn.numRegs) (hlt : ins.imm < fn.code.length) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { st with
          pc :=
            if Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 then st.pc + 1 else ins.imm }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have hnextOff := (wpInstrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  have htgt : wpJmpTarget ctx.m st.fnIdx cur ins.imm = wpInstrStartOff ctx.m st.fnIdx ins.imm := by
    unfold wpJmpTarget; rw [hf]; simp [hlt]
  let j0 := iLoad64 .rax .r15 (JitCommon.slotOff ins.src1)
  let j1 := iCmpImm0 .rax
  let j2 := iJccRel .nz (wpInstrStartOff ctx.m st.fnIdx ins.imm)
  have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ins = [j0, j1, j2] := by
    unfold lowerWpInstrAt; rw [hk, htgt]
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
  have hlenSum : cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 =
      wpInstrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff, ← listBytes_lowerWpInstrAt ctx.m st.fnIdx cur ins, hlow]
    simp only [listBytes, Nat.add_zero, Nat.add_assoc]; rfl
  refine wp_ev_step1_bind (wp_step_load_vreg hctx hat0 hinv.pc_eq
    (by dsimp only [maxRegs] at hnr; omega) hinv.r15 (hfwRegs ins.src1 (by omega)) hmem)
    fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs ins.src1) := by
    rw [hms1]; dsimp only; rw [reg64_get_set_eq]
  have hpin1 : WpPinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (WpPinnedOk.of_inv hinv).set_scratch
  have hmem1 : WpMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  refine wp_ev_step1_bind (wp_step_cmpImm0 hctx hat1 hpc1) fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0 + jitInstrBytes j1) := by
    rw [hms2]
  have hst2 : ms2.data.status = x64SubFlags (BitVec.ofNat 64 (nthNat st.regs ins.src1)) 0#64 := by
    rw [hms2]; dsimp only; rw [hrax1]
  have hpin2 : WpPinnedOk ctx st ms2.data.regs := by rw [hms2]; exact hpin1
  have hmem2 : WpMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem := by rw [hms2]; exact hmem1
  clear hms2
  have hstep2 := wp_step_jccRel hctx hat2 hpc2
  by_cases hz : nthNat st.regs ins.src1 % u64Mod = 0
  · have hbeq : Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 = true := Nat.beq_eq.mpr hz
    have hbv0 : BitVec.ofNat 64 (nthNat st.regs ins.src1) = 0#64 :=
      BitVec.eq_of_toNat_eq (by simpa [u64Mod] using hz)
    have hnz : CondCode.nz.interp ms2.data.status = false := by
      rw [hst2, hbv0]; simp only [CondCode.interp, x64SubFlags_zf_iff]; decide
    rw [hnz] at hstep2; simp only [Bool.false_eq_true, ↓reduceIte] at hstep2
    refine wp_ev_step1 hstep2 (.done _ ?_)
    exact ⟨⟨fn, hf, hrl, hnr⟩, by dsimp only; rw [hbeq]; simp only [↓reduceIte]; rw [hlenSum],
      hinv.mem_len, hpin2.rbx, hpin2.r15, hpin2.rsp, hpin2.untouched, hinv.depth_eq,
      fw, raStack, hfwLen, hfwRegs, hcs, hmem2⟩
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
    refine wp_ev_step1 hstep2 (.done _ ?_)
    exact ⟨⟨fn, hf, hrl, hnr⟩, by simp only [hbeq, Bool.false_eq_true, ↓reduceIte], hinv.mem_len,
      hpin2.rbx, hpin2.r15, hpin2.rsp, hpin2.untouched, hinv.depth_eq,
      fw, raStack, hfwLen, hfwRegs, hcs, hmem2⟩

/-! ## 6. Function Calls & Returns (`call`, `ret`) -/

private theorem jb_lea_rsi_r15_wp : jitInstrBytes (iLeaOff64 .rsi .r15 jitWpFrameBytes) = 7 := rfl
private theorem jb_load64_rax_rdi_wp : jitInstrBytes (iLoad64 .rax .rdi 0) = 3 := rfl
private theorem jb_store64_rsi_rax_wp : jitInstrBytes (iStore64 .rsi .rax 0) = 3 := rfl
private theorem jb_addImm64_rdi_8_wp : jitInstrBytes (iAddImm64 .rdi 8) = 4 := rfl
private theorem jb_addImm64_rsi_8_wp : jitInstrBytes (iAddImm64 .rsi 8) = 4 := rfl
private theorem jb_subImm64_rcx_1_wp : jitInstrBytes (iSubImm64 .rcx 1) = 4 := rfl
private theorem jb_addImm64_r15_wp : jitInstrBytes (iAddImm64 .r15 jitWpFrameBytes) = 7 := rfl
private theorem jb_subImm64_r15_wp : jitInstrBytes (iSubImm64 .r15 jitWpFrameBytes) = 7 := rfl

private theorem sim_wp_copy_args {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState}
    {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .call)
    (hd : st.frames.length + 1 ≤ ctx.m.maxDepth)
    (hnr : st.regs.length ≤ maxRegs)
    {raStack : List (BitVec 64)} :
    let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
    let checkOff := cur + 15 + JitCommon.slotDispBytes ins.src1
    let afterCopyOff := cur + 48 + JitCommon.slotDispBytes ins.src1
    ∀ (rem srcIdx dstIdx : Nat) (fw : List (BitVec 64)) (ms : MachineState),
      srcIdx + rem ≤ st.regs.length →
      dstIdx + rem ≤ maxRegs →
      fw.length = jitWpFrameBufWords ctx.m.maxDepth →
      (∀ r < st.regs.length,
        fw[jitWpFrameWords * st.frames.length + r]? = some (BitVec.ofNat 64 (nthNat st.regs r))) →
      ms.pc = ctx.baseAddr + Int64.ofNat checkOff →
      ms.data.regs.get64 .rdi =
        ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * st.frames.length + srcIdx)) →
      ms.data.regs.get64 .rsi =
        ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * (st.frames.length + 1) + dstIdx)) →
      ms.data.regs.get64 .rcx = BitVec.ofNat 64 rem →
      WpPinnedOk ctx st ms.data.regs →
      WpMemInv ctx st.mem fw st.remDepth raStack ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' => ∃ fw' : List (BitVec 64),
          fw'.length = jitWpFrameBufWords ctx.m.maxDepth ∧
          (∀ j < jitWpFrameWords * (st.frames.length + 1) + dstIdx, fw'[j]? = fw[j]?) ∧
          (∀ i < rem,
            fw'[jitWpFrameWords * (st.frames.length + 1) + (dstIdx + i)]? =
              some (BitVec.ofNat 64 (nthNat st.regs (srcIdx + i)))) ∧
          ms'.pc = ctx.baseAddr + Int64.ofNat afterCopyOff ∧
          WpPinnedOk ctx st ms'.data.regs ∧
          WpMemInv ctx st.mem fw' st.remDepth raStack ms'.data.dmem) ms := by
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let d1 := JitCommon.slotDispBytes ins.src1
  let checkOff := cur + 15 + d1
  let afterCopyOff := cur + 48 + d1
  have hpre02 :
      cur + jitInstrBytes (iLeaOff64 .rdi .r15 (JitCommon.slotOff ins.src1)) +
        jitInstrBytes (iLeaOff64 .rsi .r15 jitWpFrameBytes) +
        jitInstrBytes (iMovImm32 .rcx (ins.src2 % 256)) = checkOff := by
    rw [jitInstrBytes_wp_leaOff64_r15, jb_lea_rsi_r15_wp, jitInstrBytes_iMovImm32_rcx]
    dsimp only [checkOff, d1]; omega
  have hmk : ∀ {off : Nat} {ji : JitInstr},
      AtByteOff
        [ iCmpImm0 .rcx, iJccRel .z afterCopyOff, iLoad64 .rax .rdi 0, iStore64 .rsi .rax 0
        , iAddImm64 .rdi 8, iAddImm64 .rsi 8, iSubImm64 .rcx 1
        , iJmpRel (cur + 43 + d1) checkOff
        , iAddImm64 .r15 jitWpFrameBytes
        , iCallRel (cur + 55 + d1) (wpCallTarget ctx.m cur ins.imm)
        , iSubImm64 .r15 jitWpFrameBytes
        , iStore64 .r15 .rax (JitCommon.slotOff ins.dst) ] checkOff off ji →
      AtByteOff (lowerWpMod ctx.m) 0 off ji := by
    intro off ji htail
    refine lowerWpMod_at_instr hf hi ?_
    unfold lowerWpInstrAt; rw [hk]
    exact atByteOff_tail (atByteOff_tail (atByteOff_step hpre02 htail))
  have hat3 : AtByteOff (lowerWpMod ctx.m) 0 checkOff (iCmpImm0 .rcx) := hmk atByteOff_head
  have hat4 : AtByteOff (lowerWpMod ctx.m) 0 (checkOff + 4) (iJccRel .z afterCopyOff) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx_op]) atByteOff_head)
  have hat5 : AtByteOff (lowerWpMod ctx.m) 0 (checkOff + 10) (iLoad64 .rax .rdi 0) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx_op])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel]) atByteOff_head))
  have hat6 : AtByteOff (lowerWpMod ctx.m) 0 (checkOff + 13) (iStore64 .rsi .rax 0) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx_op])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_load64_rax_rdi_wp]) atByteOff_head)))
  have hat7 : AtByteOff (lowerWpMod ctx.m) 0 (checkOff + 16) (iAddImm64 .rdi 8) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx_op])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_load64_rax_rdi_wp])
          (atByteOff_step (by rw [jb_store64_rsi_rax_wp]) atByteOff_head))))
  have hat8 : AtByteOff (lowerWpMod ctx.m) 0 (checkOff + 20) (iAddImm64 .rsi 8) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx_op])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_load64_rax_rdi_wp])
          (atByteOff_step (by rw [jb_store64_rsi_rax_wp])
            (atByteOff_step (by rw [jb_addImm64_rdi_8_wp]) atByteOff_head)))))
  have hat9 : AtByteOff (lowerWpMod ctx.m) 0 (checkOff + 24) (iSubImm64 .rcx 1) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx_op])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_load64_rax_rdi_wp])
          (atByteOff_step (by rw [jb_store64_rsi_rax_wp])
            (atByteOff_step (by rw [jb_addImm64_rdi_8_wp])
              (atByteOff_step (by rw [jb_addImm64_rsi_8_wp]) atByteOff_head))))))
  have h28 : checkOff + 28 = cur + 43 + d1 := by dsimp only [checkOff]; omega
  have hat10 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 43 + d1) (iJmpRel (cur + 43 + d1) checkOff) :=
    hmk (atByteOff_step (by rw [jb_cmpImm0_rcx_op])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_load64_rax_rdi_wp])
          (atByteOff_step (by rw [jb_store64_rsi_rax_wp])
            (atByteOff_step (by rw [jb_addImm64_rdi_8_wp])
              (atByteOff_step (by rw [jb_addImm64_rsi_8_wp])
                (atByteOff_step (by rw [jb_subImm64_rcx_1_wp]; exact h28) atByteOff_head)))))))
  dsimp only
  intro rem
  induction rem with
  | zero =>
    intro srcIdx dstIdx fw ms _ _ hfwLen _ hpc _ _ hrcx hpin hmem
    have hstep3 := wp_step_cmpImm0 hctx hat3 hpc
    rw [jb_cmpImm0_rcx_op] at hstep3
    refine wp_ev_step1 hstep3 ?_
    have hstep4 := wp_step_jccRel hctx hat4
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat (checkOff + 4) }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = true := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]; decide
    rw [hzf] at hstep4; simp only [↓reduceIte] at hstep4
    exact wp_ev_step1 hstep4 (.done _ ⟨fw, hfwLen, fun _ _ => rfl, fun _ hi0 => by omega,
      rfl, hpin, hmem⟩)
  | succ rem' ih =>
    intro srcIdx dstIdx fw ms hsrcBd hdstBd hfwLen hfwRegs hpc hrdi hrsi hrcx hpin hmem
    have hstep3 := wp_step_cmpImm0 hctx hat3 hpc
    rw [jb_cmpImm0_rcx_op] at hstep3
    refine wp_ev_step1 hstep3 ?_
    have hstep4 := wp_step_jccRel hctx hat4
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
    refine wp_ev_step1 hstep4 ?_
    let ms0 : MachineState :=
      { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
        pc := ctx.baseAddr + Int64.ofNat (checkOff + 10) }
    let srcSlot := jitWpFrameWords * st.frames.length + srcIdx
    have hsrcEq := hfwRegs srcIdx (by omega)
    have hsrcLt : srcSlot < fw.length := (List.getElem?_eq_some_iff.mp hsrcEq).1
    have hsrcVal : fw[srcSlot] = BitVec.ofNat 64 (nthNat st.regs srcIdx) :=
      (List.getElem?_eq_some_iff.mp hsrcEq).2
    obtain ⟨zSrc, hzSrc, hbvSrc⟩ := wpMemInv_load_frame hmem hsrcLt
    have haddrSrc : ms0.data.regs.get64 .rdi + BitVec.ofNat 64 0 =
        ctx.frameBase + BitVec.ofNat 64 (8 * srcSlot) := by
      dsimp only [ms0]; rw [hrdi, BitVec.add_zero]
    have hstep5 := wp_step_load64 hctx hat5 (ms := ms0) rfl (by rw [haddrSrc]; exact hzSrc)
    rw [jb_load64_rax_rdi_wp, hbvSrc, hsrcVal] at hstep5
    refine wp_ev_step1_bind hstep5 fun ms1 hms1 => ?_
    let vArg := BitVec.ofNat 64 (nthNat st.regs srcIdx)
    let dstSlot := jitWpFrameWords * (st.frames.length + 1) + dstIdx
    have hdstLt : dstSlot < fw.length := by
      rw [hfwLen]; unfold jitWpFrameBufWords
      dsimp only [dstSlot, jitWpFrameWords, JitCommon.jitFrameWords, maxRegs] at *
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
    have hpin1 : WpPinnedOk ctx st ms1.data.regs := by
      rw [hms1]; dsimp only [ms0]; exact hpin.set_scratch
    have hmem1 : WpMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by
      rw [hms1]; exact hmem
    clear hms1
    obtain ⟨⟨zDst, hzDst⟩, hmemSt⟩ := wpMemInv_store_frame (idx := dstSlot) vArg hmem1 hdstLt
    have haddrDst : ms1.data.regs.get64 .rsi + BitVec.ofNat 64 0 =
        ctx.frameBase + BitVec.ofNat 64 (8 * dstSlot) := by
      rw [hrsi1, hrsi, BitVec.add_zero]
    have hstep6 := wp_step_store64 hctx hat6 hpc1 (by rw [haddrDst]; exact hzDst)
    rw [jb_store64_rsi_rax_wp] at hstep6
    refine wp_ev_step1_bind hstep6 fun ms2 hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (checkOff + 16) := by rw [hms2]
    have hregs2 : ms2.data.regs = ms1.data.regs := by rw [hms2]
    have hmem2 : WpMemInv ctx st.mem (fw.set dstSlot vArg) st.remDepth raStack ms2.data.dmem := by
      rw [hms2]; dsimp only; rw [haddrDst, hrax1]; exact hmemSt
    clear hms2
    have hstep7 := wp_step_addImm64 hctx hat7 hpc2
    rw [jb_addImm64_rdi_8_wp] at hstep7
    refine wp_ev_step1_flags_bind hstep7 fun ms3 _ hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (checkOff + 20) := by rw [hms3]
    have hrdi3 : ms3.data.regs.get64 .rdi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitWpFrameWords * st.frames.length + (srcIdx + 1))) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq, hregs2, hrdi1, hrdi, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
    have hrsi3 : ms3.data.regs.get64 .rsi = ms.data.regs.get64 .rsi := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs2, hrsi1]
    have hrcx3 : ms3.data.regs.get64 .rcx = ms.data.regs.get64 .rcx := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs2, hrcx1]
    have hpin3 : WpPinnedOk ctx st ms3.data.regs := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hpin1.set_scratch
    have hmem3 : WpMemInv ctx st.mem (fw.set dstSlot vArg) st.remDepth raStack ms3.data.dmem := by
      rw [hms3]; exact hmem2
    clear hms3
    have hstep8 := wp_step_addImm64 hctx hat8 hpc3
    rw [jb_addImm64_rsi_8_wp] at hstep8
    refine wp_ev_step1_flags_bind hstep8 fun ms4 _ hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (checkOff + 24) := by rw [hms4]
    have hrdi4 : ms4.data.regs.get64 .rdi = ms3.data.regs.get64 .rdi := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide)]
    have hrsi4 : ms4.data.regs.get64 .rsi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitWpFrameWords * (st.frames.length + 1) + (dstIdx + 1))) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_eq, hrsi3, hrsi, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
    have hrcx4 : ms4.data.regs.get64 .rcx = ms.data.regs.get64 .rcx := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx3]
    have hpin4 : WpPinnedOk ctx st ms4.data.regs := by
      rw [hms4]; dsimp only; exact hpin3.set_scratch
    have hmem4 : WpMemInv ctx st.mem (fw.set dstSlot vArg) st.remDepth raStack ms4.data.dmem := by
      rw [hms4]; exact hmem3
    clear hms4
    have hstep9 := wp_step_subImm64 hctx hat9 hpc4
    rw [jb_subImm64_rcx_1_wp] at hstep9
    refine wp_ev_step1_flags_bind hstep9 fun ms5 _ hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (cur + 43 + d1) := by
      rw [hms5]; dsimp only
      rw [show checkOff + 24 + 4 = cur + 43 + d1 by dsimp only [checkOff]; omega]
    have hrdi5 : ms5.data.regs.get64 .rdi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitWpFrameWords * st.frames.length + (srcIdx + 1))) := by
      rw [hms5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi4, hrdi3]
    have hrsi5 : ms5.data.regs.get64 .rsi =
        ctx.frameBase + BitVec.ofNat 64
          (8 * (jitWpFrameWords * (st.frames.length + 1) + (dstIdx + 1))) := by
      rw [hms5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsi4]
    have hrcx5 : ms5.data.regs.get64 .rcx = BitVec.ofNat 64 rem' := by
      rw [hms5]; dsimp only; rw [reg64_get_set_eq, hrcx4, hrcx, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hpin5 : WpPinnedOk ctx st ms5.data.regs := by
      rw [hms5]; dsimp only; exact hpin4.set_scratch
    have hmem5 : WpMemInv ctx st.mem (fw.set dstSlot vArg) st.remDepth raStack ms5.data.dmem := by
      rw [hms5]; exact hmem4
    clear hms5
    refine wp_ev_step1 (wp_step_jmpRel hctx hat10 hpc5) ?_
    have hfwRegs' : ∀ r < st.regs.length,
        (fw.set dstSlot vArg)[jitWpFrameWords * st.frames.length + r]? =
          some (BitVec.ofNat 64 (nthNat st.regs r)) := by
      intro r hr
      rw [List.getElem?_set_ne (by
        dsimp only [dstSlot, jitWpFrameWords, JitCommon.jitFrameWords, maxRegs] at *; omega)]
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

private theorem sim_wp_call {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState}
    {fn callee : FlatFn0} {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .call)
    (hdst : ins.dst < fn.numRegs)
    (hcal : getFn? ctx.m.fns ins.imm = some callee)
    (hsrc2Eq : ins.src2 = callee.numArgs)
    (hsrcBd : ins.src1 + ins.src2 ≤ fn.numRegs)
    (hdep : 1 ≤ st.remDepth) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (WpStateInv ctx
        { fnIdx := ins.imm, pc := 0
          regs := sliceRegs st.regs ins.src1 ins.src2 ++
            List.replicate (callee.numRegs - callee.numArgs) 0
          mem := st.mem
          frames := { fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := ins.dst, regs := st.regs } ::
            st.frames
          remDepth := st.remDepth - 1 }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  have ⟨hcalArgs, hcalNr⟩ := wpHeaderOk_getFn hctx.hdr_ok hcal
  have hdLe : st.frames.length + 1 ≤ ctx.m.maxDepth := by have := hinv.depth_eq; omega
  have hcalIdxLt : ins.imm < ctx.m.fns.length := by
    have aux : ∀ (fns : List FlatFn0) (k : Nat),
        getFn? fns k = some callee → k < fns.length := by
      intro fns; induction fns with
      | nil => intro _ h; cases h
      | cons _ rest ih =>
        intro k h; cases k with | zero => simp | succ j => exact Nat.succ_lt_succ (ih j h)
    exact aux ctx.m.fns ins.imm hcal
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let d1 := JitCommon.slotDispBytes ins.src1
  let checkOff := cur + 15 + d1
  let afterCopyOff := cur + 48 + d1
  let callOff := cur + 55 + d1
  have htgt : wpCallTarget ctx.m cur ins.imm = wpFnStartOff ctx.m ins.imm := by
    unfold wpCallTarget; simp [hcalIdxLt]
  have h01 : cur + jitInstrBytes (iLeaOff64 .rdi .r15 (JitCommon.slotOff ins.src1)) =
      cur + 3 + d1 := by rw [jitInstrBytes_wp_leaOff64_r15]; omega
  have h02 : cur + 3 + d1 + jitInstrBytes (iLeaOff64 .rsi .r15 jitWpFrameBytes) =
      cur + 10 + d1 := by rw [jb_lea_rsi_r15_wp]; omega
  have h03 : cur + 10 + d1 + jitInstrBytes (iMovImm32 .rcx (ins.src2 % 256)) = checkOff := by
    rw [jitInstrBytes_iMovImm32_rcx]; dsimp only [checkOff]; omega
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur
      (iLeaOff64 .rdi .r15 (JitCommon.slotOff ins.src1)) :=
    lowerWpMod_at_instr hf hi (by unfold lowerWpInstrAt; rw [hk]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 3 + d1)
      (iLeaOff64 .rsi .r15 jitWpFrameBytes) :=
    lowerWpMod_at_instr hf hi (by
      unfold lowerWpInstrAt; rw [hk]; exact atByteOff_step h01 atByteOff_head)
  have hat2 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 10 + d1)
      (iMovImm32 .rcx (ins.src2 % 256)) :=
    lowerWpMod_at_instr hf hi (by
      unfold lowerWpInstrAt; rw [hk]
      exact atByteOff_step h01 (atByteOff_step h02 atByteOff_head))
  have hmkAfter : ∀ {off : Nat} {ji : JitInstr},
      AtByteOff
        [ iAddImm64 .r15 jitWpFrameBytes
        , iCallRel callOff (wpFnStartOff ctx.m ins.imm)
        , iSubImm64 .r15 jitWpFrameBytes
        , iStore64 .r15 .rax (JitCommon.slotOff ins.dst) ] afterCopyOff off ji →
      AtByteOff (lowerWpMod ctx.m) 0 off ji := by
    intro off ji htail
    refine lowerWpMod_at_instr hf hi ?_
    unfold lowerWpInstrAt; rw [hk, htgt]
    exact atByteOff_step h01 (atByteOff_step h02 (atByteOff_step h03
      (atByteOff_step (by rw [jb_cmpImm0_rcx_op])
        (atByteOff_step (by rw [jitInstrBytes_iJccRel])
          (atByteOff_step (by rw [jb_load64_rax_rdi_wp])
            (atByteOff_step (by rw [jb_store64_rsi_rax_wp])
              (atByteOff_step (by rw [jb_addImm64_rdi_8_wp])
                (atByteOff_step (by rw [jb_addImm64_rsi_8_wp])
                  (atByteOff_step (by rw [jb_subImm64_rcx_1_wp])
                    (atByteOff_step (cur' := afterCopyOff)
                      (by rw [jitInstrBytes_iJmpRel]; dsimp only [afterCopyOff, checkOff]; omega)
                      htail))))))))))
  have hat11 : AtByteOff (lowerWpMod ctx.m) 0 afterCopyOff (iAddImm64 .r15 jitWpFrameBytes) :=
    hmkAfter atByteOff_head
  have hat12 : AtByteOff (lowerWpMod ctx.m) 0 callOff
      (iCallRel callOff (wpFnStartOff ctx.m ins.imm)) :=
    hmkAfter (atByteOff_step (by rw [jb_addImm64_r15_wp]; dsimp only [callOff, afterCopyOff]; omega)
      atByteOff_head)
  have hstep0 := wp_step_leaOff64 hctx hat0 hinv.pc_eq
  rw [h01] at hstep0
  refine wp_ev_step1_bind hstep0 fun m1 hm1 => ?_
  have hpc1 : m1.pc = ctx.baseAddr + Int64.ofNat (cur + 3 + d1) := by rw [hm1]
  have hrdi1 : m1.data.regs.get64 .rdi =
      ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * st.frames.length + ins.src1)) := by
    rw [hm1]; dsimp only
    rw [reg64_get_set_eq, hinv.r15, wpSlotOff_eq_of_lt (by dsimp only [maxRegs] at hnr; omega)]
    exact wpFrameSlot_addr ctx.frameBase st.frames.length ins.src1
  have hpin1 : WpPinnedOk ctx st m1.data.regs := by
    rw [hm1]; dsimp only; exact (WpPinnedOk.of_inv hinv).set_scratch
  have hmem1 : WpMemInv ctx st.mem fw st.remDepth raStack m1.data.dmem := by rw [hm1]; exact hmem
  clear hm1
  have hstep1 := wp_step_leaOff64 hctx hat1 hpc1
  rw [h02] at hstep1
  refine wp_ev_step1_bind hstep1 fun m2 hm2 => ?_
  have hpc2 : m2.pc = ctx.baseAddr + Int64.ofNat (cur + 10 + d1) := by rw [hm2]
  have hrdi2 : m2.data.regs.get64 .rdi = m1.data.regs.get64 .rdi := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide)]
  have hrsi2 : m2.data.regs.get64 .rsi =
      ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * (st.frames.length + 1) + 0)) := by
    rw [hm2]; dsimp only
    rw [reg64_get_set_eq, hpin1.r15, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg (ctx.frameBase + ·); apply congrArg (BitVec.ofNat 64)
    dsimp only [jitWpFrameBytes, jitWpFrameWords, JitCommon.jitFrameBytes, JitCommon.jitFrameWords]
    omega
  have hpin2 : WpPinnedOk ctx st m2.data.regs := by
    rw [hm2]; dsimp only; exact hpin1.set_scratch
  have hmem2 : WpMemInv ctx st.mem fw st.remDepth raStack m2.data.dmem := by rw [hm2]; exact hmem1
  clear hm2
  have hstep2 := wp_step_movImm32 hctx hat2 hpc2
  rw [h03] at hstep2
  refine wp_ev_step1_bind hstep2 fun m3 hm3 => ?_
  have hpc3 : m3.pc = ctx.baseAddr + Int64.ofNat checkOff := by rw [hm3]
  have hrdi3 : m3.data.regs.get64 .rdi =
      ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * st.frames.length + ins.src1)) := by
    rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi2, hrdi1]
  have hrsi3 : m3.data.regs.get64 .rsi =
      ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * (st.frames.length + 1) + 0)) := by
    rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsi2]
  have hrcx3 : m3.data.regs.get64 .rcx = BitVec.ofNat 64 ins.src2 := by
    rw [hm3]; dsimp only
    have hm256 := Nat.mod_lt ins.src2 (by decide : 0 < 256)
    rw [reg64_get_set_eq, Nat.mod_eq_of_lt (by dsimp only [u32Mod]; omega),
      Nat.mod_eq_of_lt (by dsimp only [maxRegs] at hnr; omega)]
  have hpin3 : WpPinnedOk ctx st m3.data.regs := by
    rw [hm3]; dsimp only; exact hpin2.set_scratch
  have hmem3 : WpMemInv ctx st.mem fw st.remDepth raStack m3.data.dmem := by rw [hm3]; exact hmem2
  clear hm3
  have hloop := sim_wp_copy_args hctx hf hi hk hdLe (by omega) ins.src2 ins.src1 0 fw m3
    (by omega) (by dsimp only [maxRegs] at hnr ⊢; omega) hfwLen hfwRegs hpc3
    hrdi3 hrsi3 hrcx3 hpin3 hmem3
  refine wp_ev_trans hloop fun ms1 h1 => ?_
  obtain ⟨fw1, hfw1Len, hpre1, hcopied1, hpc_ms1, hpin_ms1, hmem_ms1⟩ := h1
  have hstep11 := wp_step_addImm64 hctx hat11 hpc_ms1
  rw [jb_addImm64_r15_wp] at hstep11
  refine wp_ev_step1_flags_bind hstep11 fun ms2 _ hms2 => ?_
  have hpc_ms2 : ms2.pc = ctx.baseAddr + Int64.ofNat callOff := by
    rw [hms2]; dsimp only; rw [show afterCopyOff + 7 = callOff by
      dsimp only [afterCopyOff, callOff]; omega]
  have hrbx2 : ms2.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin_ms1.rbx]
  have hr15_2 : ms2.data.regs.get64 .r15 =
      ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * (st.frames.length + 1)) := by
    rw [hms2]; dsimp only
    rw [reg64_get_set_eq, hpin_ms1.r15, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg (ctx.frameBase + ·); apply congrArg (BitVec.ofNat 64)
    dsimp only [jitWpFrameBytes, JitCommon.jitFrameBytes]; omega
  have hrsp2 : ms2.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp -
        BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (st.frames.length + 1)) := by
    rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin_ms1.rsp]
  have hu2 : ∀ r ∈ wpUntouchedRegs, ms2.data.regs.get64 r = ctx.sEntry.regs.get64 r := by
    rw [hms2]; exact wpUntouched_set64 hpin_ms1.untouched (by simp)
  have hmem_ms2 : WpMemInv ctx st.mem fw1 st.remDepth raStack ms2.data.dmem := by
    rw [hms2]; exact hmem_ms1
  clear hms2
  have hretOffEq : callOff + 5 = wpCallRetOff ctx.m st.fnIdx st.pc ins := by
    dsimp only [callOff, wpCallRetOff, cur, d1]; omega
  let raNew := (ctx.baseAddr + Int64.ofNat (wpCallRetOff ctx.m st.fnIdx st.pc ins)).toBitVec
  have hremSplit : st.remDepth = (st.remDepth - 1) + 1 := by omega
  have hraLen : raStack.length = st.frames.length + 1 := hcs.length_eq
  have hsumRa : raStack.length + ((st.remDepth - 1) + 1) = ctx.m.maxDepth + 1 := by
    have := hinv.depth_eq; omega
  have hmem_ms2' : WpMemInv ctx st.mem fw1 ((st.remDepth - 1) + 1) raStack ms2.data.dmem := by
    rw [← hremSplit]; exact hmem_ms2
  obtain ⟨⟨zPush, hzPush⟩, hmemPushed⟩ := wpMemInv_push_ra hctx raNew hsumRa hmem_ms2'
  have hrspSub : ms2.data.regs.get64 .rsp - 8#64 =
      ctx.sEntry.regs.get64 .rsp -
        BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (raStack.length + 1)) := by
    rw [hrsp2, wp_bv64_sub_sub_8, hraLen]; congr 2
  have hstep12 := wp_step_callRel hctx hat12 hpc_ms2 (by rw [hrspSub]; exact hzPush)
  refine wp_ev_step1_bind hstep12 fun ms3 hms3 => ?_
  have hpc3' : ms3.pc = ctx.baseAddr + Int64.ofNat (wpFnStartOff ctx.m ins.imm) := by rw [hms3]
  have hrbx3 : ms3.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx2]
  have hr15_3 : ms3.data.regs.get64 .r15 =
      ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * (st.frames.length + 1)) := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr15_2]
  have hrsp3 : ms3.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp -
        BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (st.frames.length + 1 + 1)) := by
    rw [hms3]; dsimp only; rw [reg64_get_set_eq, hrspSub, hraLen]
  have hu3 : ∀ r ∈ wpUntouchedRegs, ms3.data.regs.get64 r = ctx.sEntry.regs.get64 r := by
    rw [hms3]; exact wpUntouched_set64 hu2 (by simp)
  have hmem3' : WpMemInv ctx st.mem fw1 (st.remDepth - 1) (raNew :: raStack) ms3.data.dmem := by
    rw [hms3]; dsimp only; rw [hrspSub, hretOffEq]; exact hmemPushed
  clear hms3
  have hcs' : WpCallStackRel ctx.m ctx.baseAddr fw1
      ({ fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := ins.dst, regs := st.regs } :: st.frames)
      (st.frames.length + 1) (raNew :: raStack) := by
    refine .cons hf hi hk rfl rfl hrl hnr hdst ?_ ?_
    · intro r hr
      rw [hpre1 _ (by dsimp only [jitWpFrameWords, JitCommon.jitFrameWords, maxRegs] at *; omega)]
      exact hfwRegs r hr
    · exact hcs.mono_hi (fun i hi => hpre1 i (by
        dsimp only [jitWpFrameWords, JitCommon.jitFrameWords] at *; omega))
  let stNext : ExecState :=
    { fnIdx := ins.imm, pc := 0
      regs := sliceRegs st.regs ins.src1 ins.src2 ++
        List.replicate (callee.numRegs - callee.numArgs) 0
      mem := st.mem
      frames := { fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := ins.dst, regs := st.regs } ::
        st.frames
      remDepth := st.remDepth - 1 }
  have hregsLenNext : stNext.regs.length = callee.numRegs := by
    dsimp only [stNext]
    rw [List.length_append, sliceRegs_length, hsrc2Eq, List.length_replicate]; omega
  have hregsForm : stNext.regs =
      stNext.regs.take callee.numArgs ++ List.replicate (callee.numRegs - callee.numArgs) 0 := by
    dsimp only [stNext]
    rw [List.take_append_of_le_length (by rw [sliceRegs_length, hsrc2Eq]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [sliceRegs_length, hsrc2Eq]; exact Nat.le_refl _)]
  have hargsNext : ∀ r < callee.numArgs,
      fw1[jitWpFrameWords * stNext.frames.length + r]? =
        some (BitVec.ofNat 64 (nthNat stNext.regs r)) := by
    intro r hr
    dsimp only [stNext, List.length_cons]
    have hc := hcopied1 r (by omega)
    rw [Nat.zero_add] at hc
    rw [hc, nthNat_append_left (by rw [sliceRegs_length, hsrc2Eq]; exact hr),
      nthNat_sliceRegs st.regs ins.src1 ins.src2 r (by omega)]
  exact sim_wpFnPrologue hctx (st := stNext) hcal rfl hregsForm hregsLenNext hinv.mem_len
    (by dsimp only [stNext, List.length_cons]; have := hinv.depth_eq; omega)
    hfw1Len hargsNext hcs' hpc3' hrbx3 hr15_3 hrsp3 hu3 hmem3'

private theorem sim_wp_ret {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {ms : MachineState}
    (hinv : WpStateInv ctx st ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .ret)
    (hs1 : ins.src1 < fn.numRegs) :
    match st.frames with
    | [] =>
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (WpAtOk ctx (nthNat st.regs ins.src1 % u64Mod) st.mem) ms
    | fr :: rest =>
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (WpStateInv ctx
          { fnIdx := fr.fnIdx, pc := fr.pc
            regs := setNat fr.regs fr.dstReg (nthNat st.regs ins.src1 % u64Mod)
            mem := st.mem, frames := rest, remDepth := st.remDepth + 1 }) ms := by
  obtain ⟨fn', hf', hrl, hnr⟩ := hinv.fn_regs
  rw [hf] at hf'; cases hf'
  obtain ⟨fw, raStack, hfwLen, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := wpInstrStartOff ctx.m st.fnIdx st.pc
  let rv := nthNat st.regs ins.src1 % u64Mod
  let j0 := iLoad64 .rax .r15 (JitCommon.slotOff ins.src1)
  have hlow : lowerWpInstrAt ctx.m st.fnIdx cur ins = [j0, iRet] := by
    unfold lowerWpInstrAt; rw [hk]
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur j0 :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + jitInstrBytes j0) iRet :=
    lowerWpMod_at_instr hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hstep0 := wp_step_load_vreg hctx hat0 hinv.pc_eq
    (by dsimp only [maxRegs] at hnr; omega) hinv.r15 (hfwRegs ins.src1 (by omega)) hmem
  cases hframes : st.frames with
  | nil =>
    have hcs0 : WpCallStackRel ctx.m ctx.baseAddr fw [] 0 raStack := by
      simpa [hframes] using hcs
    cases hcs0
    have hdep0 : st.remDepth = ctx.m.maxDepth := by
      have := hinv.depth_eq; rw [hframes] at this; simp at this; exact this
    refine wp_ev_step1_bind hstep0 fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
    have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 rv := by
      rw [hms1]; dsimp only; rw [reg64_get_set_eq, bv64_ofNat_mod_u64]
    have hpin1 : WpPinnedOk ctx st ms1.data.regs := by
      rw [hms1]; dsimp only; exact (WpPinnedOk.of_inv hinv).set_scratch
    have hmem1 : WpMemInv ctx st.mem fw st.remDepth
        [(ctx.baseAddr + Int64.ofNat wpOkOff).toBitVec] ms1.data.dmem := by
      rw [hms1]; exact hmem
    clear hms1
    obtain ⟨⟨zRa, hzRa, hbvRa⟩, hmemPop⟩ := wpMemInv_pop_ra hctx (by simp [hdep0]; omega) hmem1
    have hrsp1 : ms1.data.regs.get64 .rsp =
        ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (0 + 1)) := by
      rw [hpin1.rsp, hframes]; rfl
    have hstep1 := wp_step_ret hctx hat1 hpc1 (by rw [hrsp1]; exact hzRa)
    refine wp_ev_step1 hstep1 (.done _ ?_)
    have hpcOk : Int64.ofBitVec (BitVec.ofInt 64 zRa) = ctx.baseAddr + Int64.ofNat wpOkOff := by
      rw [hbvRa, int64_ofBitVec_toBitVec]
    have hrspOk : ms1.data.regs.get64 .rsp + 8#64 =
        ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 wpSavedRegsBytes := by
      rw [hrsp1]; exact wp_bv64_sub_add_8 _ _
    have hmemOk : WpMemInv ctx st.mem fw (ctx.m.maxDepth + 1) [] ms1.data.dmem := by
      rw [← hdep0]; exact hmemPop
    exact ⟨hpcOk, by dsimp only; rw [reg64_get_set_ne _ (by decide), hrax1],
      Nat.mod_lt _ (by decide), hinv.mem_len,
      by dsimp only; rw [reg64_get_set_eq, hrspOk],
      wpUntouched_set64 hpin1.untouched (by simp), fw, hfwLen, hmemOk⟩
  | cons fr rest =>
    have hcs1 : WpCallStackRel ctx.m ctx.baseAddr fw (fr :: rest) (rest.length + 1) raStack := by
      simpa [hframes] using hcs
    cases hcs1 with
    | @cons _ _ _ restRa callerFn callPc callIns
        hcfn hcpc hck hcdst hfrpc hfrLen hcfnNr hfrDst hfrRegs hcsRest =>
      let callCur := wpInstrStartOff ctx.m fr.fnIdx callPc
      let cd1 := JitCommon.slotDispBytes callIns.src1
      let cCheckOff := callCur + 15 + cd1
      let cAfterOff := callCur + 48 + cd1
      let cRetOff := wpCallRetOff ctx.m fr.fnIdx callPc callIns
      have hcNextOff := (wpInstrStartOff_bound hcfn hcpc).2.2
      have hc01 : callCur + jitInstrBytes (iLeaOff64 .rdi .r15 (JitCommon.slotOff callIns.src1)) =
          callCur + 3 + cd1 := by rw [jitInstrBytes_wp_leaOff64_r15]; omega
      have hc02 : callCur + 3 + cd1 + jitInstrBytes (iLeaOff64 .rsi .r15 jitWpFrameBytes) =
          callCur + 10 + cd1 := by rw [jb_lea_rsi_r15_wp]; omega
      have hc03 : callCur + 10 + cd1 + jitInstrBytes (iMovImm32 .rcx (callIns.src2 % 256)) =
          cCheckOff := by rw [jitInstrBytes_iMovImm32_rcx]; dsimp only [cCheckOff]; omega
      have hc12 : cAfterOff + 7 + 5 = cRetOff := by
        dsimp only [cRetOff, wpCallRetOff, cAfterOff, callCur, cd1]; omega
      have hmkPost : ∀ {off : Nat} {ji : JitInstr},
          AtByteOff
            [ iSubImm64 .r15 jitWpFrameBytes
            , iStore64 .r15 .rax (JitCommon.slotOff callIns.dst) ] cRetOff off ji →
          AtByteOff (lowerWpMod ctx.m) 0 off ji := by
        intro off ji htail
        refine lowerWpMod_at_instr hcfn hcpc ?_
        unfold lowerWpInstrAt; rw [hck]
        exact atByteOff_step hc01 (atByteOff_step hc02 (atByteOff_step hc03
          (atByteOff_step (by rw [jb_cmpImm0_rcx_op])
            (atByteOff_step (by rw [jitInstrBytes_iJccRel])
              (atByteOff_step (by rw [jb_load64_rax_rdi_wp])
                (atByteOff_step (by rw [jb_store64_rsi_rax_wp])
                  (atByteOff_step (by rw [jb_addImm64_rdi_8_wp])
                    (atByteOff_step (by rw [jb_addImm64_rsi_8_wp])
                      (atByteOff_step (by rw [jb_subImm64_rcx_1_wp])
                        (atByteOff_step (cur' := cAfterOff)
                          (by rw [jitInstrBytes_iJmpRel]; dsimp only [cAfterOff, cCheckOff]; omega)
                          (atByteOff_step (by rw [jb_addImm64_r15_wp])
                            (atByteOff_step (cur' := cRetOff)
                              (by rw [jitInstrBytes_iCallRel]; exact hc12) htail))))))))))))
      have hat13 : AtByteOff (lowerWpMod ctx.m) 0 cRetOff (iSubImm64 .r15 jitWpFrameBytes) :=
        hmkPost atByteOff_head
      have hat14 : AtByteOff (lowerWpMod ctx.m) 0 (cRetOff + 7)
          (iStore64 .r15 .rax (JitCommon.slotOff fr.dstReg)) := by
        rw [← hcdst]
        exact hmkPost (atByteOff_step (by rw [jb_subImm64_r15_wp]) atByteOff_head)
      refine wp_ev_step1_bind hstep0 fun ms1 hms1 => ?_
      have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
      have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 rv := by
        rw [hms1]; dsimp only; rw [reg64_get_set_eq, bv64_ofNat_mod_u64]
      have hpin1 : WpPinnedOk ctx st ms1.data.regs := by
        rw [hms1]; dsimp only; exact (WpPinnedOk.of_inv hinv).set_scratch
      have hmem1 : WpMemInv ctx st.mem fw st.remDepth
          ((ctx.baseAddr + Int64.ofNat cRetOff).toBitVec :: restRa) ms1.data.dmem := by
        rw [hms1]; exact hmem
      clear hms1
      have hrestRaLen : restRa.length = rest.length + 1 := hcsRest.length_eq
      have hsumPop :
          ((ctx.baseAddr + Int64.ofNat cRetOff).toBitVec :: restRa).length + st.remDepth =
            ctx.m.maxDepth + 1 := by
        have hdep := hinv.depth_eq; rw [hframes, List.length_cons] at hdep
        simp only [List.length_cons, hrestRaLen]; omega
      obtain ⟨⟨zRa, hzRa, hbvRa⟩, hmemPop⟩ := wpMemInv_pop_ra hctx hsumPop hmem1
      have hrsp1 : ms1.data.regs.get64 .rsp =
          ctx.sEntry.regs.get64 .rsp -
            BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (restRa.length + 1)) := by
        rw [hpin1.rsp, hframes, List.length_cons, hrestRaLen]
      have hstep1 := wp_step_ret hctx hat1 hpc1 (by rw [hrsp1]; exact hzRa)
      refine wp_ev_step1_bind hstep1 fun ms2 hms2 => ?_
      have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat cRetOff := by
        rw [hms2]; dsimp only; rw [hbvRa, int64_ofBitVec_toBitVec]
      have hrax2 : ms2.data.regs.get64 .rax = BitVec.ofNat 64 rv := by
        rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax1]
      have hrbx2 : ms2.data.regs.get64 .rbx = ctx.arenaBase := by
        rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin1.rbx]
      have hr15_2 : ms2.data.regs.get64 .r15 =
          ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * (rest.length + 1)) := by
        rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin1.r15, hframes,
          List.length_cons]
      have hrsp2 : ms2.data.regs.get64 .rsp =
          ctx.sEntry.regs.get64 .rsp -
            BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (rest.length + 1)) := by
        rw [hms2]; dsimp only; rw [reg64_get_set_eq, hrsp1, hrestRaLen]
        have h8 : wpSavedRegsBytes + 8 * (rest.length + 1 + 1) =
            (wpSavedRegsBytes + 8 * (rest.length + 1)) + 8 := by omega
        rw [h8, wp_bv64_sub_add_8]
      have hu2 : ∀ r ∈ wpUntouchedRegs, ms2.data.regs.get64 r = ctx.sEntry.regs.get64 r := by
        rw [hms2]; exact wpUntouched_set64 hpin1.untouched (by simp)
      have hmem2 : WpMemInv ctx st.mem fw (st.remDepth + 1) restRa ms2.data.dmem := by
        rw [hms2]; exact hmemPop
      clear hms2
      have hstep13 := wp_step_subImm64 hctx hat13 hpc2
      rw [jb_subImm64_r15_wp] at hstep13
      refine wp_ev_step1_flags_bind hstep13 fun ms3 _ hms3 => ?_
      have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (cRetOff + 7) := by rw [hms3]
      have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 rv := by
        rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax2]
      have hrbx3 : ms3.data.regs.get64 .rbx = ctx.arenaBase := by
        rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx2]
      have hr15_3 : ms3.data.regs.get64 .r15 =
          ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * rest.length) := by
        rw [hms3]; dsimp only; rw [reg64_get_set_eq, hr15_2]
        have hsum : jitWpFrameBytes * (rest.length + 1) =
            jitWpFrameBytes * rest.length + jitWpFrameBytes := by
          dsimp only [jitWpFrameBytes, JitCommon.jitFrameBytes]; omega
        rw [hsum, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      have hrsp3 : ms3.data.regs.get64 .rsp =
          ctx.sEntry.regs.get64 .rsp -
            BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (rest.length + 1)) := by
        rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsp2]
      have hu3 : ∀ r ∈ wpUntouchedRegs, ms3.data.regs.get64 r = ctx.sEntry.regs.get64 r := by
        rw [hms3]; exact wpUntouched_set64 hu2 (by simp)
      have hmem3 : WpMemInv ctx st.mem fw (st.remDepth + 1) restRa ms3.data.dmem := by
        rw [hms3]; exact hmem2
      clear hms3
      let dstSlot := jitWpFrameWords * rest.length + fr.dstReg
      have hdstLt : dstSlot < fw.length := by
        rw [hfwLen]; unfold jitWpFrameBufWords
        dsimp only [dstSlot, jitWpFrameWords, JitCommon.jitFrameWords, maxRegs] at *
        have hdep := hinv.depth_eq; rw [hframes, List.length_cons] at hdep
        have := Nat.mul_le_mul_left 256 (show rest.length ≤ ctx.m.maxDepth by omega)
        omega
      obtain ⟨⟨zDst, hzDst⟩, hmemSt⟩ :=
        wpMemInv_store_frame (idx := dstSlot) (BitVec.ofNat 64 rv) hmem3 hdstLt
      have hdstAddr : ms3.data.regs.get64 .r15 + BitVec.ofNat 64 (JitCommon.slotOff fr.dstReg) =
          ctx.frameBase + BitVec.ofNat 64 (8 * dstSlot) := by
        rw [hr15_3, wpSlotOff_eq_of_lt (by dsimp only [maxRegs] at hcfnNr; omega)]
        exact wpFrameSlot_addr ctx.frameBase rest.length fr.dstReg
      have hstep14 := wp_step_store64 hctx hat14 hpc3 (by rw [hdstAddr]; exact hzDst)
      rw [jitInstrBytes_wp_store64_r15] at hstep14
      have hpcEnd : cRetOff + 7 + (3 + JitCommon.slotDispBytes fr.dstReg) =
          wpInstrStartOff ctx.m fr.fnIdx fr.pc := by
        rw [hfrpc, hcNextOff, ← hcdst]
        dsimp only [cRetOff, wpCallRetOff, wpInstrX64Bytes, callCur]
        rw [hck]; dsimp only; omega
      refine wp_ev_step1 hstep14 (.done _ ?_)
      have hmemFinal : WpMemInv ctx st.mem (fw.set dstSlot (BitVec.ofNat 64 rv))
          (st.remDepth + 1) restRa
          (Mem.storeInt ms3.data.dmem
            (ms3.data.regs.get64 .r15 + BitVec.ofNat 64 (JitCommon.slotOff fr.dstReg)) 8
            (ms3.data.regs.get64 .rax).toInt) := by
        rw [hdstAddr, hrax3]; exact hmemSt
      refine ⟨⟨callerFn, hcfn, by rw [setNat_length]; exact hfrLen, hcfnNr⟩,
        by dsimp only; rw [hpcEnd], hinv.mem_len, hrbx3, hr15_3, hrsp3, hu3,
        by dsimp only; have := hinv.depth_eq; rw [hframes, List.length_cons] at this; omega,
        fw.set dstSlot (BitVec.ofNat 64 rv), restRa, by rw [List.length_set]; exact hfwLen,
        ?_, ?_, hmemFinal⟩
      · intro r hr
        rw [setNat_length] at hr
        by_cases heq : r = fr.dstReg
        · subst heq
          rw [List.getElem?_set_self hdstLt, nthNat_setNat_eq fr.regs fr.dstReg rv (by omega)]
        · rw [List.getElem?_set_ne (by dsimp only [dstSlot]; omega),
            nthNat_setNat_ne fr.regs fr.dstReg r rv (Ne.symm heq)]
          exact hfrRegs r hr
      · exact hcsRest.mono_hi (fun i hi => List.getElem?_set_ne (by dsimp only [dstSlot]; omega))

/-! ## 7. Unified Single-Step Mode-V Theorem (`sim_wp_step`) -/

/-- **Main Single-Step Mode-V x86-64 Theorem (All 30 Opcodes, Zero SFI, Zero Fuel):**
Directly simulates `InterpSpec.stepMod0 ctx.m st` under `Amd64.Native.byteSem`!
`checkMem` (op 27) and `checkDepth` (op 28) simulate in **0 machine steps** (`.done`). -/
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
    have hnext := (wpInstrStartOff_bound hf hi).2.2
    cases hk : opKind ins.op with
    | constLo =>
      dsimp only
      by_cases hd : Nat.ble (ins.dst + 1) fn.numRegs = true
      · simp only [hd, ↓reduceIte]
        exact sim_wp_constLo hctx hinv hf hi hk (by rw [Nat.ble_eq] at hd; omega)
      · simp [hd]
    | constHi =>
      dsimp only
      by_cases hd : Nat.ble (ins.dst + 1) fn.numRegs = true
      · simp only [hd, ↓reduceIte]
        exact sim_wp_constHi hctx hinv hf hi hk (by rw [Nat.ble_eq] at hd; omega)
      · simp [hd]
    | mov =>
      dsimp only
      by_cases hc : (Nat.ble (ins.dst + 1) fn.numRegs && Nat.ble (ins.src1 + 1) fn.numRegs) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        exact sim_wp_mov hctx hinv hf hi hk (by omega) (by omega)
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
        exact sim_wp_jmp hctx hinv hf hi hk (by rw [Nat.ble_eq] at hc; omega)
      · simp [hc]
    | jnz =>
      dsimp only
      by_cases hc :
          (Nat.ble (ins.src1 + 1) fn.numRegs && Nat.ble (ins.imm + 1) fn.code.length) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        exact sim_wp_jnz hctx hinv hf hi hk (by omega) (by omega)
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
      -- ZERO machine steps! `checkMem` is completely erased (`[]`, 0 bytes) in Mode V!
      dsimp only
      by_cases hc : (Nat.ble (ins.src1 + 1) fn.numRegs &&
          inBounds st.mem.length (nthNat st.regs ins.src1 % u64Mod) ins.imm) = true
      · simp only [hc, ↓reduceIte]
        exact .done ms ⟨⟨fn, hf, hrl, hnr⟩,
          by rw [hnext]; simpa [wpInstrX64Bytes, hk] using hinv.pc_eq,
          hinv.mem_len, hinv.rbx, hinv.r15, hinv.rsp, hinv.callee_untouched, hinv.depth_eq,
          hinv.fw_ex⟩
      · simp [hc]
    | checkDepth =>
      -- ZERO machine steps! `checkDepth` is completely erased (`[]`, 0 bytes) in Mode V!
      dsimp only
      by_cases hc : Nat.ble 1 st.remDepth = true
      · simp only [hc, ↓reduceIte]
        exact .done ms ⟨⟨fn, hf, hrl, hnr⟩,
          by rw [hnext]; simpa [wpInstrX64Bytes, hk] using hinv.pc_eq,
          hinv.mem_len, hinv.rbx, hinv.r15, hinv.rsp, hinv.callee_untouched, hinv.depth_eq,
          hinv.fw_ex⟩
      · simp [hc]
    | trap => trivial
    | bad => trivial

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
