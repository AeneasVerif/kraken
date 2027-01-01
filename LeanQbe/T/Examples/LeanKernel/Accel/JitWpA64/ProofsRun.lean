/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.ProofsOp
import LeanQbe.T.Logic.MemLemmas

/-!
# Mode-V Zero-SFI AArch64 Direct `Lqb0.Wp` Induction & `byteSem` Spec (`JitWpA64.ProofsRun`)

Composes:
1. `sim_wp`: 10-line structural induction directly on `Lqb0.Wp ctx.m st Q` (zero `fuel`, zero
   `GuardInv`, zero `sfiWrap`).
2. `sim_wp_epilogue` (`33..36`): 4-instruction restore (`LDP X19, X22`, `LDP X29, X30`,
   `ADD SP, 32`, `RET`) assembling `ReturnPost` + `JitWpPost`.
3. Entry stub simulation (`0..32`, composed inside `jitWpCompileMod_spec_wp` via
   `sim_wp_copy_input`, `sim_wp_zero_tail`, and `sim_wp_init_abi_and_call`): 32-byte stack
   prologue, input copy, dirty-arena tail zeroing, 6-register ABI init, `BL fn0`, and
   `sim_wpFnPrologue`.
4. Top-level Mode-V `Arm64.Native.byteSem` theorem `jitWpCompileMod_spec_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64
open Kraken.AArch64

public section

/-! ## 1. Direct Structural Induction on `Lqb0.Wp` (`sim_wp`) -/

/-- **Core Mode-V Soundness (`sim_wp`):** Direct structural induction on `Lqb0.Wp ctx.m st Q`!
Every `Wp`-verified `LQB0` execution runs to `WpAtOk` satisfying `Q` with zero SFI checks and zero
fuel metering! -/
theorem sim_wp {ctx : WpCtx} (hctx : WpCtxOk ctx) {st : ExecState} {Q : Nat × List Nat → Prop}
    (hwp : Lqb0.Wp ctx.m st Q) :
    ∀ ms, WpStateInv ctx st ms →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' => ∃ rc mem', Q (rc, mem') ∧ WpAtOk ctx rc mem' ms') ms := by
  induction hwp with
  | halt hstep hq =>
    intro ms hinv
    have hs := sim_wp_step hctx hinv
    rw [hstep] at hs
    exact eventually_weaken _ _ _ _ (fun ms' hok => ⟨_, _, hq, hok⟩) hs
  | step hstep _ ih =>
    intro ms hinv
    have hs := sim_wp_step hctx hinv
    rw [hstep] at hs
    exact wp_ev_trans hs ih

/-! ## 2. 4-Instruction Mode-V Epilogue (`33..36`) -/

private theorem wp_sp_sub32_align {ctx : WpCtx} (hctx : WpCtxOk ctx) :
    (UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)).toNat % 16 =
      0 := by
  have hsp := hctx.sp_align
  rw [UInt64.toNat_ofBitVec, BitVec.toNat_sub, BitVec.toNat_ofNat]
  change (2 ^ 64 - 32 % 2 ^ 64 + ctx.sEntry.regs.SP.toNat) % 2 ^ 64 % 16 = 0
  have hlt : ctx.sEntry.regs.SP.toNat < 2 ^ 64 := ctx.sEntry.regs.SP.toBitVec.isLt
  by_cases h32 : 32 ≤ ctx.sEntry.regs.SP.toNat
  · have hm : (2 ^ 64 - 32 % 2 ^ 64 + ctx.sEntry.regs.SP.toNat) % 2 ^ 64 =
        ctx.sEntry.regs.SP.toNat - 32 := by omega
    rw [hm]; omega
  · have hm : (2 ^ 64 - 32 % 2 ^ 64 + ctx.sEntry.regs.SP.toNat) % 2 ^ 64 =
        2 ^ 64 - 32 + ctx.sEntry.regs.SP.toNat := by omega
    rw [hm]; omega

private theorem wpMemInv_load_saved {ctx : WpCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {dmem : Mem 64} (hmem : WpMemInv ctx mem fw dmem) {idx : Nat} (hi : idx < 4) :
    ∃ z, Mem.loadInt dmem
        ((ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) + BitVec.ofNat 64 (8 * idx))
        8 = some z ∧
      BitVec.ofInt 64 z =
        (wpSavedStackWords ctx.sEntry)[idx]'(by simp [wpSavedStackWords]; exact hi) := by
  have h1 : (array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
      (wpSavedStackWords ctx.sEntry) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw ⋆ ctx.frameR)) dmem := by
    unfold WpMemInv at hmem; sep_ac hmem
  exact mem_loadInt_array64 (by simp [wpSavedStackWords]; exact hi) h1

private theorem wpMemInv_return_split {ctx : WpCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {dmem : Mem 64} {R0 : Mem 64 → Prop} {inRest : List (BitVec 64 × List UInt8)}
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0)) (hmem : WpMemInv ctx mem fw dmem) :
    ∃ m', dmem =⋆ Eq m' ⋆
      region (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) wpStackBound ⋆ R0 := by
  have hreg : ∀ m, array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
      (wpSavedStackWords ctx.sEntry) m →
      region (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) wpStackBound m := by
    intro m hm
    simpa [wpSavedStackWords, wpStackBound] using
      array64_to_region (by change 8 * 4 ≤ 2 ^ 64; decide) hm
  unfold WpMemInv at hmem; rw [hR] at hmem
  have hrearr :
      ((Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
          array64 ctx.frameBase fw ⋆ arenaMem inRest) ⋆
        (array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
          (wpSavedStackWords ctx.sEntry) ⋆ R0)) dmem := by sep_ac hmem
  obtain ⟨m1, m2, hu, hd, _, hm2⟩ := sep_iff.mp hrearr
  have hm2' := sep_mono hreg hm2
  have hcomb : (Eq m1 ⋆
      (region (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) wpStackBound ⋆ R0))
      dmem := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2'⟩
  refine ⟨m1, ?_⟩; sep_ac hcomb

private theorem sim_wp_epilogue {ctx : WpCtx} (hctx : WpCtxOk ctx)
    {scr0 scr1 : List UInt8} {R0 : Mem 64 → Prop} {inRest : List (BitVec 64 × List UInt8)}
    {scrLen rc : Nat} {mem : List Nat} {Q : Nat × Nat → Prop} {ms : MachineState}
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen)
    (hq : Q (rc, encodeBytesNat ((mem.drop ctx.inBs.length).take ctx.m.outLen)))
    (hok : WpAtOk ctx rc mem ms) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (ReturnPost arm64Machine ctx.sEntry ctx.ra wpStackBound R0
        [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen)]
        (JitWpPost ctx.m ctx.inBs scrLen Q)) ms := by
  obtain ⟨fw, _, hmem⟩ := hok.fw_ex
  have hspAl : ms.data.regs.SP.toNat % 16 = 0 := by rw [hok.sp]; exact wp_sp_sub32_align hctx
  let spLow := ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound
  have hspBv : ms.data.regs.SP.toBitVec = spLow := by rw [hok.sp, UInt64.toBitVec_ofBitVec]
  obtain ⟨z0, hz0, hbv0⟩ := wpMemInv_load_saved hmem (idx := 0) (by decide)
  obtain ⟨z1, hz1, hbv1⟩ := wpMemInv_load_saved hmem (idx := 1) (by decide)
  obtain ⟨z2, hz2, hbv2⟩ := wpMemInv_load_saved hmem (idx := 2) (by decide)
  obtain ⟨z3, hz3, hbv3⟩ := wpMemInv_load_saved hmem (idx := 3) (by decide)
  have hg33 : (lowerWpMod ctx.m)[33]? = some (iLdp64 .X19 .X22 .SP 0) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg34 : (lowerWpMod ctx.m)[34]? = some (iLdp64 .X29 .X30 .SP 16) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg35 : (lowerWpMod ctx.m)[35]? = some (iAddImm .SP .SP wpStackBound) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg36 : (lowerWpMod ctx.m)[36]? = some iRet := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  -- 33: LDP X19, X22, [SP, #0]
  have hz1' : Mem.loadInt ms.data.dmem (spLow + BitVec.ofNat 64 0 + 8#64) 8 = some z1 := by
    simpa [BitVec.add_zero] using hz1
  refine wp_ev_step1_bind
    (wp_step_ldp64_sp hctx hg33 hok.pc_eq hspAl (by rw [hspBv]; exact hz0)
      (by rw [hspBv]; exact hz1')) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * 34) := by rw [hms1]
  have hx0_1 : ms1.data.regs.X0 = UInt64.ofNat rc := by rw [hms1]; exact hok.x0_eq
  have hx19_1 : ms1.data.regs.X19 = ctx.sEntry.regs.X19 := by
    rw [hms1]; change UInt64.ofBitVec (BitVec.ofInt 64 z0) = _
    rw [hbv0]; exact UInt64.ofBitVec_toBitVec _
  have hx22_1 : ms1.data.regs.X22 = ctx.sEntry.regs.X22 := by
    rw [hms1]; change UInt64.ofBitVec (BitVec.ofInt 64 z1) = _
    rw [hbv1]; exact UInt64.ofBitVec_toBitVec _
  have hsp1 : ms1.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms1]; exact hok.sp
  have hu1 : ∀ r ∈ wpUntouchedRegs, ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms1]; exact untouched_setXReg (untouched_setXReg hok.callee_untouched (by simp)) (by simp)
  have hdmem1 : ms1.data.dmem = ms.data.dmem := by rw [hms1]
  clear hms1
  -- 34: LDP X29, X30, [SP, #16]
  have hspAl1 : ms1.data.regs.SP.toNat % 16 = 0 := by rw [hsp1]; exact wp_sp_sub32_align hctx
  have hspBv1 : ms1.data.regs.SP.toBitVec = spLow := by rw [hsp1, UInt64.toBitVec_ofBitVec]
  have hz3' : Mem.loadInt ms.data.dmem (spLow + BitVec.ofNat 64 16 + 8#64) 8 = some z3 := by
    rw [BitVec.add_assoc]; exact hz3
  refine wp_ev_step1_bind
    (wp_step_ldp64_sp hctx hg34 hpc1 hspAl1 (by rw [hdmem1, hspBv1]; exact hz2)
      (by rw [hdmem1, hspBv1]; exact hz3')) fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * 35) := by rw [hms2]
  have hx0_2 : ms2.data.regs.X0 = UInt64.ofNat rc := by rw [hms2]; exact hx0_1
  have hx19_2 : ms2.data.regs.X19 = ctx.sEntry.regs.X19 := by rw [hms2]; exact hx19_1
  have hx22_2 : ms2.data.regs.X22 = ctx.sEntry.regs.X22 := by rw [hms2]; exact hx22_1
  have hx29_2 : ms2.data.regs.X29 = ctx.sEntry.regs.X29 := by
    rw [hms2]; change UInt64.ofBitVec (BitVec.ofInt 64 z2) = _
    rw [hbv2]; exact UInt64.ofBitVec_toBitVec _
  have hx30_2 : ms2.data.regs.X30 = ctx.sEntry.regs.X30 := by
    rw [hms2]; change UInt64.ofBitVec (BitVec.ofInt 64 z3) = _
    rw [hbv3]; exact UInt64.ofBitVec_toBitVec _
  have hsp2 : ms2.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms2]; exact hsp1
  have hcallee2 : ∀ r ∈ [XReg.X20, .X21, .X23, .X24, .X25, .X26, .X27, .X28],
      ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    intro r hr; rw [hms2]
    have hne30 : r ≠ .X30 := by
      rcases (by simpa using hr) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne29 : r ≠ .X29 := by
      rcases (by simpa using hr) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hstep1 : ((ms1.data.regs.setXReg .X29 (BitVec.ofInt 64 z2)).setXReg .X30
        (BitVec.ofInt 64 z3)).getXReg r = ms1.data.regs.getXReg r := by
      rw [reg_getXReg_setXReg_ne _ hne30.symm, reg_getXReg_setXReg_ne _ hne29.symm]
    exact hstep1.trans (hu1 r (by
      simp only [wpUntouchedRegs]
      rcases (by simpa using hr) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  have hdmem2 : ms2.data.dmem = ms.data.dmem := by rw [hms2]; exact hdmem1
  clear hms2
  -- 35: ADD SP, SP, #32
  refine wp_ev_step1_bind (wp_step_addImm hctx hg35 hpc2) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * 36) := by rw [hms3]
  have hx0_3 : ms3.data.regs.X0 = UInt64.ofNat rc := by
    rw [hms3]; dsimp only [Reg64s.setRegOrSp64]; exact hx0_2
  have hx19_3 : ms3.data.regs.X19 = ctx.sEntry.regs.X19 := by
    rw [hms3]; dsimp only [Reg64s.setRegOrSp64]; exact hx19_2
  have hx22_3 : ms3.data.regs.X22 = ctx.sEntry.regs.X22 := by
    rw [hms3]; dsimp only [Reg64s.setRegOrSp64]; exact hx22_2
  have hx29_3 : ms3.data.regs.X29 = ctx.sEntry.regs.X29 := by
    rw [hms3]; dsimp only [Reg64s.setRegOrSp64]; exact hx29_2
  have hx30_3 : ms3.data.regs.X30 = ctx.sEntry.regs.X30 := by
    rw [hms3]; dsimp only [Reg64s.setRegOrSp64]; exact hx30_2
  have hcallee3 : ∀ r ∈ [XReg.X20, .X21, .X23, .X24, .X25, .X26, .X27, .X28],
      ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms3]; intro r hr
    have hspEq : (ms2.data.regs.setRegOrSp64 .SP
        (ms2.data.regs.getRegOrSp64 .SP + BitVec.ofNat 64 wpStackBound)).getXReg r =
        ms2.data.regs.getXReg r := by cases r <;> rfl
    rw [hspEq]; exact hcallee2 r hr
  have hsp3 : ms3.data.regs.SP = ctx.sEntry.regs.SP := by
    rw [hms3]; change UInt64.ofBitVec (ms2.data.regs.SP.toBitVec + BitVec.ofNat 64 wpStackBound) = _
    rw [hsp2, UInt64.toBitVec_ofBitVec]; dsimp only [spLow]; rw [BitVec.sub_add_cancel]
  have hdmem3 : ms3.data.dmem = ms.data.dmem := by rw [hms3]; exact hdmem2
  clear hms3
  -- 36: RET
  refine wp_ev_step1 (wp_step_ret hctx hg36 hpc3) (.done _ ?_)
  have hpcEnd : Int64.ofInt ms3.data.regs.X30.toBitVec.signed = ctx.ra := by
    have h30 : ms3.data.regs.X30 = ctx.ra.toUInt64 := hx30_3.trans hctx.ra_eq
    rw [h30]; exact int64_ofInt_signed ctx.ra
  have hmem3 : WpMemInv ctx mem fw ms3.data.dmem := by rw [hdmem3]; exact hmem
  have h1 : (Eq ((memToBytes mem).At ctx.arenaBase) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
        array64 spLow (wpSavedStackWords ctx.sEntry) ⋆ ctx.frameR)) ms3.data.dmem := by
    unfold WpMemInv at hmem3; dsimp only [spLow]; sep_ac hmem3
  have hlen0 : (memToBytes mem).length = ctx.arenaLen := by rw [memToBytes_length, hok.mem_len]
  have hload0 : ms3.data.dmem.loadBytes ctx.arenaBase ctx.arenaLen = some (memToBytes mem) := by
    rw [← hlen0]
    have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha
    exact loadBytes_sep_At (by omega : (memToBytes mem).length ≤ 2 ^ 64) h1
  have hcal : arm64BenchAbi.calleeSavedOk ctx.sEntry ms3.data := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hx19_3
    · exact hcallee3 .X20 (by simp)
    · exact hcallee3 .X21 (by simp)
    · exact hx22_3
    · exact hcallee3 .X23 (by simp)
    · exact hcallee3 .X24 (by simp)
    · exact hcallee3 .X25 (by simp)
    · exact hcallee3 .X26 (by simp)
    · exact hcallee3 .X27 (by simp)
    · exact hcallee3 .X28 (by simp)
    · exact hx29_3
  refine ⟨hpcEnd, hcal, hsp3, ⟨#[memToBytes mem], ⟨rfl, fun k hk => by
        match k with
        | 0 => simpa [List.getD] using hload0
        | k + 1 => have : k + 1 < 1 := hk; omega⟩, ?_⟩,
    wpMemInv_return_split hR hmem3⟩
  dsimp only [arm64Machine, arm64BenchAbi, JitWpPost, decodeJitWpOk]
  have hx0End : (ms3.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 rc := by
    change ms3.data.regs.X0.toBitVec = _; rw [hx0_3, UInt64.toBitVec_ofNat']
  refine ⟨rfl, ?_, ?_⟩
  · change (memToBytes mem).length = _; rw [hlen0, harenaEq]
  · rw [hx0End, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hok.rc_lt]
    simpa [encodeBytesU8_memToBytes_slice] using hq

/-! ## 3. Compact Mode-V Entry Stub Simulation (`0..32`) -/

private def WpCopyMemInv (ctx : WpCtx) (buf : List UInt8) (fw : List (BitVec 64))
    (dmem : Mem 64) : Prop :=
  (Eq (ctx.inBs.At ctx.inPtr) ⋆
    Eq (buf.At ctx.arenaBase) ⋆
    array64 ctx.frameBase fw ⋆
    array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
      (wpSavedStackWords ctx.sEntry) ⋆
    ctx.frameR) dmem

private theorem region_32_to_array64 (a : BitVec 64) {m : Mem 64} (hm : region a 32 m) :
    ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 a ws m :=
  region_n_to_array64 a 4 (by decide) hm

private theorem sim_wp_copy_input {ctx : WpCtx} (hctx : WpCtxOk ctx) {fw : List (BitVec 64)}
    {scrLen : Nat} (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen) :
    ∀ (rem idx : Nat) (buf : List UInt8) (ms : MachineState),
      idx + rem = ctx.inBs.length →
      buf.length = ctx.arenaLen →
      (∀ j < idx, buf[j]? = ctx.inBs[j]?) →
      ms.pc = ctx.baseAddr + Int64.ofNat (4 * 8) →
      ms.data.regs.X1 = UInt64.ofNat ctx.inBs.length →
      ms.data.regs.X3 = UInt64.ofNat ctx.arenaLen →
      ms.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 idx) →
      ms.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 idx) →
      ms.data.regs.X11 = UInt64.ofNat rem →
      ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
      ms.data.regs.X22 = UInt64.ofBitVec ctx.frameBase →
      ms.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) →
      (∀ r ∈ wpUntouchedRegs, ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
      WpCopyMemInv ctx buf fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' => ∃ buf' : List UInt8,
          buf'.length = ctx.arenaLen ∧
          (∀ j < ctx.inBs.length, buf'[j]? = ctx.inBs[j]?) ∧
          ms'.pc = ctx.baseAddr + Int64.ofNat (4 * 15) ∧
          ms'.data.regs.X1 = UInt64.ofNat ctx.inBs.length ∧
          ms'.data.regs.X3 = UInt64.ofNat ctx.arenaLen ∧
          ms'.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 ctx.inBs.length) ∧
          ms'.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase ∧
          ms'.data.regs.X22 = UInt64.ofBitVec ctx.frameBase ∧
          ms'.data.regs.SP = UInt64.ofBitVec
            (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) ∧
          (∀ r ∈ wpUntouchedRegs, ms'.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) ∧
          WpCopyMemInv ctx buf' fw ms'.data.dmem) ms := by
  intro rem
  induction rem with
  | zero =>
    intro idx buf ms hsum hbufLen hpre hpc hx1 hx3 _ hx10 hx11 hx19 hx22 hsp hu hmem
    have hidx : idx = ctx.inBs.length := by omega
    subst hidx
    have hg8 : (lowerWpMod ctx.m)[8]? = some (iCbz .X11 (relBytes 28)) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hstep := wp_step_cbz hctx hg8 hpc (toIdx := 15) (by omega)
    have hz : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = true := by
      change (ms.data.regs.X11.toBitVec == 0#64) = true; rw [hx11]; rfl
    rw [hz] at hstep; simp only [↓reduceIte] at hstep
    exact wp_ev_step1 hstep
      (.done _ ⟨buf, hbufLen, hpre, rfl, hx1, hx3, hx10, hx19, hx22, hsp, hu, hmem⟩)
  | succ rem' ih =>
    intro idx buf ms hsum hbufLen hpre hpc hx1 hx3 hx9 hx10 hx11 hx19 hx22 hsp hu hmem
    have hinLt : idx < ctx.inBs.length := by omega
    have hbufIdxLt : idx < buf.length := by omega
    have hremLt : rem' + 1 < 2 ^ 64 := by have hi := hctx.in_le; dsimp only [maxBufLen] at hi; omega
    have hg8 : (lowerWpMod ctx.m)[8]? = some (iCbz .X11 (relBytes 28)) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hg9 : (lowerWpMod ctx.m)[9]? = some (iLdrb .X12 (.reg .X9) 0) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hg10 : (lowerWpMod ctx.m)[10]? = some (iStrb .X12 (.reg .X10) 0) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hg11 : (lowerWpMod ctx.m)[11]? = some (iAddImm (.reg .X9) (.reg .X9) 1) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hg12 : (lowerWpMod ctx.m)[12]? = some (iAddImm (.reg .X10) (.reg .X10) 1) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hg13 : (lowerWpMod ctx.m)[13]? = some (iSubImm (.reg .X11) (.reg .X11) 1) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hg14 : (lowerWpMod ctx.m)[14]? = some (iB (relBytes (-24))) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hstep8 := wp_step_cbz hctx hg8 hpc (toIdx := 15) (by omega)
    have hnz : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = false := by
      change (ms.data.regs.X11.toBitVec == 0#64) = false; rw [hx11, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at this
      change rem' + 1 = 0 at this; omega
    rw [hnz] at hstep8; simp only [Bool.false_eq_true, ↓reduceIte] at hstep8
    refine wp_ev_step1 hstep8 ?_
    let b := ctx.inBs[idx]'hinLt
    have hsliceIn : (ctx.inBs.drop idx).take 1 = [b] := by
      rw [List.drop_eq_getElem_cons hinLt]; rfl
    have hinSz : ctx.inBs.length ≤ 2 ^ 64 := by
      have hi := hctx.in_le; dsimp only [maxBufLen] at hi; omega
    have hldIn : Mem.loadInt ms.data.dmem (ctx.inPtr + BitVec.ofNat 64 idx) 1 =
        some (Int.ofBytes [b]) := by
      have h1 : (Eq (ctx.inBs.At ctx.inPtr) ⋆
          (Eq (buf.At ctx.arenaBase) ⋆ array64 ctx.frameBase fw ⋆
            array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
              (wpSavedStackWords ctx.sEntry) ⋆ ctx.frameR)) ms.data.dmem := by
        unfold WpCopyMemInv at hmem; sep_ac hmem
      have hl := mem_loadInt_bytes_slice (addr := idx) (w := 1) hinSz (by omega) h1
      rwa [hsliceIn] at hl
    have hx9Addr : (ms.data.regs.getXReg .X9).toBitVec + BitVec.ofNat 64 0 =
        ctx.inPtr + BitVec.ofNat 64 idx := by
      change ms.data.regs.X9.toBitVec + 0#64 = _
      rw [hx9, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
    refine wp_ev_step1_bind
      (wp_step_ldrb_reg hctx hg9 (ms := { data := ms.data, pc := _ }) rfl
        (by rw [hx9Addr]; exact hldIn))
      fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * 10) := by rw [hms1]
    have hx12_1 : ms1.data.regs.X12 = UInt64.ofBitVec (b.toBitVec.zeroExtend 64) := by
      rw [hms1]; change UInt64.ofBitVec ((BitVec.ofInt 8 (Int.ofBytes [b])).zeroExtend 64) = _
      apply congrArg UInt64.ofBitVec; apply BitVec.eq_of_toNat_eq
      simp only [Int.ofBytes_cons, BitVec.toNat_ofInt, BitVec.toNat_setWidth]
      have hlt : b.toNat < 256 := b.toFin.isLt
      change ((0 * 256 + (b.toNat : Int)) % 256).toNat % 2 ^ 64 = b.toNat % 2 ^ 64; omega
    have hbufSz : buf.length ≤ 2 ^ 64 := by
      have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
    have hbufSep : (Eq (buf.At ctx.arenaBase) ⋆
        (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
          array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
            (wpSavedStackWords ctx.sEntry) ⋆ ctx.frameR)) ms1.data.dmem := by
      rw [hms1]; unfold WpCopyMemInv at hmem; sep_ac hmem
    obtain ⟨hldBuf, hstBuf⟩ :=
      mem_storeInt_bytes_slice (addr := idx) (w := 1) b.toBitVec.toInt hbufSz (by omega) hbufSep
    rw [memToBytes_set_u8 buf idx b hbufIdxLt] at hstBuf
    have hx10Addr : (ms1.data.regs.getXReg .X10).toBitVec + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 idx := by
      rw [hms1]; change ms.data.regs.X10.toBitVec + 0#64 = _
      rw [hx10, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
    refine wp_ev_step1_bind (wp_step_strb_reg hctx hg10 hpc1 (by rw [hx10Addr]; exact hldBuf))
      fun ms2 hms2 => ?_
    have htake8 : (((ms1.data.regs.getXReg .X12).toBitVec.take 32).take 8) = b.toBitVec := by
      change ((ms1.data.regs.X12.toBitVec.take 32).take 8) = _
      rw [hx12_1, UInt64.toBitVec_ofBitVec]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.take, BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_setWidth,
        Nat.shiftRight_zero]
      have hlt : b.toNat < 256 := b.toFin.isLt
      change b.toNat % 2 ^ 64 % 2 ^ 32 % 2 ^ 8 = b.toNat; omega
    have hmem2 : WpCopyMemInv ctx (buf.set idx b) fw ms2.data.dmem := by
      rw [hms2]; dsimp only; rw [hx10Addr, htake8]; unfold WpCopyMemInv; sep_ac hstBuf
    have hx1_2 : ms2.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by rw [hms2, hms1]; exact hx1
    have hx3_2 : ms2.data.regs.X3 = UInt64.ofNat ctx.arenaLen := by rw [hms2, hms1]; exact hx3
    have hx9_2 : ms2.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 idx) := by
      rw [hms2, hms1]; exact hx9
    have hx10_2 : ms2.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 idx) := by
      rw [hms2, hms1]; exact hx10
    have hx11_2 : ms2.data.regs.X11 = UInt64.ofNat (rem' + 1) := by rw [hms2, hms1]; exact hx11
    have hx19_2 : ms2.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
      rw [hms2, hms1]; exact hx19
    have hx22_2 : ms2.data.regs.X22 = UInt64.ofBitVec ctx.frameBase := by
      rw [hms2, hms1]; exact hx22
    have hsp2 : ms2.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by
      rw [hms2, hms1]; exact hsp
    have hu2 : ∀ r ∈ wpUntouchedRegs, ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms2, hms1]; exact untouched_setXReg (r := .X12) hu (by simp)
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * 11) := by rw [hms2]
    clear hms2 hms1
    refine wp_ev_step1_bind (wp_step_addImm hctx hg11 hpc2) fun ms3 hms3 => ?_
    have hx1_3 : ms3.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx1_2
    have hx3_3 : ms3.data.regs.X3 = UInt64.ofNat ctx.arenaLen := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx3_2
    have hx9_3 : ms3.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms3]; change UInt64.ofBitVec (ms2.data.regs.X9.toBitVec + 1#64) = _
      rw [hx9_2, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hx10_3 : ms3.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 idx) := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx10_2
    have hx11_3 : ms3.data.regs.X11 = UInt64.ofNat (rem' + 1) := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx11_2
    have hx19_3 : ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx19_2
    have hx22_3 : ms3.data.regs.X22 = UInt64.ofBitVec ctx.frameBase := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx22_2
    have hsp3 : ms3.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hsp2
    have hu3 : ∀ r ∈ wpUntouchedRegs, ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms3]; exact untouched_setXReg (r := .X9) hu2 (by simp)
    have hmem3 : WpCopyMemInv ctx (buf.set idx b) fw ms3.data.dmem := by rw [hms3]; exact hmem2
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * 12) := by rw [hms3]
    clear hms3
    refine wp_ev_step1_bind (wp_step_addImm hctx hg12 hpc3) fun ms4 hms4 => ?_
    have hx1_4 : ms4.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by
      rw [hms4]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx1_3
    have hx3_4 : ms4.data.regs.X3 = UInt64.ofNat ctx.arenaLen := by
      rw [hms4]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx3_3
    have hx9_4 : ms4.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms4]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx9_3
    have hx10_4 : ms4.data.regs.X10 =
        UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms4]; change UInt64.ofBitVec (ms3.data.regs.X10.toBitVec + 1#64) = _
      rw [hx10_3, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hx11_4 : ms4.data.regs.X11 = UInt64.ofNat (rem' + 1) := by
      rw [hms4]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx11_3
    have hx19_4 : ms4.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
      rw [hms4]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx19_3
    have hx22_4 : ms4.data.regs.X22 = UInt64.ofBitVec ctx.frameBase := by
      rw [hms4]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx22_3
    have hsp4 : ms4.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by
      rw [hms4]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hsp3
    have hu4 : ∀ r ∈ wpUntouchedRegs, ms4.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms4]; exact untouched_setXReg (r := .X10) hu3 (by simp)
    have hmem4 : WpCopyMemInv ctx (buf.set idx b) fw ms4.data.dmem := by rw [hms4]; exact hmem3
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (4 * 13) := by rw [hms4]
    clear hms4
    refine wp_ev_step1_bind (wp_step_subImm hctx hg13 hpc4) fun ms5 hms5 => ?_
    have hx1_5 : ms5.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by
      rw [hms5]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx1_4
    have hx3_5 : ms5.data.regs.X3 = UInt64.ofNat ctx.arenaLen := by
      rw [hms5]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx3_4
    have hx9_5 : ms5.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms5]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx9_4
    have hx10_5 : ms5.data.regs.X10 =
        UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms5]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx10_4
    have hx11_5 : ms5.data.regs.X11 = UInt64.ofNat rem' := by
      rw [hms5]; change UInt64.ofBitVec (ms4.data.regs.X11.toBitVec - 1#64) = _
      rw [hx11_4]; apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat']
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hremLt, Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]; omega
    have hx19_5 : ms5.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
      rw [hms5]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx19_4
    have hx22_5 : ms5.data.regs.X22 = UInt64.ofBitVec ctx.frameBase := by
      rw [hms5]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx22_4
    have hsp5 : ms5.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by
      rw [hms5]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hsp4
    have hu5 : ∀ r ∈ wpUntouchedRegs, ms5.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms5]; exact untouched_setXReg (r := .X11) hu4 (by simp)
    have hmem5 : WpCopyMemInv ctx (buf.set idx b) fw ms5.data.dmem := by rw [hms5]; exact hmem4
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (4 * 14) := by rw [hms5]
    clear hms5
    refine wp_ev_step1 (wp_step_b_relBytes hctx hg14 hpc5 (toIdx := 8) (by omega)) ?_
    refine ih (idx + 1) (buf.set idx b)
      { data := ms5.data, pc := ctx.baseAddr + Int64.ofNat (4 * 8) }
      (by omega) (by rw [List.length_set]; exact hbufLen) ?_ rfl
      hx1_5 hx3_5 hx9_5 hx10_5 hx11_5 hx19_5 hx22_5 hsp5 hu5 hmem5
    intro j hj
    by_cases hjeq : j = idx
    · subst hjeq; rw [List.getElem?_set_self hbufIdxLt, List.getElem?_eq_getElem hinLt]
    · rw [List.getElem?_set_ne (by omega)]; exact hpre j (by omega)

private theorem sim_wp_zero_tail {ctx : WpCtx} (hctx : WpCtxOk ctx) {fw : List (BitVec 64)}
    {scrLen : Nat} (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen) :
    ∀ (rem idx : Nat) (buf : List UInt8) (ms : MachineState),
      idx + rem = ctx.arenaLen →
      ctx.inBs.length ≤ idx →
      buf.length = ctx.arenaLen →
      (∀ j < ctx.inBs.length, buf[j]? = ctx.inBs[j]?) →
      (∀ j, ctx.inBs.length ≤ j → j < idx → buf[j]? = some 0) →
      ms.pc = ctx.baseAddr + Int64.ofNat (4 * 17) →
      ms.data.regs.X1 = UInt64.ofNat ctx.inBs.length →
      ms.data.regs.X3 = UInt64.ofNat ctx.arenaLen →
      ms.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 idx) →
      ms.data.regs.X11 = UInt64.ofNat rem →
      ms.data.regs.X12 = UInt64.ofBitVec 0#64 →
      ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
      ms.data.regs.X22 = UInt64.ofBitVec ctx.frameBase →
      ms.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) →
      (∀ r ∈ wpUntouchedRegs, ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
      WpCopyMemInv ctx buf fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' =>
          ms'.pc = ctx.baseAddr + Int64.ofNat (4 * 22) ∧
          ms'.data.regs.X1 = UInt64.ofNat ctx.inBs.length ∧
          ms'.data.regs.X3 = UInt64.ofNat ctx.arenaLen ∧
          ms'.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase ∧
          ms'.data.regs.X22 = UInt64.ofBitVec ctx.frameBase ∧
          ms'.data.regs.SP = UInt64.ofBitVec
            (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) ∧
          (∀ r ∈ wpUntouchedRegs, ms'.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) ∧
          WpCopyMemInv ctx (ctx.inBs ++ List.replicate (ctx.m.outLen + scrLen) 0) fw
            ms'.data.dmem) ms := by
  intro rem
  induction rem with
  | zero =>
    intro idx buf ms hsum hge hbufLen hpre hzero hpc hx1 hx3 _ hx11 _ hx19 hx22 hsp hu hmem
    have hg17 : (lowerWpMod ctx.m)[17]? = some (iCbz .X11 (relBytes 20)) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hstep := wp_step_cbz hctx hg17 hpc (toIdx := 22) (by omega)
    have hz : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = true := by
      change (ms.data.regs.X11.toBitVec == 0#64) = true; rw [hx11]; rfl
    rw [hz] at hstep; simp only [↓reduceIte] at hstep
    have hbufEq : buf = ctx.inBs ++ List.replicate (ctx.m.outLen + scrLen) 0 := by
      apply List.ext_getElem (by simp [hbufLen, harenaEq]; omega)
      intro j hj1 hj2
      by_cases hlt : j < ctx.inBs.length
      · have hp := hpre j hlt
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlt] at hp
        rw [Option.some.inj hp, List.getElem_append_left hlt]
      · have hz' := hzero j (by omega) (by omega)
        rw [List.getElem?_eq_getElem hj1] at hz'
        rw [Option.some.inj hz', List.getElem_append_right (by omega), List.getElem_replicate]
    rw [hbufEq] at hmem
    exact wp_ev_step1 hstep (.done _ ⟨rfl, hx1, hx3, hx19, hx22, hsp, hu, hmem⟩)
  | succ rem' ih =>
    intro idx buf ms hsum hge hbufLen hpre hzero hpc hx1 hx3 hx10 hx11 hx12 hx19 hx22 hsp hu hmem
    have hbufIdxLt : idx < buf.length := by omega
    have hremLt : rem' + 1 < 2 ^ 64 := by
      have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
    have hg17 : (lowerWpMod ctx.m)[17]? = some (iCbz .X11 (relBytes 20)) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hg18 : (lowerWpMod ctx.m)[18]? = some (iStrb .X12 (.reg .X10) 0) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hg19 : (lowerWpMod ctx.m)[19]? = some (iAddImm (.reg .X10) (.reg .X10) 1) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hg20 : (lowerWpMod ctx.m)[20]? = some (iSubImm (.reg .X11) (.reg .X11) 1) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hg21 : (lowerWpMod ctx.m)[21]? = some (iB (relBytes (-16))) := by
      rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
    have hstep17 := wp_step_cbz hctx hg17 hpc (toIdx := 22) (by omega)
    have hnz : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = false := by
      change (ms.data.regs.X11.toBitVec == 0#64) = false; rw [hx11, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at this
      change rem' + 1 = 0 at this; omega
    rw [hnz] at hstep17; simp only [Bool.false_eq_true, ↓reduceIte] at hstep17
    refine wp_ev_step1 hstep17 ?_
    have hbufSz : buf.length ≤ 2 ^ 64 := by
      have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
    have hbufSep : (Eq (buf.At ctx.arenaBase) ⋆
        (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
          array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
            (wpSavedStackWords ctx.sEntry) ⋆ ctx.frameR)) ms.data.dmem := by
      unfold WpCopyMemInv at hmem; sep_ac hmem
    obtain ⟨hldBuf, hstBuf⟩ :=
      mem_storeInt_bytes_slice (addr := idx) (w := 1) (0 : UInt8).toBitVec.toInt
        hbufSz (by omega) hbufSep
    rw [memToBytes_set_u8 buf idx (0 : UInt8) hbufIdxLt] at hstBuf
    have hx10Addr : (ms.data.regs.getXReg .X10).toBitVec + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 idx := by
      change ms.data.regs.X10.toBitVec + 0#64 = _
      rw [hx10, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
    refine wp_ev_step1_bind
      (wp_step_strb_reg hctx hg18 (ms := { data := ms.data, pc := _ }) rfl
        (by rw [hx10Addr]; exact hldBuf)) fun ms1 hms1 => ?_
    have hv12 : (((ms.data.regs.getXReg .X12).toBitVec.take 32).take 8) = (0 : UInt8).toBitVec := by
      change ((ms.data.regs.X12.toBitVec.take 32).take 8) = _
      rw [hx12, UInt64.toBitVec_ofBitVec]; rfl
    have hmem1 : WpCopyMemInv ctx (buf.set idx 0) fw ms1.data.dmem := by
      rw [hms1]; dsimp only; rw [hx10Addr, hv12]; unfold WpCopyMemInv; sep_ac hstBuf
    have hregs1 : ms1.data.regs = ms.data.regs := by rw [hms1]
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * 19) := by rw [hms1]
    clear hms1
    refine wp_ev_step1_bind (wp_step_addImm hctx hg19 hpc1) fun ms2 hms2 => ?_
    have hx1_2 : ms2.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by
      rw [hms2]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; rw [hregs1]; exact hx1
    have hx3_2 : ms2.data.regs.X3 = UInt64.ofNat ctx.arenaLen := by
      rw [hms2]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; rw [hregs1]; exact hx3
    have hx10_2 : ms2.data.regs.X10 =
        UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms2]; change UInt64.ofBitVec (ms1.data.regs.X10.toBitVec + 1#64) = _
      rw [hregs1, hx10, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hx11_2 : ms2.data.regs.X11 = UInt64.ofNat (rem' + 1) := by
      rw [hms2]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; rw [hregs1]; exact hx11
    have hx12_2 : ms2.data.regs.X12 = UInt64.ofBitVec 0#64 := by
      rw [hms2]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; rw [hregs1]; exact hx12
    have hx19_2 : ms2.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
      rw [hms2]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; rw [hregs1]; exact hx19
    have hx22_2 : ms2.data.regs.X22 = UInt64.ofBitVec ctx.frameBase := by
      rw [hms2]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; rw [hregs1]; exact hx22
    have hsp2 : ms2.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by
      rw [hms2]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; rw [hregs1]; exact hsp
    have hu2 : ∀ r ∈ wpUntouchedRegs, ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms2]; exact untouched_setXReg (r := .X10) (by rw [hregs1]; exact hu) (by simp)
    have hmem2 : WpCopyMemInv ctx (buf.set idx 0) fw ms2.data.dmem := by rw [hms2]; exact hmem1
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * 20) := by rw [hms2]
    clear hms2
    refine wp_ev_step1_bind (wp_step_subImm hctx hg20 hpc2) fun ms3 hms3 => ?_
    have hx1_3 : ms3.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx1_2
    have hx3_3 : ms3.data.regs.X3 = UInt64.ofNat ctx.arenaLen := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx3_2
    have hx10_3 : ms3.data.regs.X10 =
        UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx10_2
    have hx11_3 : ms3.data.regs.X11 = UInt64.ofNat rem' := by
      rw [hms3]; change UInt64.ofBitVec (ms2.data.regs.X11.toBitVec - 1#64) = _
      rw [hx11_2]; apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat']
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hremLt, Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]; omega
    have hx12_3 : ms3.data.regs.X12 = UInt64.ofBitVec 0#64 := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx12_2
    have hx19_3 : ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx19_2
    have hx22_3 : ms3.data.regs.X22 = UInt64.ofBitVec ctx.frameBase := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hx22_2
    have hsp3 : ms3.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by
      rw [hms3]; dsimp only [Reg64s.setRegOrSp64, Reg64s.setXReg]; exact hsp2
    have hu3 : ∀ r ∈ wpUntouchedRegs, ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms3]; exact untouched_setXReg (r := .X11) hu2 (by simp)
    have hmem3 : WpCopyMemInv ctx (buf.set idx 0) fw ms3.data.dmem := by rw [hms3]; exact hmem2
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * 21) := by rw [hms3]
    clear hms3
    refine wp_ev_step1 (wp_step_b_relBytes hctx hg21 hpc3 (toIdx := 17) (by omega)) ?_
    refine ih (idx + 1) (buf.set idx 0)
      { data := ms3.data, pc := ctx.baseAddr + Int64.ofNat (4 * 17) }
      (by omega) (by omega) (by rw [List.length_set]; exact hbufLen)
      (fun j hj => by rw [List.getElem?_set_ne (by omega)]; exact hpre j hj)
      (fun j hj1 hj2 => by
        by_cases hjeq : j = idx
        · subst hjeq; rw [List.getElem?_set_self hbufIdxLt]
        · rw [List.getElem?_set_ne (by omega)]; exact hzero j hj1 (by omega))
      rfl hx1_3 hx3_3 hx10_3 hx11_3 hx12_3 hx19_3 hx22_3 hsp3 hu3 hmem3

private theorem sim_wp_init_abi_and_call {ctx : WpCtx} (hctx : WpCtxOk ctx) {scrLen : Nat}
    {st0 : ExecState} {fn0 : FlatFn0} {rest : List FlatFn0} {fw0 : List (BitVec 64)}
    {ms : MachineState}
    (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen)
    (hfs : ctx.m.fns = fn0 :: rest)
    (hfn0Idx : st0.fnIdx = 0) (hpc0 : st0.pc = 0) (hfr0 : st0.frames = [])
    (hdep0 : st0.remDepth = ctx.m.maxDepth)
    (hregs0 : st0.regs =
      [0, ctx.inBs.length, ctx.inBs.length, ctx.m.outLen, ctx.inBs.length + ctx.m.outLen, scrLen] ++
      List.replicate (fn0.numRegs - abiNumArgs) 0)
    (hmemLen0 : st0.mem.length = ctx.arenaLen)
    (hfwLen : fw0.length = jitWpFrameBufWords ctx.m.maxDepth)
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * 22))
    (hx1 : ms.data.regs.X1 = UInt64.ofNat ctx.inBs.length)
    (hx3 : ms.data.regs.X3 = UInt64.ofNat ctx.arenaLen)
    (hx19 : ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase)
    (hx22 : ms.data.regs.X22 = UInt64.ofBitVec ctx.frameBase)
    (hsp : ms.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound))
    (hu : ∀ r ∈ wpUntouchedRegs, ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r)
    (hmem : WpMemInv ctx st0.mem fw0 ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (WpStateInv ctx st0) ms := by
  have hslotLt : ∀ r < 6, r < fw0.length := by
    intro r hr; rw [hfwLen]; unfold jitWpFrameBufWords
    dsimp only [jitWpFrameWords, jitFrameWords]; omega
  have hx22Slot : ∀ r, ctx.frameBase + BitVec.ofNat 64 (8 * r) =
      ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * 0 + r)) := by
    intro r; simp [jitWpFrameWords, jitFrameWords]
  have houtLt32 : ctx.m.outLen < u32Mod := by
    have h1 := (headerOk_bounds hctx.hdr_ok).1; dsimp only [maxBufLen, u32Mod] at h1 ⊢; omega
  have hg22 : (lowerWpMod ctx.m)[22]? = some (iStr64 .XZR (.reg .X22) 0) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg23 : (lowerWpMod ctx.m)[23]? = some (iStr64 (.reg .X1) (.reg .X22) 8) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg24 : (lowerWpMod ctx.m)[24]? = some (iStr64 (.reg .X1) (.reg .X22) 16) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg25 : (lowerWpMod ctx.m)[25]? = some (iMovz .X9 (ctx.m.outLen % 65536) .LSL0) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg26 : (lowerWpMod ctx.m)[26]? =
      some (iMovk .X9 ((ctx.m.outLen / 65536) % 65536) .LSL16) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg27 : (lowerWpMod ctx.m)[27]? = some (iStr64 (.reg .X9) (.reg .X22) 24) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg28 : (lowerWpMod ctx.m)[28]? = some (iAddReg .X9 .X1 .X9) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg29 : (lowerWpMod ctx.m)[29]? = some (iStr64 (.reg .X9) (.reg .X22) 32) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg30 : (lowerWpMod ctx.m)[30]? = some (iSubReg .X10 .X3 .X9) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg31 : (lowerWpMod ctx.m)[31]? = some (iStr64 (.reg .X10) (.reg .X22) 40) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  have hg32 : (lowerWpMod ctx.m)[32]? = some (iBl (relBytes 20)) := by
    rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
  -- 22: STR XZR, [X22, #0]
  obtain ⟨⟨z0, hz0⟩, hst0⟩ := wpMemInv_store_frame (idx := 0) 0#64 hmem (hslotLt 0 (by decide))
  refine wp_ev_step1_bind (wp_step_str64_reg hctx hg22 hpc
    (by change Mem.loadInt _ (ms.data.regs.X22.toBitVec + 0#64) 8 = _
        rw [hx22, UInt64.toBitVec_ofBitVec]; exact hz0)) fun ms1 hms1 => ?_
  let fw1 := fw0.set 0 0#64
  have hmem1 : WpMemInv ctx st0.mem fw1 ms1.data.dmem := by
    rw [hms1]; dsimp only [fw1, Reg64s.getRegOrZr64]
    change WpMemInv _ _ _ (Mem.storeInt _ (ms.data.regs.X22.toBitVec + 0#64) 8 _)
    rw [hx22, UInt64.toBitVec_ofBitVec]; exact hst0
  have hregs1 : ms1.data.regs = ms.data.regs := by rw [hms1]
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * 23) := by rw [hms1]
  clear hms1
  -- 23: STR X1, [X22, #8]
  obtain ⟨⟨z1, hz1⟩, hst1⟩ := wpMemInv_store_frame (idx := 1) (BitVec.ofNat 64 ctx.inBs.length)
    hmem1 (by simp [fw1]; exact hslotLt 1 (by decide))
  refine wp_ev_step1_bind (wp_step_str64_reg hctx hg23 hpc1
    (by change Mem.loadInt _ (ms1.data.regs.X22.toBitVec + 8#64) 8 = _
        rw [hregs1, hx22, UInt64.toBitVec_ofBitVec]; exact hz1)) fun ms2 hms2 => ?_
  let fw2 := fw1.set 1 (BitVec.ofNat 64 ctx.inBs.length)
  have hmem2 : WpMemInv ctx st0.mem fw2 ms2.data.dmem := by
    rw [hms2]; dsimp only [fw2, Reg64s.getRegOrZr64, Reg64s.getXReg]
    change WpMemInv _ _ _
      (Mem.storeInt _ (ms1.data.regs.X22.toBitVec + 8#64) 8 ms1.data.regs.X1.toBitVec.toInt)
    rw [hregs1, hx22, hx1, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat']; exact hst1
  have hregs2 : ms2.data.regs = ms.data.regs := by rw [hms2]; exact hregs1
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * 24) := by rw [hms2]
  clear hms2
  -- 24: STR X1, [X22, #16]
  obtain ⟨⟨z2, hz2⟩, hst2⟩ := wpMemInv_store_frame (idx := 2) (BitVec.ofNat 64 ctx.inBs.length)
    hmem2 (by simp [fw2, fw1]; exact hslotLt 2 (by decide))
  refine wp_ev_step1_bind (wp_step_str64_reg hctx hg24 hpc2
    (by change Mem.loadInt _ (ms2.data.regs.X22.toBitVec + 16#64) 8 = _
        rw [hregs2, hx22, UInt64.toBitVec_ofBitVec]; exact hz2)) fun ms3 hms3 => ?_
  let fw3 := fw2.set 2 (BitVec.ofNat 64 ctx.inBs.length)
  have hmem3 : WpMemInv ctx st0.mem fw3 ms3.data.dmem := by
    rw [hms3]; dsimp only [fw3, Reg64s.getRegOrZr64, Reg64s.getXReg]
    change WpMemInv _ _ _
      (Mem.storeInt _ (ms2.data.regs.X22.toBitVec + 16#64) 8 ms2.data.regs.X1.toBitVec.toInt)
    rw [hregs2, hx22, hx1, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat']; exact hst2
  have hregs3 : ms3.data.regs = ms.data.regs := by rw [hms3]; exact hregs2
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * 25) := by rw [hms3]
  clear hms3
  -- 25..26: MOVZ/MOVK X9, outLen
  refine wp_ev_step1_bind (wp_step_movz hctx hg25 hpc3) fun ms4 hms4 => ?_
  refine wp_ev_step1_bind (wp_step_movk hctx hg26 (by rw [hms4])) fun ms5 hms5 => ?_
  have hx9_5 : ms5.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 ctx.m.outLen) := by
    rw [hms5, hms4]
    have hcl := bv64_constLo_eq ctx.m.outLen
    rw [Nat.mod_eq_of_lt houtLt32] at hcl
    exact congrArg UInt64.ofBitVec hcl
  have hx1_5 : ms5.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by
    rw [hms5, hms4]; dsimp only [Reg64s.setXReg]; rw [hregs3]; exact hx1
  have hx3_5 : ms5.data.regs.X3 = UInt64.ofNat ctx.arenaLen := by
    rw [hms5, hms4]; dsimp only [Reg64s.setXReg]; rw [hregs3]; exact hx3
  have hx19_5 : ms5.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
    rw [hms5, hms4]; dsimp only [Reg64s.setXReg]; rw [hregs3]; exact hx19
  have hx22_5 : ms5.data.regs.X22 = UInt64.ofBitVec ctx.frameBase := by
    rw [hms5, hms4]; dsimp only [Reg64s.setXReg]; rw [hregs3]; exact hx22
  have hsp5 : ms5.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by
    rw [hms5, hms4]; dsimp only [Reg64s.setXReg]; rw [hregs3]; exact hsp
  have hu5 : ∀ r ∈ wpUntouchedRegs, ms5.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms5, hms4]
    exact untouched_setXReg (r := .X9)
      (untouched_setXReg (r := .X9) (by rw [hregs3]; exact hu) (by simp)) (by simp)
  have hmem5 : WpMemInv ctx st0.mem fw3 ms5.data.dmem := by rw [hms5, hms4]; exact hmem3
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (4 * 27) := by rw [hms5]
  clear hms5 hms4
  -- 27: STR X9, [X22, #24]
  obtain ⟨⟨z3, hz3⟩, hst3⟩ := wpMemInv_store_frame (idx := 3) (BitVec.ofNat 64 ctx.m.outLen)
    hmem5 (by simp [fw3, fw2, fw1]; exact hslotLt 3 (by decide))
  refine wp_ev_step1_bind (wp_step_str64_reg hctx hg27 hpc5
    (by change Mem.loadInt _ (ms5.data.regs.X22.toBitVec + 24#64) 8 = _
        rw [hx22_5, UInt64.toBitVec_ofBitVec]; exact hz3)) fun ms6 hms6 => ?_
  let fw4 := fw3.set 3 (BitVec.ofNat 64 ctx.m.outLen)
  have hmem6 : WpMemInv ctx st0.mem fw4 ms6.data.dmem := by
    rw [hms6]; dsimp only [fw4, Reg64s.getRegOrZr64, Reg64s.getXReg]
    change WpMemInv _ _ _
      (Mem.storeInt _ (ms5.data.regs.X22.toBitVec + 24#64) 8 ms5.data.regs.X9.toBitVec.toInt)
    rw [hx9_5, hx22_5, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]; exact hst3
  have hregs6 : ms6.data.regs = ms5.data.regs := by rw [hms6]
  have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat (4 * 28) := by rw [hms6]
  clear hms6
  -- 28: ADD X9, X1, X9
  refine wp_ev_step1_bind (wp_step_addReg hctx hg28 hpc6) fun ms7 hms7 => ?_
  have hx9_7 : ms7.data.regs.X9 =
      UInt64.ofBitVec (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen)) := by
    rw [hms7]; change UInt64.ofBitVec (ms6.data.regs.X1.toBitVec + ms6.data.regs.X9.toBitVec) = _
    rw [hregs6, hx1_5, hx9_5, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofBitVec, ← BitVec.ofNat_add]
  have hx3_7 : ms7.data.regs.X3 = UInt64.ofNat ctx.arenaLen := by
    rw [hms7]; dsimp only [Reg64s.setXReg]; rw [hregs6]; exact hx3_5
  have hx19_7 : ms7.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
    rw [hms7]; dsimp only [Reg64s.setXReg]; rw [hregs6]; exact hx19_5
  have hx22_7 : ms7.data.regs.X22 = UInt64.ofBitVec ctx.frameBase := by
    rw [hms7]; dsimp only [Reg64s.setXReg]; rw [hregs6]; exact hx22_5
  have hsp7 : ms7.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by
    rw [hms7]; dsimp only [Reg64s.setXReg]; rw [hregs6]; exact hsp5
  have hu7 : ∀ r ∈ wpUntouchedRegs, ms7.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms7]; exact untouched_setXReg (r := .X9) (by rw [hregs6]; exact hu5) (by simp)
  have hmem7 : WpMemInv ctx st0.mem fw4 ms7.data.dmem := by rw [hms7]; exact hmem6
  have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat (4 * 29) := by rw [hms7]
  clear hms7
  -- 29: STR X9, [X22, #32]
  obtain ⟨⟨z4, hz4⟩, hst4⟩ := wpMemInv_store_frame (idx := 4)
    (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen)) hmem7
    (by simp [fw4, fw3, fw2, fw1]; exact hslotLt 4 (by decide))
  refine wp_ev_step1_bind (wp_step_str64_reg hctx hg29 hpc7
    (by change Mem.loadInt _ (ms7.data.regs.X22.toBitVec + 32#64) 8 = _
        rw [hx22_7, UInt64.toBitVec_ofBitVec]; exact hz4)) fun ms8 hms8 => ?_
  let fw5 := fw4.set 4 (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen))
  have hmem8 : WpMemInv ctx st0.mem fw5 ms8.data.dmem := by
    rw [hms8]; dsimp only [fw5, Reg64s.getRegOrZr64, Reg64s.getXReg]
    change WpMemInv _ _ _
      (Mem.storeInt _ (ms7.data.regs.X22.toBitVec + 32#64) 8 ms7.data.regs.X9.toBitVec.toInt)
    rw [hx9_7, hx22_7, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]; exact hst4
  have hregs8 : ms8.data.regs = ms7.data.regs := by rw [hms8]
  have hpc8 : ms8.pc = ctx.baseAddr + Int64.ofNat (4 * 30) := by rw [hms8]
  clear hms8
  -- 30: SUB X10, X3, X9
  refine wp_ev_step1_bind (wp_step_subReg hctx hg30 hpc8) fun ms9 hms9 => ?_
  have hx10_9 : ms9.data.regs.X10 = UInt64.ofBitVec (BitVec.ofNat 64 scrLen) := by
    rw [hms9]; change UInt64.ofBitVec (ms8.data.regs.X3.toBitVec - ms8.data.regs.X9.toBitVec) = _
    rw [hregs8, hx3_7, hx9_7, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofBitVec, harenaEq,
      BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have hx19_9 : ms9.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
    rw [hms9]; dsimp only [Reg64s.setXReg]; rw [hregs8]; exact hx19_7
  have hx22_9 : ms9.data.regs.X22 = UInt64.ofBitVec ctx.frameBase := by
    rw [hms9]; dsimp only [Reg64s.setXReg]; rw [hregs8]; exact hx22_7
  have hsp9 : ms9.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) := by
    rw [hms9]; dsimp only [Reg64s.setXReg]; rw [hregs8]; exact hsp7
  have hu9 : ∀ r ∈ wpUntouchedRegs, ms9.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms9]; exact untouched_setXReg (r := .X10) (by rw [hregs8]; exact hu7) (by simp)
  have hmem9 : WpMemInv ctx st0.mem fw5 ms9.data.dmem := by rw [hms9]; exact hmem8
  have hpc9 : ms9.pc = ctx.baseAddr + Int64.ofNat (4 * 31) := by rw [hms9]
  clear hms9
  -- 31: STR X10, [X22, #40]
  obtain ⟨⟨z5, hz5⟩, hst5⟩ := wpMemInv_store_frame (idx := 5) (BitVec.ofNat 64 scrLen) hmem9
    (by simp [fw5, fw4, fw3, fw2, fw1]; exact hslotLt 5 (by decide))
  refine wp_ev_step1_bind (wp_step_str64_reg hctx hg31 hpc9
    (by change Mem.loadInt _ (ms9.data.regs.X22.toBitVec + 40#64) 8 = _
        rw [hx22_9, UInt64.toBitVec_ofBitVec]; exact hz5)) fun ms10 hms10 => ?_
  let fw6 := fw5.set 5 (BitVec.ofNat 64 scrLen)
  have hmem10 : WpMemInv ctx st0.mem fw6 ms10.data.dmem := by
    rw [hms10]; dsimp only [fw6, Reg64s.getRegOrZr64, Reg64s.getXReg]
    change WpMemInv _ _ _
      (Mem.storeInt _ (ms9.data.regs.X22.toBitVec + 40#64) 8 ms9.data.regs.X10.toBitVec.toInt)
    rw [hx10_9, hx22_9, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]; exact hst5
  have hregs10 : ms10.data.regs = ms9.data.regs := by rw [hms10]
  have hpc10 : ms10.pc = ctx.baseAddr + Int64.ofNat (4 * 32) := by rw [hms10]
  clear hms10
  -- 32: BL +20 (-> 37 = wpFnStartIdx ctx.m 0)
  refine wp_ev_step1_bind (wp_step_bl_relBytes hctx hg32 hpc10 (toIdx := wpEntryStubLen)
    (by dsimp only [wpEntryStubLen]; omega)) fun ms11 hms11 => ?_
  have ⟨_, _, fn0', rest', hfs', hna0, hnr0, _⟩ := headerOk_bounds hctx.hdr_ok
  rw [hfs] at hfs'; cases hfs'
  have hfn0Get : getFn? ctx.m.fns st0.fnIdx = some fn0 := by rw [hfn0Idx, hfs]; rfl
  have hfn0Start : wpFnStartIdx ctx.m st0.fnIdx = wpEntryStubLen := by
    rw [hfn0Idx]; unfold wpFnStartIdx; rw [hfs]; rfl
  have hregsLen : st0.regs.length = fn0.numRegs := by
    rw [hregs0]; simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    dsimp only [abiNumArgs] at hnr0 ⊢; omega
  have hregsTake : st0.regs =
      st0.regs.take fn0.numArgs ++ List.replicate (fn0.numRegs - fn0.numArgs) 0 := by
    rw [hna0, hregs0]
    have h6 : ([0, ctx.inBs.length, ctx.inBs.length, ctx.m.outLen,
        ctx.inBs.length + ctx.m.outLen, scrLen] : List Nat).length = abiNumArgs := rfl
    rw [List.take_append_of_le_length (by rw [h6]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [h6]; exact Nat.le_refl _)]
  have hargs : ∀ r < fn0.numArgs,
      fw6[jitWpFrameWords * st0.frames.length + r]? =
        some (BitVec.ofNat 64 (nthNat st0.regs r)) := by
    intro r hr; rw [hna0] at hr; rw [hfr0, hregs0]
    dsimp only [jitWpFrameWords, jitFrameWords, abiNumArgs] at hr ⊢
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    match r with
    | 0 => simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
           rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
             List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
             List.getElem?_set_ne (by decide), List.getElem?_set_self (hslotLt 0 (by decide))]
    | 1 => simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
           rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
             List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
             List.getElem?_set_self (by simp; exact hslotLt 1 (by decide))]
    | 2 => simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
           rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
             List.getElem?_set_ne (by decide),
             List.getElem?_set_self (by simp; exact hslotLt 2 (by decide))]
    | 3 => simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
           rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
             List.getElem?_set_self (by simp; exact hslotLt 3 (by decide))]
    | 4 => simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
           rw [List.getElem?_set_ne (by decide),
             List.getElem?_set_self (by simp; exact hslotLt 4 (by decide))]
    | 5 => simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
           rw [List.getElem?_set_self (by simp; exact hslotLt 5 (by decide))]
    | r + 6 => omega
  have hcs0 : WpCallStackRel ctx.m ctx.baseAddr fw6 st0.frames st0.frames.length
      (ctx.baseAddr + Int64.ofNat (4 * wpOkIdx)).toBitVec := by rw [hfr0]; exact .nil
  have hu11 : ∀ r ∈ wpUntouchedRegs, ms11.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms11]; exact untouched_setXReg (r := .X30) (by rw [hregs10]; exact hu9) (by simp)
  exact sim_wpFnPrologue hctx hfn0Get hpc0 hregsTake hregsLen hmemLen0
    (by rw [hfr0, hdep0]; simp) (by simp [fw6, fw5, fw4, fw3, fw2, fw1, hfwLen]) hargs hcs0
    (by rw [hms11, hfn0Start]) (by rw [hms11]; rfl)
    (by rw [hms11]; dsimp only [Reg64s.setXReg]; rw [hregs10]; exact hx19_9)
    (by rw [hms11, hfr0]; dsimp only [Reg64s.setXReg]; rw [hregs10]; simpa using hx22_9)
    (by rw [hms11]; dsimp only [Reg64s.setXReg]; rw [hregs10]; exact hsp9)
    hu11 (by rw [hms11]; exact hmem10)

/-! ## 4. Top-Level Direct Mode-V `Arm64.Native.byteSem` Specification -/

private theorem jitWpAbi_scratchWellFormed (inLen outLen scrLen maxDepth : Nat) :
    (jitWpAbi inLen outLen scrLen maxDepth).scratchWellFormed = true := by
  unfold NativeAbi.scratchWellFormed NativeAbi.outsWellFormed jitWpAbi NativeAbi.ofArgs
  simp

/-- **Main Mode-V AArch64 Theorem (`<= std3`, zero SFI, zero fuel, zero `ImageCheck`):**
For ANY `FlatMod0` compiled directly via `jitWpCompileMod m = .ok img` and ANY `ModCallSpec`
witness `hwp`, executing the raw zero-SFI AArch64 machine bytes under host-free
`Arm64.Native.byteSem` terminates cleanly and satisfies `JitWpPost m inBs scrLen Q`! -/
theorem jitWpCompileMod_spec_wp {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {Q : Nat × Nat → Prop} {img : CodeImage}
    (hcomp : jitWpCompileMod m = .ok img)
    (hwp : ModCallSpec m (encodeBytesU8 inBs) scrLen Q) :
    img.Spec byteSem (jitWpDom m inBs scrLen) jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth)
      (fun _ obs => JitWpPost m inBs scrLen Q obs) := by
  obtain ⟨hh, hcode⟩ := jitWpCompileMod_codeOk hcomp
  have hsz63 : img.text.size < 2 ^ 63 := by
    have h1 := hcode.2.2.1; have h2 := hcode.2.2.2.1
    dsimp only [wpMaxInstrs, jitMaxInstrs] at h2; omega
  have h0lt : 0 < img.text.size := by
    have h1 := hcode.2.2.1
    rw [h1, lowerWpMod_length]; unfold wpTotalArmInstrs; dsimp only [wpEntryStubLen]; omega
  refine ⟨⟨hcode.1, ⟨0, hcode.2.1, h0lt⟩, jitWpAbi_scratchWellFormed _ _ _ _⟩, ?_, ?_⟩
  · intro ins hdom
    simp only [jitWpDom, Bool.and_eq_true] at hdom
    exact NativeAbi.wellFormed_of_guardDom hdom.1
  · refine ⟨hsz63, wpStackBound, by decide, by decide, ?_, ?_⟩
    · intro ins hdom
      simp only [jitWpDom, Bool.and_eq_true] at hdom
      exact conformingCall_of_dom arm64Machine hsz63 ⟨0, hcode.2.1, h0lt⟩ (Nat.le_refl _) hdom.1
    · intro baseAddr halign hfit off hoff _ ins hdom inBufs scrBufs s ra R0 hconf
      have hoff0 : off = 0 := Option.some.inj (hoff.symm.trans hcode.2.1)
      subst hoff0
      simp only [jitWpDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
      obtain ⟨_, hins0Eq⟩ := hdom
      have hwfAbi := hconf.abi_wf
      have hinsPos : 1 ≤ ins.size := by
        simp only [NativeAbi.wellFormed, jitWpAbi, NativeAbi.ofArgs, List.size_toArray,
          List.toList_toArray, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hwfAbi
        omega
      rcases hconf.matches_inputs with ⟨hinBufLen, hinBufEq⟩
      rcases hconf.matches_scratch with ⟨hscrBufLen, hscrBufEq⟩
      have hscr2 : scrBufs.length = 2 := by simpa [jitWpAbi, NativeAbi.ofArgs] using hscrBufLen
      rcases inBufs with _ | ⟨⟨inPtr, inBs'⟩, inRest⟩
      · simp at hinBufLen; omega
      · rcases scrBufs with _ | ⟨⟨arenaBase, scr0⟩, _ | ⟨⟨frameBase, scr1⟩, _ | _⟩⟩
        · simp at hscr2
        · simp at hscr2
        · have hinBsEq : inBs' = ins[0] := hinBufEq 0 (by omega)
          have hinEq : inBs' = inBs := by
            rw [hinBsEq]; have := getElem!_pos ins 0 (by omega); rwa [← this]
          rcases hinEq.symm with rfl
          have hscr0Eq : scr0 = List.replicate (inBs.length + m.outLen + scrLen) 0 :=
            hscrBufEq 0 (by simp [jitWpAbi, NativeAbi.ofArgs])
          have hscr1Eq : scr1 = List.replicate (jitWpFrameBufBytes m.maxDepth) 0 :=
            hscrBufEq 1 (by simp [jitWpAbi, NativeAbi.ofArgs])
          have hnoWrapArena : arenaBase.toNat + (inBs.length + m.outLen + scrLen) < 2 ^ 64 := by
            have h := hconf.no_wrap_scr (arenaBase, scr0) (by simp); simpa [hscr0Eq] using h
          have hnoWrapFrame : frameBase.toNat + jitWpFrameBufBytes m.maxDepth < 2 ^ 64 := by
            have h := hconf.no_wrap_scr (frameBase, scr1) (by simp); simpa [hscr1Eq] using h
          obtain ⟨st0, inLen, hinit, hwp0⟩ := hwp
          obtain ⟨_, hsz, hiLe, harenaLe⟩ := initState_bounds hinit
          have hinLen : inBs.length = inLen := by
            have h1 : sizedBytesLen? (encodeBytesU8 inBs) = some inBs.length := by
              rw [encodeBytesU8_eq_native]
              refine sizedBytesLen?_iff_native.mpr
                ⟨?_, LeanQbe.T.Native.isEncodedBytes_encodeBytes inBs, ?_⟩
              · have hi := (sizedBytesLen?_iff_native.mp hsz).2.2
                have hlen := (sizedBytesLen?_iff_native.mp hsz).1
                have h3 : (LeanQbe.T.Native.decodeBytes (encodeBytesU8 inBs)).length = inLen := by
                  rw [LeanQbe.T.Native.decodeBytes_length, hi]
                rw [encodeBytesU8_eq_native, LeanQbe.T.Native.decodeBytes_encodeBytes] at h3; omega
              · have h2 := LeanQbe.T.Native.decodeBytes_encodeBytes inBs
                have := LeanQbe.T.Native.decodeBytes_length (LeanQbe.T.Native.encodeBytes inBs)
                rw [h2] at this; exact this.symm
            exact Option.some.inj (h1.symm.trans hsz)
          let ctx : WpCtx :=
            { m := m, img := img, baseAddr := baseAddr, ra := ra, sEntry := s,
              inPtr := inPtr, inBs := inBs, arenaBase := arenaBase,
              arenaLen := inBs.length + m.outLen + scrLen,
              frameBase := frameBase, frameR := arenaMem inRest ⋆ R0 }
          have hctx : WpCtxOk ctx :=
            { hdr_ok := hh, code_ok := hcode, base_align := halign, base_fit := hfit,
              sp_align := hconf.stack_pre.2, ra_eq := hconf.stack_pre.1,
              arena_le := by dsimp only [ctx]; omega,
              in_le := by dsimp only [ctx]; omega,
              in_out_le := by dsimp only [ctx]; omega,
              arena_nowrap := hnoWrapArena, frame_nowrap := hnoWrapFrame }
          have hargs := hconf.args_in
          have ha0 : s.regs.X0 = UInt64.ofBitVec inPtr := by
            have h := hargs 0 (by simp [jitWpAbi, NativeAbi.ofArgs]) (by decide)
            apply UInt64.toBitVec_inj.mp
            simpa [arm64Machine, arm64BenchAbi, armArgAt, Reg64s.getXReg, jitWpAbi,
              NativeAbi.ofArgs, evalNativeArg, List.getD] using h
          have ha1 : s.regs.X1 = UInt64.ofNat inBs.length := by
            have h := hargs 1 (by simp [jitWpAbi, NativeAbi.ofArgs]) (by decide)
            apply UInt64.toBitVec_inj.mp
            simpa [arm64Machine, arm64BenchAbi, armArgAt, Reg64s.getXReg, jitWpAbi,
              NativeAbi.ofArgs, evalNativeArg, List.getD, UInt64.toBitVec_ofNat'] using h
          have ha2 : s.regs.X2 = UInt64.ofBitVec arenaBase := by
            have h := hargs 2 (by simp [jitWpAbi, NativeAbi.ofArgs]) (by decide)
            apply UInt64.toBitVec_inj.mp
            simpa [arm64Machine, arm64BenchAbi, armArgAt, Reg64s.getXReg, jitWpAbi,
              NativeAbi.ofArgs, evalNativeArg, List.getD] using h
          have ha3 : s.regs.X3 = UInt64.ofNat ctx.arenaLen := by
            have h := hargs 3 (by simp [jitWpAbi, NativeAbi.ofArgs]) (by decide)
            apply UInt64.toBitVec_inj.mp
            simpa [arm64Machine, arm64BenchAbi, armArgAt, Reg64s.getXReg, jitWpAbi,
              NativeAbi.ofArgs, evalNativeArg, List.getD, hscr0Eq, ctx, UInt64.toBitVec_ofNat',
              BitVec.ofNat_add] using h
          have ha4 : s.regs.X4 = UInt64.ofBitVec frameBase := by
            have h := hargs 4 (by simp [jitWpAbi, NativeAbi.ofArgs]) (by decide)
            apply UInt64.toBitVec_inj.mp
            simpa [arm64Machine, arm64BenchAbi, armArgAt, Reg64s.getXReg, jitWpAbi,
              NativeAbi.ofArgs, evalNativeArg, List.getD] using h
          -- Unpack initial memory
          have hmemSep := hconf.mem_sep
          dsimp only [arm64Machine, arm64BenchAbi, arenaMem] at hmemSep
          rw [sep_emp] at hmemSep
          let spLow := s.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound
          have hstkSplit : (region spLow 32 ⋆
              (Eq (inBs.At inPtr) ⋆ Eq (scr0.At arenaBase) ⋆ Eq (scr1.At frameBase) ⋆
                (arenaMem inRest ⋆ R0))) s.dmem := by
            dsimp only [spLow, wpStackBound] at hmemSep ⊢; sep_ac hmemSep
          obtain ⟨mStk, mRest, hu, hd, hmStk, hmRest⟩ := sep_iff.mp hstkSplit
          obtain ⟨sw0, hswLen, hswArr⟩ := region_32_to_array64 _ hmStk
          have hmemArr : (array64 spLow sw0 ⋆
              (Eq (inBs.At inPtr) ⋆ Eq (scr0.At arenaBase) ⋆ Eq (scr1.At frameBase) ⋆
                (arenaMem inRest ⋆ R0))) s.dmem :=
            sep_iff.mpr ⟨mStk, mRest, hu, hd, hswArr, hmRest⟩
          have hmd := (headerOk_bounds hh).2.1
          have hfwBytesLt : 8 * jitWpFrameBufWords m.maxDepth ≤ 2 ^ 64 := by
            unfold jitWpFrameBufWords
            dsimp only [jitWpFrameWords, jitFrameWords, maxAllowedDepth] at hmd ⊢
            omega
          let fw0 := List.replicate (jitWpFrameBufWords m.maxDepth) 0#64
          have hscr1Arr : Eq (scr1.At frameBase) = array64 frameBase fw0 := by
            rw [hscr1Eq]; exact replicate_zero_eq_array64 frameBase _ hfwBytesLt
          rw [hscr1Arr] at hmemArr
          -- Unpack `initState` fields
          obtain ⟨_, _, fn0, rest, hfs, _, _, _⟩ := headerOk_bounds hh
          have hst0Fields : st0.fnIdx = 0 ∧ st0.pc = 0 ∧ st0.frames = [] ∧
              st0.remDepth = m.maxDepth ∧
              st0.regs = [0, inBs.length, inBs.length, m.outLen, inBs.length + m.outLen, scrLen] ++
                List.replicate (fn0.numRegs - abiNumArgs) 0 ∧
              memToBytes st0.mem = inBs ++ List.replicate (m.outLen + scrLen) 0 ∧
              st0.mem.length = ctx.arenaLen := by
            unfold initState at hinit
            rw [hh, hfs, hsz] at hinit; dsimp only at hinit
            have hc :
                (Nat.ble inLen maxBufLen &&
                  Nat.ble (inLen + m.outLen + scrLen) maxArenaLen) = true := by
              simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨hiLe, harenaLe⟩
            rw [hc] at hinit; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hinit
            obtain ⟨hstEq, _⟩ := hinit
            have hdecEq : decodeBytesNatAux (encodeBytesU8 inBs) inLen = bytesToNats inBs := by
              rw [← hinLen]
              have hlen28 : inBs.length < 2 ^ 28 := by dsimp only [maxBufLen] at hiLe; omega
              have hbytes : ∀ x ∈ inBs.map UInt8.toNat, x < 256 := by
                intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact b.toFin.isLt
              have hdec := decodeBytesNat?_encodeBytesNat (bs := inBs.map UInt8.toNat)
                hbytes (by simpa using hlen28)
              have hsz' : sizedBytesLen? (encodeBytesU8 inBs) = some inBs.length := by
                simpa [encodeBytesU8, bytesToNats] using sizedBytesLen?_encodeBytesNat
                  (bs := inBs.map UInt8.toNat) (by simpa using hlen28)
              unfold decodeBytesNat? at hdec
              rw [show encodeBytesNat (inBs.map UInt8.toNat) = encodeBytesU8 inBs from rfl,
                hsz'] at hdec
              exact Option.some.inj hdec
            rw [← hstEq, ← hinLen]
            refine ⟨rfl, rfl, rfl, rfl, rfl, ?_,
              by rw [hinLen, hdecEq]; simp [bytesToNats, ctx]; omega⟩
            exact memToBytes_init (by dsimp only [maxBufLen] at hiLe; omega)
          -- Step 0..7: prologue (SUB SP, #32; 2 STP; 2 MOV; 3 MOV)
          have hg0 : (lowerWpMod ctx.m)[0]? = some (iSubImm .SP .SP wpStackBound) := by
            rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
          have hg1 : (lowerWpMod ctx.m)[1]? = some (iStp64 .X19 .X22 .SP 0) := by
            rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
          have hg2 : (lowerWpMod ctx.m)[2]? = some (iStp64 .X29 .X30 .SP 16) := by
            rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
          have hg3 : (lowerWpMod ctx.m)[3]? = some (iMovReg .X19 .X2) := by
            rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
          have hg4 : (lowerWpMod ctx.m)[4]? = some (iMovReg .X22 .X4) := by
            rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
          have hg5 : (lowerWpMod ctx.m)[5]? = some (iMovReg .X9 .X0) := by
            rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
          have hg6 : (lowerWpMod ctx.m)[6]? = some (iMovReg .X10 .X19) := by
            rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
          have hg7 : (lowerWpMod ctx.m)[7]? = some (iMovReg .X11 .X1) := by
            rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
          -- 0: SUB SP, SP, #32
          refine wp_ev_step1_bind
            (wp_step_subImm hctx hg0 (ms := ⟨s, baseAddr + Int64.ofNat 0⟩) rfl)
            fun m1 hm1 => ?_
          have hsp1 : m1.data.regs.SP = UInt64.ofBitVec spLow := by rw [hm1]; rfl
          have hspAl1 : m1.data.regs.SP.toNat % 16 = 0 := by rw [hsp1]; exact wp_sp_sub32_align hctx
          have hspBv1 : m1.data.regs.SP.toBitVec = spLow := by rw [hsp1, UInt64.toBitVec_ofBitVec]
          -- 1: STP X19, X22, [SP, #0]
          obtain ⟨⟨z0, hz0⟩, hst0⟩ :=
            mem_storeInt_array64 s.regs.X19.toBitVec (i := 0) (by omega) hmemArr
          obtain ⟨⟨z1, hz1⟩, hst1⟩ :=
            mem_storeInt_array64 s.regs.X22.toBitVec (i := 1) (by simp [hswLen]) hst0
          refine wp_ev_step1_bind (wp_step_stp64_sp hctx hg1 (by rw [hm1]) hspAl1
            (by rw [hspBv1, hm1]; simpa using hz0)
            (by rw [hspBv1, hm1]
                simpa [BitVec.add_zero, Reg64s.setRegOrSp64, Reg64s.getXReg] using hz1))
            fun m2 hm2 => ?_
          have hsp2 : m2.data.regs.SP = UInt64.ofBitVec spLow := by rw [hm2]; exact hsp1
          have hspAl2 : m2.data.regs.SP.toNat % 16 = 0 := by rw [hsp2]; exact wp_sp_sub32_align hctx
          have hspBv2 : m2.data.regs.SP.toBitVec = spLow := by rw [hsp2, UInt64.toBitVec_ofBitVec]
          have hmem2 : (array64 spLow ((sw0.set 0 s.regs.X19.toBitVec).set 1 s.regs.X22.toBitVec) ⋆
              (Eq (inBs.At inPtr) ⋆ Eq (scr0.At arenaBase) ⋆ array64 frameBase fw0 ⋆
                (arenaMem inRest ⋆ R0))) m2.data.dmem := by
            rw [hm2]; dsimp only; rw [hspBv1, hm1]
            simpa [BitVec.add_zero, Reg64s.setRegOrSp64, Reg64s.getXReg] using hst1
          -- 2: STP X29, X30, [SP, #16]
          obtain ⟨⟨z2, hz2⟩, hst2⟩ := mem_storeInt_array64 s.regs.X29.toBitVec (i := 2)
            (by simp [hswLen]) hmem2
          obtain ⟨⟨z3, hz3⟩, hst3⟩ := mem_storeInt_array64 s.regs.X30.toBitVec (i := 3)
            (by simp [hswLen]) hst2
          have hm2_29 : m2.data.regs.getXReg .X29 = s.regs.X29 := by
            rw [hm2, hm1]; dsimp only [Reg64s.setRegOrSp64]; rfl
          have hm2_30 : m2.data.regs.getXReg .X30 = s.regs.X30 := by
            rw [hm2, hm1]; dsimp only [Reg64s.setRegOrSp64]; rfl
          refine wp_ev_step1_bind (wp_step_stp64_sp hctx hg2 (by rw [hm2]) hspAl2
            (by rw [hspBv2]; exact hz2)
            (by rw [hspBv2, hm2_29, BitVec.add_assoc]; exact hz3)) fun m3 hm3 => ?_
          have hswEq : (((sw0.set 0 s.regs.X19.toBitVec).set 1 s.regs.X22.toBitVec).set 2
              s.regs.X29.toBitVec).set 3 s.regs.X30.toBitVec = wpSavedStackWords s := by
            match sw0, hswLen with
            | [_, _, _, _], _ => rfl
          have hcm3 : WpCopyMemInv ctx scr0 fw0 m3.data.dmem := by
            rw [hm3]; dsimp only
            rw [hspBv2, hm2_29, hm2_30, BitVec.add_assoc]; rw [hswEq] at hst3
            unfold WpCopyMemInv; dsimp only [ctx, spLow]; sep_ac hst3
          have hregs3 : m3.data.regs = m1.data.regs := by rw [hm3, hm2]
          have hpc3 : m3.pc = ctx.baseAddr + Int64.ofNat (4 * 3) := by rw [hm3]
          clear hm3 hm2
          -- 3..7: MOV X19, X2; MOV X22, X4; MOV X9, X0; MOV X10, X19; MOV X11, X1
          refine wp_ev_step1_bind (wp_step_movReg hctx hg3 hpc3) fun m4 hm4 => ?_
          refine wp_ev_step1_bind (wp_step_movReg hctx hg4 (by rw [hm4])) fun m5 hm5 => ?_
          refine wp_ev_step1_bind (wp_step_movReg hctx hg5 (by rw [hm5])) fun m6 hm6 => ?_
          refine wp_ev_step1_bind (wp_step_movReg hctx hg6 (by rw [hm6])) fun m7 hm7 => ?_
          refine wp_ev_step1_bind (wp_step_movReg hctx hg7 (by rw [hm7])) fun m8 hm8 => ?_
          have hu8 : ∀ r ∈ wpUntouchedRegs, m8.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
            rw [hm8, hm7, hm6, hm5, hm4, hregs3, hm1]
            intro r hr
            have hne : r ≠ .X11 ∧ r ≠ .X10 ∧ r ≠ .X9 ∧ r ≠ .X22 ∧ r ≠ .X19 := by
              rcases (by simpa [wpUntouchedRegs] using hr) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            rw [reg_getXReg_setXReg_ne _ hne.1.symm, reg_getXReg_setXReg_ne _ hne.2.1.symm,
              reg_getXReg_setXReg_ne _ hne.2.2.1.symm, reg_getXReg_setXReg_ne _ hne.2.2.2.1.symm,
              reg_getXReg_setXReg_ne _ hne.2.2.2.2.symm]
            cases r <;> rfl
          -- 8..14: copy input bytes
          have hevCopy := sim_wp_copy_input hctx (scrLen := scrLen) rfl ctx.inBs.length 0 scr0 m8
            (by omega) (by rw [hscr0Eq, List.length_replicate]) (fun _ h => by omega)
            (by rw [hm8])
            (by rw [hm8, hm7, hm6, hm5, hm4, hregs3, hm1]
                dsimp only [Reg64s.setXReg, Reg64s.setRegOrSp64]; exact ha1)
            (by rw [hm8, hm7, hm6, hm5, hm4, hregs3, hm1]
                dsimp only [Reg64s.setXReg, Reg64s.setRegOrSp64]; exact ha3)
            (by rw [hm8, hm7, hm6, hm5, hm4, hregs3, hm1]
                dsimp only [Reg64s.setXReg, Reg64s.setRegOrSp64, Reg64s.getXReg]
                rw [ha0, UInt64.toBitVec_ofBitVec, BitVec.add_zero])
            (by rw [hm8, hm7, hm6, hm5, hm4, hregs3, hm1]
                dsimp only [Reg64s.setXReg, Reg64s.setRegOrSp64, Reg64s.getXReg]
                rw [ha2, UInt64.toBitVec_ofBitVec, BitVec.add_zero])
            (by rw [hm8, hm7, hm6, hm5, hm4, hregs3, hm1]
                dsimp only [Reg64s.setXReg, Reg64s.setRegOrSp64, Reg64s.getXReg]
                rw [ha1, UInt64.ofBitVec_toBitVec])
            (by rw [hm8, hm7, hm6, hm5, hm4, hregs3, hm1]
                dsimp only [Reg64s.setXReg, Reg64s.setRegOrSp64, Reg64s.getXReg]
                rw [ha2, UInt64.ofBitVec_toBitVec])
            (by rw [hm8, hm7, hm6, hm5, hm4, hregs3, hm1]
                dsimp only [Reg64s.setXReg, Reg64s.setRegOrSp64, Reg64s.getXReg]
                rw [ha4, UInt64.ofBitVec_toBitVec])
            (by rw [hm8, hm7, hm6, hm5, hm4, hregs3, hm1]
                dsimp only [Reg64s.setXReg, Reg64s.setRegOrSp64]; rfl) hu8
            (by rw [hm8, hm7, hm6, hm5, hm4]; exact hcm3)
          -- 15..21: zero dirty tail
          refine wp_ev_trans hevCopy fun m15 h15 => ?_
          obtain ⟨buf', hbuf'Len, hpre', hpc15, hx1_15, hx3_15, hx10_15, hx19_15, hx22_15,
            hsp15, hu15, hcm15⟩ := h15
          have hg15 : (lowerWpMod ctx.m)[15]? = some (iSubReg .X11 .X3 .X1) := by
            rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
          have hg16 : (lowerWpMod ctx.m)[16]? = some (iMovz .X12 0 .LSL0) := by
            rw [lowerWpMod_at_entryStub ctx.m (by decide)]; rfl
          refine wp_ev_step1_bind (wp_step_subReg hctx hg15 hpc15) fun m16 hm16 => ?_
          refine wp_ev_step1_bind (wp_step_movz hctx hg16 (by rw [hm16])) fun m17 hm17 => ?_
          have hx11_17 : m17.data.regs.X11 = UInt64.ofNat (ctx.m.outLen + scrLen) := by
            rw [hm17, hm16]
            change UInt64.ofBitVec (m15.data.regs.X3.toBitVec - m15.data.regs.X1.toBitVec) = _
            rw [hx3_15, hx1_15, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat']
            apply UInt64.toBitVec_inj.mp
            rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat']
            dsimp only [ctx]
            rw [Nat.add_assoc, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
          have hx12_17 : m17.data.regs.X12 = UInt64.ofBitVec 0#64 := by rw [hm17]; rfl
          have hevZero := sim_wp_zero_tail hctx (scrLen := scrLen) rfl (ctx.m.outLen + scrLen)
            ctx.inBs.length buf' m17 (by dsimp only [ctx]; omega) (Nat.le_refl _) hbuf'Len hpre'
            (fun _ h1 h2 => by omega) (by rw [hm17])
            (by rw [hm17, hm16]; exact hx1_15) (by rw [hm17, hm16]; exact hx3_15)
            (by rw [hm17, hm16]; exact hx10_15) hx11_17 hx12_17
            (by rw [hm17, hm16]; exact hx19_15) (by rw [hm17, hm16]; exact hx22_15)
            (by rw [hm17, hm16]; exact hsp15)
            (by rw [hm17, hm16]
                exact untouched_setXReg (untouched_setXReg hu15 (by simp)) (by simp))
            (by rw [hm17, hm16]; exact hcm15)
          -- 22..32: ABI init + BL fn0 + fn0 prologue -> WpStateInv ctx st0
          refine wp_ev_trans hevZero fun m22 h22 => ?_
          obtain ⟨hpc22, hx1_22, hx3_22, hx19_22, hx22_22, hsp22, hu22, hcm22⟩ := h22
          have hmem22 : WpMemInv ctx st0.mem fw0 m22.data.dmem := by
            unfold WpMemInv; rw [hst0Fields.2.2.2.2.2.1]; exact hcm22
          have hevInit := sim_wp_init_abi_and_call hctx rfl hfs hst0Fields.1 hst0Fields.2.1
            hst0Fields.2.2.1 hst0Fields.2.2.2.1 hst0Fields.2.2.2.2.1 hst0Fields.2.2.2.2.2.2
            (List.length_replicate) hpc22 hx1_22 hx3_22 hx19_22 hx22_22 hsp22 hu22 hmem22
          -- Main Wp induction + 4-instruction epilogue
          refine wp_ev_trans hevInit fun ms0 hinv0 => ?_
          have hevWp := sim_wp hctx hwp0 ms0 hinv0
          refine wp_ev_trans hevWp fun msOk ⟨rc, mem', hq', hok⟩ => ?_
          rw [← hinLen] at hq'
          exact sim_wp_epilogue hctx rfl rfl hq' hok
        · simp at hscr2

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
