/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.ProofsOp
import LeanQbe.T.Logic.MemLemmas

/-!
# Mode-V Zero-SFI x86-64 Direct `Lqb0.Wp` Induction & `byteSem` Spec (`JitWpX64.ProofsRun`)

Composes:
1. `sim_wp`: 10-line structural induction directly on `Lqb0.Wp ctx.m st Q` (zero fuel, zero
   `GuardInv`, zero `sfiWrap`).
2. `sim_wp_epilogue` (`133..136`): 3-instruction restore (`pop r15; pop rbx; ret`) assembling
   `ReturnPost` + `JitWpPost`.
3. `sim_wp_entry` (`0..132` + `sim_wpFnPrologue`): 16-byte stack save (`push rbx; push r15`),
   input copy, dirty-arena tail zeroing, 6-register ABI init, and `call fn0`.
4. Top-level Mode-V `Amd64.Native.byteSem` theorem `jitWpCompileMod_spec_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64
open Kraken.X64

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

/-! ## 2. Entry-Stub Byte-Offset Lookup Helpers -/

private def wpFindAtByteOff : List JitInstr → Nat → Nat → Option JitInstr
  | [], _, _ => none
  | x :: rest, cur, target =>
    if cur == target then some x else wpFindAtByteOff rest (cur + jitInstrBytes x) target

private theorem wpAtByteOff_of_find : ∀ (xs : List JitInstr) (cur target : Nat) (ji : JitInstr),
    wpFindAtByteOff xs cur target = some ji → AtByteOff xs cur target ji
  | [], _, _, _, h => by cases h
  | x :: rest, cur, target, ji, h => by
    unfold wpFindAtByteOff at h
    by_cases heq : cur = target
    · simp only [heq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact Or.inl ⟨heq, h⟩
    · have hbf : (cur == target) = false := beq_false_of_ne heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr (wpAtByteOff_of_find rest _ target ji h)

private def wpEntryPre0 : List JitInstr :=
  [ iPush .rbx, iPush .r15
  , iMovReg64 .rbx .rdx, iMovReg64 .r9 .rcx, iMovReg64 .r15 .r8
  , iMovReg64 .rdx .rbx, iMovReg64 .rcx .rsi ]

private def wpEntryCopy18 : List JitInstr :=
  [ iCmpImm0 .rcx, iJccRel .z wpZeroSetupOff
  , iLoad8Z .rax .rdi 0, iStore8 .rdx .rax 0
  , iAddImm64 .rdi 1, iAddImm64 .rdx 1, iSubImm64 .rcx 1
  , iJmpRel 46 wpCopyLoopOff ]

private def wpEntryZero51 : List JitInstr :=
  [ iMovReg64 .rcx .r9, iSubReg64 .rcx .rsi, iMovImm32 .rax 0
  , iCmpImm0 .rcx, iJccRel .z wpAbiInitOff
  , iStore8 .rdx .rax 0, iAddImm64 .rdx 1, iSubImm64 .rcx 1
  , iJmpRel 82 wpZeroLoopOff ]

private def wpEntryAbi87 : List JitInstr :=
  [ iStoreImm64 .r15 0 0, iStore64 .r15 .rsi 8, iStore64 .r15 .rsi 16 ]

private def wpEntryAbi107 : List JitInstr :=
  [ iStore64 .r15 .rax 24, iAddReg64 .rax .rsi, iStore64 .r15 .rax 32
  , iMovReg64 .rdx .r9, iSubReg64 .rdx .rax, iStore64 .r15 .rdx 40
  , iCallRel 128 wpEntryStubBytes ]

private def wpEntryOk133 : List JitInstr :=
  [ iPop .r15, iPop .rbx, iRet ]

private theorem lowerWpEntryStub_split (m : FlatMod0) :
    lowerWpEntryStub m =
      wpEntryPre0 ++ wpEntryCopy18 ++ wpEntryZero51 ++ wpEntryAbi87 ++
        [iMovImm32 .rax (m.outLen % u32Mod)] ++ wpEntryAbi107 ++ wpEntryOk133 := rfl

private theorem listBytes_wpEntryPre0 : listBytes wpEntryPre0 = 18 := rfl
private theorem listBytes_wpEntryCopy18 : listBytes wpEntryCopy18 = 33 := rfl
private theorem listBytes_wpEntryZero51 : listBytes wpEntryZero51 = 36 := rfl
private theorem listBytes_wpEntryAbi87 : listBytes wpEntryAbi87 = 15 := rfl
private theorem listBytes_wpEntryAbi107 : listBytes wpEntryAbi107 = 26 := rfl

private theorem atWpEntryPre0 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : wpFindAtByteOff wpEntryPre0 0 off = some ji) : AtByteOff (lowerWpMod m) 0 off ji := by
  refine lowerWpMod_at_entryStub m ?_
  rw [lowerWpEntryStub_split]
  exact atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
      (wpAtByteOff_of_find _ _ _ _ h))))))

private theorem atWpEntryCopy18 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : wpFindAtByteOff wpEntryCopy18 18 off = some ji) : AtByteOff (lowerWpMod m) 0 off ji := by
  refine lowerWpMod_at_entryStub m ?_
  rw [lowerWpEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_right _ _ ?_)))))
  rw [Nat.zero_add, listBytes_wpEntryPre0]
  exact wpAtByteOff_of_find _ _ _ _ h

private theorem atWpEntryZero51 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : wpFindAtByteOff wpEntryZero51 51 off = some ji) : AtByteOff (lowerWpMod m) 0 off ji := by
  refine lowerWpMod_at_entryStub m ?_
  rw [lowerWpEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_left _ _ (atByteOff_append_right _ _ ?_))))
  rw [Nat.zero_add, listBytes_append, listBytes_wpEntryPre0, listBytes_wpEntryCopy18]
  exact wpAtByteOff_of_find _ _ _ _ h

private theorem atWpEntryAbi87 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : wpFindAtByteOff wpEntryAbi87 87 off = some ji) : AtByteOff (lowerWpMod m) 0 off ji := by
  refine lowerWpMod_at_entryStub m ?_
  rw [lowerWpEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_right _ _ ?_)))
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_wpEntryPre0,
    listBytes_wpEntryCopy18, listBytes_wpEntryZero51]
  exact wpAtByteOff_of_find _ _ _ _ h

private theorem atWpEntry102 (m : FlatMod0) :
    AtByteOff (lowerWpMod m) 0 102 (iMovImm32 .rax (m.outLen % u32Mod)) := by
  refine lowerWpMod_at_entryStub m ?_
  rw [lowerWpEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_right _ _ ?_))
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_append, listBytes_wpEntryPre0,
    listBytes_wpEntryCopy18, listBytes_wpEntryZero51, listBytes_wpEntryAbi87]
  exact atByteOff_head

private theorem atWpEntryAbi107 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : wpFindAtByteOff wpEntryAbi107 107 off = some ji) :
    AtByteOff (lowerWpMod m) 0 off ji := by
  refine lowerWpMod_at_entryStub m ?_
  rw [lowerWpEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_right _ _ ?_)
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_append, listBytes_append,
    listBytes_wpEntryPre0, listBytes_wpEntryCopy18, listBytes_wpEntryZero51, listBytes_wpEntryAbi87,
    listBytes, listBytes, jitInstrBytes_iMovImm32_rax]
  exact wpAtByteOff_of_find _ _ _ _ h

private theorem atWpEntryOk133 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : wpFindAtByteOff wpEntryOk133 133 off = some ji) : AtByteOff (lowerWpMod m) 0 off ji := by
  refine lowerWpMod_at_entryStub m ?_
  rw [lowerWpEntryStub_split]
  refine atByteOff_append_right _ _ ?_
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_append, listBytes_append,
    listBytes_append, listBytes_wpEntryPre0, listBytes_wpEntryCopy18, listBytes_wpEntryZero51,
    listBytes_wpEntryAbi87, listBytes, listBytes, jitInstrBytes_iMovImm32_rax,
    listBytes_wpEntryAbi107]
  exact wpAtByteOff_of_find _ _ _ _ h

/-! ## 3. 3-Instruction Mode-V Epilogue (`133..136`) -/

private theorem wp_bv64_sub_add_const (sp0 : BitVec 64) {a b : Nat} (hle : b ≤ a) :
    sp0 - BitVec.ofNat 64 a + BitVec.ofNat 64 b = sp0 - BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hs := sp0.isLt; omega

private theorem wpMemInv_load_saved {ctx : WpCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {remDepth : Nat} {raStack : List (BitVec 64)} {dmem : Mem 64} {idx : Nat}
    (hmem : WpMemInv ctx mem fw remDepth raStack dmem) (hi : idx < 2) :
    let sp0 := ctx.sEntry.regs.get64 .rsp
    ∃ z, Mem.loadInt dmem
      ((sp0 - BitVec.ofNat 64 wpSavedRegsBytes) + BitVec.ofNat 64 (8 * idx)) 8 = some z ∧
      BitVec.ofInt 64 z = (wpSavedStackWords ctx.sEntry)[idx]'(by
        dsimp only [wpSavedStackWords]; simp; exact hi) := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have h1 : (array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((JitCommon.memToBytes mem).At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw ⋆
        region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
        array64 (sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * raStack.length)) raStack ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
    unfold WpMemInv at hmem; sep_ac hmem
  exact mem_loadInt_array64 (by dsimp only [wpSavedStackWords]; simp; exact hi) h1

private theorem wpMemInv_load_ra {ctx : WpCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {remDepth : Nat} {raStack : List (BitVec 64)} {dmem : Mem 64}
    (hmem : WpMemInv ctx mem fw remDepth raStack dmem) :
    ∃ z, Mem.loadInt dmem (ctx.sEntry.regs.get64 .rsp) 8 = some z ∧
      BitVec.ofInt 64 z = ctx.ra.toBitVec := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have h1 : (cell64 sp0 ctx.ra.toBitVec ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((JitCommon.memToBytes mem).At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw ⋆
        region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
        array64 (sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * raStack.length)) raStack ⋆
        array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
        ctx.frameR)) dmem := by
    unfold WpMemInv at hmem; sep_ac hmem
  exact mem_loadInt_cell64 h1

private theorem wpMemInv_return_split {ctx : WpCtx} (hctx : WpCtxOk ctx) {mem : List Nat}
    {fw : List (BitVec 64)} {dmem : Mem 64} {R0 : Mem 64 → Prop}
    {inRest : List (BitVec 64 × List UInt8)}
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (hmem : WpMemInv ctx mem fw (ctx.m.maxDepth + 1) [] dmem) :
    ∃ m', dmem =⋆ Eq m' ⋆
      region (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth))
        (wpStackBound ctx.m.maxDepth + 8) ⋆ R0 := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  let b := wpStackBound ctx.m.maxDepth
  have hmd : ctx.m.maxDepth ≤ maxAllowedDepth := (headerOk_bounds hctx.hdr_ok).2.1
  dsimp only [maxAllowedDepth] at hmd
  have hbEq : b = 8 * (ctx.m.maxDepth + 1) + wpSavedRegsBytes := by
    dsimp only [b, wpStackBound, wpSavedRegsBytes]; omega
  have hbd1 : 8 * (ctx.m.maxDepth + 1) + wpSavedRegsBytes ≤ 2 ^ 64 := by
    dsimp only [wpSavedRegsBytes]; omega
  have hbd2 : b + 8 ≤ 2 ^ 64 := by dsimp only [b, wpStackBound, wpSavedRegsBytes]; omega
  have haddr1 : sp0 - BitVec.ofNat 64 b + BitVec.ofNat 64 (8 * (ctx.m.maxDepth + 1)) =
      sp0 - BitVec.ofNat 64 wpSavedRegsBytes := by
    have hle : 8 * (ctx.m.maxDepth + 1) ≤ b := by omega
    rw [wp_bv64_sub_add_const sp0 hle]; congr 2; omega
  have haddr2 : sp0 - BitVec.ofNat 64 b + BitVec.ofNat 64 b = sp0 := BitVec.sub_add_cancel _ _
  have hregSaved : ∀ m, array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes)
      (wpSavedStackWords ctx.sEntry) m →
      region (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) wpSavedRegsBytes m := by
    intro m hm
    simpa [wpSavedStackWords, wpSavedRegsBytes] using
      array64_to_region (by change 8 * 2 ≤ 2 ^ 64; decide) hm
  unfold WpMemInv at hmem
  dsimp only at hmem
  rw [hR, array64_nil] at hmem
  have hrearr :
      ((Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((JitCommon.memToBytes mem).At ctx.arenaBase) ⋆
          array64 ctx.frameBase fw ⋆ arenaMem inRest) ⋆
        (((region (sp0 - BitVec.ofNat 64 b) (8 * (ctx.m.maxDepth + 1)) ⋆
            array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry)) ⋆
          cell64 sp0 ctx.ra.toBitVec) ⋆ R0)) dmem := by
    dsimp only [sp0, b]; sep_ac hmem
  obtain ⟨m1, m2, hu, hd, _, hm2⟩ := sep_iff.mp hrearr
  have hm2' : (region (sp0 - BitVec.ofNat 64 b) (b + 8) ⋆ R0) m2 := by
    refine sep_mono (fun ms hstack => ?_) hm2
    have h12 : (region (sp0 - BitVec.ofNat 64 b) b ⋆ cell64 sp0 ctx.ra.toBitVec) ms := by
      refine sep_mono (fun _ hp => ?_) hstack
      have hres := region_join_add (sp0 - BitVec.ofNat 64 b) hbd1
        (by rw [haddr1]; exact sep_mono_r hregSaved hp)
      rwa [← hbEq] at hres
    exact region_join_add (sp0 - BitVec.ofNat 64 b) hbd2
      (by rw [haddr2]; exact sep_mono_r (fun _ => cell64_to_region _ _) h12)
  have hcomb : (Eq m1 ⋆ (region (sp0 - BitVec.ofNat 64 b) (b + 8) ⋆ R0)) dmem :=
    sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2'⟩
  refine ⟨m1, ?_⟩
  dsimp only [sp0, b] at hcomb
  sep_ac hcomb

/-- Simulate the 3-instruction Mode-V epilogue (`133..136`: `pop r15; pop rbx; ret`), assembling
`ReturnPost` and `JitWpPost`. -/
theorem sim_wp_epilogue {ctx : WpCtx} (hctx : WpCtxOk ctx)
    {scr0 scr1 : List UInt8} {R0 : Mem 64 → Prop} {inRest : List (BitVec 64 × List UInt8)}
    {scrLen rc : Nat} {mem : List Nat} {Q : Nat × Nat → Prop} {ms : MachineState}
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen)
    (hq : Q (rc, encodeBytesNat ((mem.drop ctx.inBs.length).take ctx.m.outLen)))
    (hok : WpAtOk ctx rc mem ms) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (ReturnPost x64Machine ctx.sEntry ctx.ra (wpStackBound ctx.m.maxDepth) R0
        [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen)]
        (JitWpPost ctx.m ctx.inBs scrLen Q)) ms := by
  obtain ⟨fw, _, hmem⟩ := hok.fw_ex
  let sp0 := ctx.sEntry.regs.get64 .rsp
  obtain ⟨z0, hz0, hbv0⟩ := wpMemInv_load_saved hmem (idx := 0) (by decide)
  obtain ⟨z1, hz1, hbv1⟩ := wpMemInv_load_saved hmem (idx := 1) (by decide)
  obtain ⟨zRa, hzRa, hbvRa⟩ := wpMemInv_load_ra hmem
  have hsp0 : sp0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 0 = sp0 - 16#64 := BitVec.add_zero _
  have hsp1 : sp0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = sp0 - 8#64 :=
    wp_bv64_sub_add_const sp0 (by decide)
  rw [hsp0] at hz0; rw [hsp1] at hz1
  have jb_r15 : jitInstrBytes (iPop .r15) = 2 := rfl
  have jb_rbx : jitInstrBytes (iPop .rbx) = 1 := rfl
  -- 133: POP r15 (2 B -> 135)
  have hstep0 := wp_step_pop hctx (atWpEntryOk133 ctx.m rfl) hok.pc_eq (by rw [hok.rsp]; exact hz0)
  rw [jb_r15] at hstep0
  refine wp_ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 135 := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 rc := by
    rw [hms1]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hok.rax_eq]
  have hr15_1 : ms1.data.regs.get64 .r15 = ctx.sEntry.regs.get64 .r15 := by
    rw [hms1]; dsimp only; rw [reg64_get_set_eq, hbv0]; rfl
  have hrsp1 : ms1.data.regs.get64 .rsp = sp0 - 8#64 := by
    rw [hms1]; dsimp only; rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hok.rsp]
    exact hsp1
  have hu1 : ∀ r ∈ wpUntouchedRegs, ms1.data.regs.get64 r = ctx.sEntry.regs.get64 r := by
    rw [hms1]; exact wpUntouched_set64 (wpUntouched_set64 hok.callee_untouched (by simp)) (by simp)
  have hdmem1 : ms1.data.dmem = ms.data.dmem := by rw [hms1]
  clear hms1
  -- 135: POP rbx (1 B -> 136)
  have hstep1 := wp_step_pop hctx (atWpEntryOk133 ctx.m rfl) hpc1 (by rw [hdmem1, hrsp1]; exact hz1)
  rw [jb_rbx] at hstep1
  refine wp_ev_step1_bind hstep1 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 136 := by rw [hms2]
  have hrax2 : ms2.data.regs.get64 .rax = BitVec.ofNat 64 rc := by
    rw [hms2]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hrax1]
  have hr15_2 : ms2.data.regs.get64 .r15 = ctx.sEntry.regs.get64 .r15 := by
    rw [hms2]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr15_1]
  have hrbx2 : ms2.data.regs.get64 .rbx = ctx.sEntry.regs.get64 .rbx := by
    rw [hms2]; dsimp only; rw [reg64_get_set_eq, hbv1]; rfl
  have hrsp2 : ms2.data.regs.get64 .rsp = sp0 := by
    rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hrsp1]
    exact BitVec.sub_add_cancel _ _
  have hu2 : ∀ r ∈ wpUntouchedRegs, ms2.data.regs.get64 r = ctx.sEntry.regs.get64 r := by
    rw [hms2]; exact wpUntouched_set64 (wpUntouched_set64 hu1 (by simp)) (by simp)
  have hdmem2 : ms2.data.dmem = ms.data.dmem := by rw [hms2]; exact hdmem1
  clear hms2
  -- 136: RET (pops ctx.ra from [sp0], sets RSP := sp0 + 8#64)
  refine wp_ev_step1 (wp_step_ret hctx (atWpEntryOk133 ctx.m rfl) hpc2
    (by rw [hdmem2, hrsp2]; exact hzRa)) (.done _ ?_)
  have hpcRa : Int64.ofBitVec (BitVec.ofInt 64 zRa) = ctx.ra := by
    rw [hbvRa, int64_ofBitVec_toBitVec]
  have hcal : x64BenchAbi.calleeSavedOk ctx.sEntry
      { ms2.data with regs := ms2.data.regs.set64 .rsp (ms2.data.regs.get64 .rsp + 8#64) } := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [reg64_get_set_ne _ (by decide), hrbx2]
    · rw [reg64_get_set_ne _ (by decide)]; exact hu2 .rbp (by simp)
    · rw [reg64_get_set_ne _ (by decide)]; exact hu2 .r12 (by simp)
    · rw [reg64_get_set_ne _ (by decide)]; exact hu2 .r13 (by simp)
    · rw [reg64_get_set_ne _ (by decide)]; exact hu2 .r14 (by simp)
    · rw [reg64_get_set_ne _ (by decide), hr15_2]
  have hspRet : x64BenchAbi.spRestored ctx.sEntry
      { ms2.data with regs := ms2.data.regs.set64 .rsp (ms2.data.regs.get64 .rsp + 8#64) } := by
    dsimp only [x64BenchAbi]; rw [reg64_get_set_eq, hrsp2]
  have hmem2 : WpMemInv ctx mem fw (ctx.m.maxDepth + 1) [] ms2.data.dmem := by
    rw [hdmem2]; exact hmem
  have h1 : (Eq ((JitX64.memToBytes mem).At ctx.arenaBase) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
        region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth))
          (8 * (ctx.m.maxDepth + 1)) ⋆
        array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) ms2.data.dmem := by
    unfold WpMemInv at hmem2; dsimp only at hmem2
    rw [wpMemToBytes_eq, array64_nil] at hmem2; sep_ac hmem2
  have hlen0 : (JitX64.memToBytes mem).length = ctx.arenaLen := by
    rw [memToBytes_length, hok.mem_len]
  have hload0 :
      ms2.data.dmem.loadBytes ctx.arenaBase ctx.arenaLen = some (JitX64.memToBytes mem) := by
    rw [← hlen0]
    have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha
    exact loadBytes_sep_At (by omega : (JitX64.memToBytes mem).length ≤ 2 ^ 64) h1
  have hretGpr :
      (ms2.data.regs.set64 .rsp (ms2.data.regs.get64 .rsp + 8#64)).get64 .rax =
        BitVec.ofNat 64 rc := by
    rw [reg64_get_set_ne _ (by decide), hrax2]
  refine ⟨hpcRa, hcal, hspRet, ⟨#[JitX64.memToBytes mem], ⟨rfl, fun k hk => by
        match k with
        | 0 => simpa [List.getD] using hload0
        | k + 1 => have : k + 1 < 1 := hk; omega⟩, ?_⟩,
    wpMemInv_return_split hctx hR hmem2⟩
  dsimp only [x64Machine, x64BenchAbi, JitWpPost, decodeJitWpOk]
  rw [hretGpr]
  refine ⟨rfl, ?_, ?_⟩
  · change (JitX64.memToBytes mem).length = _; rw [hlen0, harenaEq]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hok.rc_lt]
    change Q (rc,
      JitX64.encodeBytesU8 (((JitX64.memToBytes mem).drop ctx.inBs.length).take ctx.m.outLen))
    rw [encodeBytesU8_memToBytes_slice]; exact hq

/-! ## 4. Entry Prologue (`0..17`), Input Copy (`18..50`), Tail Zero (`51..86`), & ABI Init -/

private def WpCopyMemInv (ctx : WpCtx) (buf : List UInt8) (fw : List (BitVec 64))
    (dmem : Mem 64) : Prop :=
  let sp0 := ctx.sEntry.regs.get64 .rsp
  (Eq (ctx.inBs.At ctx.inPtr) ⋆
    Eq (buf.At ctx.arenaBase) ⋆
    array64 ctx.frameBase fw ⋆
    region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * (ctx.m.maxDepth + 1)) ⋆
    array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
    cell64 sp0 ctx.ra.toBitVec ⋆
    ctx.frameR) dmem

private structure WpEntryPinned (ctx : WpCtx) (regs : Reg64s) : Prop where
  rsi : regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length
  r9 : regs.get64 .r9 = BitVec.ofNat 64 ctx.arenaLen
  rbx : regs.get64 .rbx = ctx.arenaBase
  r15 : regs.get64 .r15 = ctx.frameBase
  rsp : regs.get64 .rsp = ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 wpSavedRegsBytes
  untouched : ∀ r ∈ wpUntouchedRegs, regs.get64 r = ctx.sEntry.regs.get64 r

private theorem WpEntryPinned.set_copy {ctx : WpCtx} {regs : Reg64s} {r : Reg64} {v : BitVec 64}
    (h : WpEntryPinned ctx regs) (hr : r ∈ [Reg64.rax, .rcx, .rdx, .rdi]) :
    WpEntryPinned ctx (regs.set64 r v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    exact ⟨h.rsi, h.r9, h.rbx, h.r15, h.rsp, wpUntouched_set64 h.untouched (by simp)⟩

private theorem region_8_to_cell64 (a : BitVec 64) {m : Mem 64} (h : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m := by
  rcases h with ⟨bs, hlen, rfl⟩
  let v : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs)
  have hbytes : Int.toBytes 8 v.toInt = bs := by
    have h1 : Int.toBytes 8 v.toInt = Int.toBytes 8 (Int.ofBytes bs) := by
      rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := Int.ofBytes bs)]
      congr 1
      simp only [Int.take, v, BitVec.toInt_ofInt]
      have hpow : (2 ^ (8 * 8) : Int) = 2 ^ 64 := rfl
      rw [hpow]; exact Int.bmod_emod
    rw [h1, Int.toBytes_ofBytes _ _ (by omega)]
    simpa [hlen] using List.take_length (l := bs)
  exact ⟨v, by unfold cell64; rw [hbytes]⟩

private theorem region_16_to_array64 (a : BitVec 64) {m : Mem 64} (h : region a 16 m) :
    ∃ ws : List (BitVec 64), ws.length = 2 ∧ array64 a ws m := by
  have hsp : (region a 8 ⋆ region (a + 8#64) 8) m :=
    region_split_add a (n1 := 8) (n2 := 8) (by decide) h
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hsp
  obtain ⟨v0, hv0⟩ := region_8_to_cell64 a hm1
  obtain ⟨v1, hv1⟩ := region_8_to_cell64 (a + 8#64) hm2
  refine ⟨[v0, v1], rfl, ?_⟩
  rw [array64_cons, array64_cons, array64_nil, sep_emp]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hv0, hv1⟩

private theorem sim_wp_entry_pushes {ctx : WpCtx} (hctx : WpCtxOk ctx)
    {sw0 : List (BitVec 64)} {buf0 : List UInt8} {fw0 : List (BitVec 64)}
    (hswLen : sw0.length = 2)
    (hmem0 :
      let sp0 := ctx.sEntry.regs.get64 .rsp
      (Eq (ctx.inBs.At ctx.inPtr) ⋆
        Eq (buf0.At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw0 ⋆
        region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * (ctx.m.maxDepth + 1)) ⋆
        array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) sw0 ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆
        ctx.frameR) ctx.sEntry.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (fun ms' =>
        ms'.pc = ctx.baseAddr + Int64.ofNat 3 ∧
        ms'.data.regs = ctx.sEntry.regs.set64 .rsp
          (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 wpSavedRegsBytes) ∧
        WpCopyMemInv ctx buf0 fw0 ms'.data.dmem)
      ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  let spLow := sp0 - BitVec.ofNat 64 wpSavedRegsBytes
  let P_rest : Mem 64 → Prop :=
    Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq (buf0.At ctx.arenaBase) ⋆
    array64 ctx.frameBase fw0 ⋆
    region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * (ctx.m.maxDepth + 1)) ⋆
    cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR
  have hmemA : (array64 spLow sw0 ⋆ P_rest) ctx.sEntry.dmem := by
    dsimp only [spLow, P_rest, sp0] at hmem0 ⊢; sep_ac hmem0
  have ha1 : sp0 - 8#64 = spLow + BitVec.ofNat 64 (8 * 1) :=
    (wp_bv64_sub_add_const sp0 (by decide : 8 ≤ 16)).symm
  have ha0 : sp0 - 16#64 = spLow + BitVec.ofNat 64 (8 * 0) := (BitVec.add_zero _).symm
  have hsub8 : (sp0 - 8#64) - 8#64 = sp0 - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := sp0.isLt; dsimp only [Width.bits]; omega
  have hset_rsp : ∀ (regs : Reg64s) (a b : BitVec 64),
      (regs.set64 .rsp a).set64 .rsp b = regs.set64 .rsp b := fun _ _ _ => rfl
  -- Push 0: RBX -> slot 1 (sp0 - 8)
  obtain ⟨⟨z1, hz1⟩, hst1⟩ := mem_storeInt_array64 (ctx.sEntry.regs.get64 .rbx) (i := 1)
    (by omega) hmemA
  have hstep0 := wp_step_push hctx (atWpEntryPre0 ctx.m rfl)
    (ms := ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩) rfl (by rw [ha1]; exact hz1)
  rw [show jitInstrBytes (iPush .rbx) = 1 from rfl] at hstep0
  refine wp_ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 1 := by rw [hms1]
  have hregs1 : ms1.data.regs = ctx.sEntry.regs.set64 .rsp (sp0 - 8#64) := by rw [hms1]
  have hmem1 : (array64 spLow (sw0.set 1 (ctx.sEntry.regs.get64 .rbx)) ⋆ P_rest) ms1.data.dmem := by
    rw [hms1]; dsimp only; rw [ha1]; exact hst1
  clear hms1
  -- Push 1: R15 -> slot 0 (sp0 - 16)
  let sw1 := sw0.set 1 (ctx.sEntry.regs.get64 .rbx)
  obtain ⟨⟨z0, hz0⟩, hst0⟩ := mem_storeInt_array64 (ctx.sEntry.regs.get64 .r15) (i := 0)
    (by simp [hswLen]) hmem1
  have hrsp1 : ms1.data.regs.get64 .rsp - 8#64 = sp0 - 16#64 := by
    rw [hregs1, reg64_get_set_eq]; exact hsub8
  have hstep1 := wp_step_push hctx (atWpEntryPre0 ctx.m rfl) hpc1 (by rw [hrsp1, ha0]; exact hz0)
  rw [show jitInstrBytes (iPush .r15) = 2 from rfl] at hstep1
  refine wp_ev_step1_bind hstep1 fun ms2 hms2 => .done _ ?_
  refine ⟨by rw [hms2], by rw [hms2]; dsimp only; rw [hrsp1, hregs1, hset_rsp], ?_⟩
  rw [hms2]; dsimp only
  rw [hrsp1, ha0, hregs1, reg64_get_set_ne _ (by decide)]
  have hswEq : sw1.set 0 (ctx.sEntry.regs.get64 .r15) = wpSavedStackWords ctx.sEntry := by
    dsimp only [sw1]
    match sw0, hswLen with
    | [_, _], _ => rfl
  rw [hswEq] at hst0
  unfold WpCopyMemInv; dsimp only [P_rest, spLow, sp0] at hst0 ⊢; sep_ac hst0

private theorem sim_wp_entry_pin {ctx : WpCtx} (hctx : WpCtxOk ctx)
    {buf0 : List UInt8} {fw0 : List (BitVec 64)} {ms : MachineState}
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat 3)
    (hregs : ms.data.regs = ctx.sEntry.regs.set64 .rsp
      (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 wpSavedRegsBytes))
    (hrdi : ctx.sEntry.regs.get64 .rdi = ctx.inPtr)
    (hrsi : ctx.sEntry.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length)
    (hrdx : ctx.sEntry.regs.get64 .rdx = ctx.arenaBase)
    (hrcx : ctx.sEntry.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen)
    (hr8 : ctx.sEntry.regs.get64 .r8 = ctx.frameBase)
    (hmem : WpCopyMemInv ctx buf0 fw0 ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (fun ms' =>
        ms'.pc = ctx.baseAddr + Int64.ofNat wpCopyLoopOff ∧
        ms'.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 0 ∧
        ms'.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 0 ∧
        ms'.data.regs.get64 .rcx = BitVec.ofNat 64 ctx.inBs.length ∧
        WpEntryPinned ctx ms'.data.regs ∧
        WpCopyMemInv ctx buf0 fw0 ms'.data.dmem) ms := by
  have hu0 : ∀ r ∈ wpUntouchedRegs, ms.data.regs.get64 r = ctx.sEntry.regs.get64 r := by
    rw [hregs]; exact wpUntouched_set64 (fun _ _ => rfl) (by simp)
  -- 3: MOV rbx, rdx (3 B -> 6)
  have hs0 := wp_step_movReg64 hctx (atWpEntryPre0 ctx.m rfl) hpc
  rw [show jitInstrBytes (iMovReg64 .rbx .rdx) = 3 from rfl] at hs0
  refine wp_ev_step1_bind hs0 fun m1 hm1 => ?_
  have hpc1 : m1.pc = ctx.baseAddr + Int64.ofNat 6 := by rw [hm1]
  have hrdi1 : m1.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs,
      reg64_get_set_ne _ (by decide), hrdi]
  have hrsi1 : m1.data.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length := by
    rw [hm1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs,
      reg64_get_set_ne _ (by decide), hrsi]
  have hrcx1 : m1.data.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hm1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs,
      reg64_get_set_ne _ (by decide), hrcx]
  have hr8_1 : m1.data.regs.get64 .r8 = ctx.frameBase := by
    rw [hm1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs,
      reg64_get_set_ne _ (by decide), hr8]
  have hrbx1 : m1.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hm1]; dsimp only; rw [reg64_get_set_eq, hregs, reg64_get_set_ne _ (by decide), hrdx]
  have hrsp1 : m1.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 wpSavedRegsBytes := by
    rw [hm1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs, reg64_get_set_eq]
  have hu1 : ∀ r ∈ wpUntouchedRegs, m1.data.regs.get64 r = ctx.sEntry.regs.get64 r := by
    rw [hm1]; exact wpUntouched_set64 hu0 (by simp)
  have hmem1 : WpCopyMemInv ctx buf0 fw0 m1.data.dmem := by rw [hm1]; exact hmem
  clear hm1
  -- 6: MOV r9, rcx (3 B -> 9)
  have hs1 := wp_step_movReg64 hctx (atWpEntryPre0 ctx.m rfl) hpc1
  rw [show jitInstrBytes (iMovReg64 .r9 .rcx) = 3 from rfl] at hs1
  refine wp_ev_step1_bind hs1 fun m2 hm2 => ?_
  have hpc2 : m2.pc = ctx.baseAddr + Int64.ofNat 9 := by rw [hm2]
  have hrdi2 : m2.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi1]
  have hrsi2 : m2.data.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsi1]
  have hr9_2 : m2.data.regs.get64 .r9 = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hm2]; dsimp only; rw [reg64_get_set_eq, hrcx1]
  have hr8_2 : m2.data.regs.get64 .r8 = ctx.frameBase := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr8_1]
  have hrbx2 : m2.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx1]
  have hrsp2 : m2.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 wpSavedRegsBytes := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsp1]
  have hu2 : ∀ r ∈ wpUntouchedRegs, m2.data.regs.get64 r = ctx.sEntry.regs.get64 r := by
    rw [hm2]; exact wpUntouched_set64 hu1 (by simp)
  have hmem2 : WpCopyMemInv ctx buf0 fw0 m2.data.dmem := by rw [hm2]; exact hmem1
  clear hm2
  -- 9: MOV r15, r8 (3 B -> 12)
  have hs2 := wp_step_movReg64 hctx (atWpEntryPre0 ctx.m rfl) hpc2
  rw [show jitInstrBytes (iMovReg64 .r15 .r8) = 3 from rfl] at hs2
  refine wp_ev_step1_bind hs2 fun m3 hm3 => ?_
  have hpc3 : m3.pc = ctx.baseAddr + Int64.ofNat 12 := by rw [hm3]
  have hrdi3 : m3.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi2]
  have hpin3 : WpEntryPinned ctx m3.data.regs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsi2]
    · rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr9_2]
    · rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx2]
    · rw [hm3]; dsimp only; rw [reg64_get_set_eq, hr8_2]
    · rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsp2]
    · rw [hm3]; exact wpUntouched_set64 hu2 (by simp)
  have hmem3 : WpCopyMemInv ctx buf0 fw0 m3.data.dmem := by rw [hm3]; exact hmem2
  clear hm3
  -- 12: MOV rdx, rbx (3 B -> 15)
  have hs3 := wp_step_movReg64 hctx (atWpEntryPre0 ctx.m rfl) hpc3
  rw [show jitInstrBytes (iMovReg64 .rdx .rbx) = 3 from rfl] at hs3
  refine wp_ev_step1_bind hs3 fun m4 hm4 => ?_
  have hpc4 : m4.pc = ctx.baseAddr + Int64.ofNat 15 := by rw [hm4]
  have hrdi4 : m4.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi3]
  have hrdx4 : m4.data.regs.get64 .rdx = ctx.arenaBase := by
    rw [hm4]; dsimp only; rw [reg64_get_set_eq, hpin3.rbx]
  have hpin4 : WpEntryPinned ctx m4.data.regs := by
    rw [hm4]; dsimp only; exact hpin3.set_copy (by simp)
  have hmem4 : WpCopyMemInv ctx buf0 fw0 m4.data.dmem := by rw [hm4]; exact hmem3
  clear hm4
  -- 15: MOV rcx, rsi (3 B -> 18 = wpCopyLoopOff)
  have hs4 := wp_step_movReg64 hctx (atWpEntryPre0 ctx.m rfl) hpc4
  rw [show jitInstrBytes (iMovReg64 .rcx .rsi) = 3 from rfl] at hs4
  refine wp_ev_step1_bind hs4 fun m5 hm5 => .done _ ?_
  refine ⟨by rw [hm5], ?_, ?_, ?_, ?_, by rw [hm5]; exact hmem4⟩
  · rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi4, BitVec.add_zero]
  · rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx4, BitVec.add_zero]
  · rw [hm5]; dsimp only; rw [reg64_get_set_eq, hpin4.rsi]
  · rw [hm5]; dsimp only; exact hpin4.set_copy (by simp)

private theorem sim_wp_copy_input {ctx : WpCtx} (hctx : WpCtxOk ctx) {fw : List (BitVec 64)}
    {scrLen : Nat} (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen) :
    ∀ (rem idx : Nat) (buf : List UInt8) (ms : MachineState),
      idx + rem = ctx.inBs.length →
      buf.length = ctx.arenaLen →
      (∀ j < idx, buf[j]? = ctx.inBs[j]?) →
      ms.pc = ctx.baseAddr + Int64.ofNat wpCopyLoopOff →
      ms.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 idx →
      ms.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 idx →
      ms.data.regs.get64 .rcx = BitVec.ofNat 64 rem →
      WpEntryPinned ctx ms.data.regs →
      WpCopyMemInv ctx buf fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' => ∃ buf' : List UInt8,
          buf'.length = ctx.arenaLen ∧
          (∀ j < ctx.inBs.length, buf'[j]? = ctx.inBs[j]?) ∧
          ms'.pc = ctx.baseAddr + Int64.ofNat wpZeroSetupOff ∧
          ms'.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 ctx.inBs.length ∧
          WpEntryPinned ctx ms'.data.regs ∧
          WpCopyMemInv ctx buf' fw ms'.data.dmem) ms := by
  have hat18 : AtByteOff (lowerWpMod ctx.m) 0 18 (iCmpImm0 .rcx) := atWpEntryCopy18 ctx.m rfl
  have hat22 : AtByteOff (lowerWpMod ctx.m) 0 22 (iJccRel .z wpZeroSetupOff) :=
    atWpEntryCopy18 ctx.m rfl
  have hat28 : AtByteOff (lowerWpMod ctx.m) 0 28 (iLoad8Z .rax .rdi 0) := atWpEntryCopy18 ctx.m rfl
  have hat32 : AtByteOff (lowerWpMod ctx.m) 0 32 (iStore8 .rdx .rax 0) := atWpEntryCopy18 ctx.m rfl
  have hat34 : AtByteOff (lowerWpMod ctx.m) 0 34 (iAddImm64 .rdi 1) := atWpEntryCopy18 ctx.m rfl
  have hat38 : AtByteOff (lowerWpMod ctx.m) 0 38 (iAddImm64 .rdx 1) := atWpEntryCopy18 ctx.m rfl
  have hat42 : AtByteOff (lowerWpMod ctx.m) 0 42 (iSubImm64 .rcx 1) := atWpEntryCopy18 ctx.m rfl
  have hat46 : AtByteOff (lowerWpMod ctx.m) 0 46 (iJmpRel 46 wpCopyLoopOff) :=
    atWpEntryCopy18 ctx.m rfl
  intro rem
  induction rem with
  | zero =>
    intro idx buf ms hsum hbufLen hpre hpc _ hrdx hrcx hpin hmem
    have hidx : idx = ctx.inBs.length := by omega
    subst hidx
    have hs18 := wp_step_cmpImm0 hctx hat18 hpc
    rw [show jitInstrBytes (iCmpImm0 .rcx) = 4 from rfl] at hs18
    refine wp_ev_step1 hs18 ?_
    have hs22 := wp_step_jccRel hctx hat22
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat 22 }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = true := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]; decide
    rw [hzf] at hs22; simp only [↓reduceIte] at hs22
    exact wp_ev_step1 hs22 (.done _ ⟨buf, hbufLen, hpre, rfl, hrdx, hpin, hmem⟩)
  | succ rem' ih =>
    intro idx buf ms hsum hbufLen hpre hpc hrdi hrdx hrcx hpin hmem
    have hinLt : idx < ctx.inBs.length := by omega
    have hbufIdxLt : idx < buf.length := by omega
    have hremLt : rem' + 1 < 2 ^ 64 := by
      have hi := hctx.in_le; dsimp only [maxBufLen] at hi; omega
    have hs18 := wp_step_cmpImm0 hctx hat18 hpc
    rw [show jitInstrBytes (iCmpImm0 .rcx) = 4 from rfl] at hs18
    refine wp_ev_step1 hs18 ?_
    have hs22 := wp_step_jccRel hctx hat22
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat 22 }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = false := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]
      apply decide_eq_false
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at hn; omega
    rw [hzf, jitInstrBytes_iJccRel] at hs22
    simp only [Bool.false_eq_true, ↓reduceIte] at hs22
    refine wp_ev_step1 hs22 ?_
    let ms0 : MachineState :=
      { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
        pc := ctx.baseAddr + Int64.ofNat 28 }
    let b := ctx.inBs[idx]'hinLt
    have hsliceIn : (ctx.inBs.drop idx).take 1 = [b] := by
      rw [List.drop_eq_getElem_cons hinLt]; rfl
    have hinSz : ctx.inBs.length ≤ 2 ^ 64 := by
      have hi := hctx.in_le; dsimp only [maxBufLen] at hi; omega
    let sp0 := ctx.sEntry.regs.get64 .rsp
    have hldIn : Mem.loadInt ms.data.dmem (ctx.inPtr + BitVec.ofNat 64 idx) 1 =
        some (Int.ofBytes [b]) := by
      have h1 : (Eq (ctx.inBs.At ctx.inPtr) ⋆
          (Eq (buf.At ctx.arenaBase) ⋆ array64 ctx.frameBase fw ⋆
            region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth))
              (8 * (ctx.m.maxDepth + 1)) ⋆
            array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
            cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) ms.data.dmem := by
        unfold WpCopyMemInv at hmem; sep_ac hmem
      have hl := mem_loadInt_bytes_slice (addr := idx) (w := 1) hinSz (by omega) h1
      rwa [hsliceIn] at hl
    have hrdi0 : ms0.data.regs.get64 .rdi + BitVec.ofNat 64 0 = ctx.inPtr + BitVec.ofNat 64 idx :=
      by dsimp only [ms0]; rw [hrdi, BitVec.add_zero]
    have hs28 := wp_step_load8Z hctx hat28 (ms := ms0) rfl (by rw [hrdi0]; exact hldIn)
    rw [show jitInstrBytes (iLoad8Z .rax .rdi 0) = 4 from rfl] at hs28
    refine wp_ev_step1_bind hs28 fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 32 := by rw [hms1]
    have hrax1 : ms1.data.regs.get64 .rax = b.toBitVec.zeroExtend 64 := by
      rw [hms1]; dsimp only [ms0]; rw [reg64_get_set_eq]
      apply congrArg (BitVec.zeroExtend 64)
      apply BitVec.eq_of_toNat_eq
      simp only [Int.ofBytes_cons, BitVec.toNat_ofInt]
      have hlt : b.toNat < 256 := b.toFin.isLt
      change ((0 * 256 + (b.toNat : Int)) % 256).toNat = b.toNat; omega
    have hrdi1 : ms1.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 idx := by
      rw [hms1]; dsimp only [ms0]; rw [reg64_get_set_ne _ (by decide), hrdi]
    have hrdx1 : ms1.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 idx := by
      rw [hms1]; dsimp only [ms0]; rw [reg64_get_set_ne _ (by decide), hrdx]
    have hrcx1 : ms1.data.regs.get64 .rcx = BitVec.ofNat 64 (rem' + 1) := by
      rw [hms1]; dsimp only [ms0]; rw [reg64_get_set_ne _ (by decide), hrcx]
    have hpin1 : WpEntryPinned ctx ms1.data.regs := by
      rw [hms1]; dsimp only [ms0]; exact hpin.set_copy (by simp)
    have hmem1 : WpCopyMemInv ctx buf fw ms1.data.dmem := by rw [hms1]; exact hmem
    clear hms1
    have hbufSz : buf.length ≤ 2 ^ 64 := by
      have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
    have hbufSep : (Eq (buf.At ctx.arenaBase) ⋆
        (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
          region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth))
            (8 * (ctx.m.maxDepth + 1)) ⋆
          array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
          cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) ms1.data.dmem := by
      unfold WpCopyMemInv at hmem1; sep_ac hmem1
    have htake8 : (b.toBitVec.zeroExtend 64).take 8 = b.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.take, BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      have hlt : b.toNat < 256 := b.toFin.isLt
      change (b.toNat % 2 ^ 64) >>> 0 % 2 ^ 8 = b.toNat
      simp only [Nat.shiftRight_zero]; omega
    obtain ⟨hldBuf, hstBuf⟩ :=
      mem_storeInt_bytes_slice (addr := idx) (w := 1) b.toBitVec.toInt hbufSz (by omega) hbufSep
    rw [memToBytes_set_u8 buf idx b hbufIdxLt] at hstBuf
    have hrdx0 : ms1.data.regs.get64 .rdx + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 idx := by rw [hrdx1, BitVec.add_zero]
    have hs32 := wp_step_store8 hctx hat32 hpc1 (by rw [hrdx0]; exact hldBuf)
    rw [show jitInstrBytes (iStore8 .rdx .rax 0) = 2 from rfl] at hs32
    refine wp_ev_step1_bind hs32 fun ms2 hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 34 := by rw [hms2]
    have hregs2 : ms2.data.regs = ms1.data.regs := by rw [hms2]
    have hmem2 : WpCopyMemInv ctx (buf.set idx b) fw ms2.data.dmem := by
      rw [hms2]; dsimp only; rw [hrdx0, hrax1, htake8]
      unfold WpCopyMemInv; dsimp only [sp0] at hstBuf; sep_ac hstBuf
    clear hms2
    have hs34 := wp_step_addImm64 hctx hat34 hpc2
    rw [show jitInstrBytes (iAddImm64 .rdi 1) = 4 from rfl] at hs34
    refine wp_ev_step1_flags_bind hs34 fun ms3 _ hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat 38 := by rw [hms3]
    have hrdi3 : ms3.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 (idx + 1) := by
      rw [hms3]; dsimp only
      rw [reg64_get_set_eq, hregs2, hrdi1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrdx3 : ms3.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 idx := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs2, hrdx1]
    have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 (rem' + 1) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs2, hrcx1]
    have hpin3 : WpEntryPinned ctx ms3.data.regs := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hpin1.set_copy (by simp)
    have hmem3 : WpCopyMemInv ctx (buf.set idx b) fw ms3.data.dmem := by rw [hms3]; exact hmem2
    clear hms3
    have hs38 := wp_step_addImm64 hctx hat38 hpc3
    rw [show jitInstrBytes (iAddImm64 .rdx 1) = 4 from rfl] at hs38
    refine wp_ev_step1_flags_bind hs38 fun ms4 _ hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat 42 := by rw [hms4]
    have hrdi4 : ms4.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 (idx + 1) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi3]
    have hrdx4 : ms4.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 (idx + 1) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_eq, hrdx3, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrcx4 : ms4.data.regs.get64 .rcx = BitVec.ofNat 64 (rem' + 1) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx3]
    have hpin4 : WpEntryPinned ctx ms4.data.regs := by
      rw [hms4]; dsimp only; exact hpin3.set_copy (by simp)
    have hmem4 : WpCopyMemInv ctx (buf.set idx b) fw ms4.data.dmem := by rw [hms4]; exact hmem3
    clear hms4
    have hs42 := wp_step_subImm64 hctx hat42 hpc4
    rw [show jitInstrBytes (iSubImm64 .rcx 1) = 4 from rfl] at hs42
    refine wp_ev_step1_flags_bind hs42 fun ms5 _ hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat 46 := by rw [hms5]
    have hrdi5 : ms5.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 (idx + 1) := by
      rw [hms5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi4]
    have hrdx5 : ms5.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 (idx + 1) := by
      rw [hms5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx4]
    have hrcx5 : ms5.data.regs.get64 .rcx = BitVec.ofNat 64 rem' := by
      rw [hms5]; dsimp only; rw [reg64_get_set_eq, hrcx4, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hpin5 : WpEntryPinned ctx ms5.data.regs := by
      rw [hms5]; dsimp only; exact hpin4.set_copy (by simp)
    have hmem5 : WpCopyMemInv ctx (buf.set idx b) fw ms5.data.dmem := by rw [hms5]; exact hmem4
    clear hms5
    refine wp_ev_step1 (wp_step_jmpRel hctx hat46 hpc5) ?_
    refine ih (idx + 1) (buf.set idx b)
      { data := ms5.data, pc := ctx.baseAddr + Int64.ofNat wpCopyLoopOff }
      (by omega) (by rw [List.length_set]; exact hbufLen) ?_ rfl
      hrdi5 hrdx5 hrcx5 hpin5 hmem5
    intro j hj
    by_cases hjeq : j = idx
    · subst hjeq
      rw [List.getElem?_set_self hbufIdxLt, List.getElem?_eq_getElem hinLt]
    · rw [List.getElem?_set_ne (by omega)]; exact hpre j (by omega)

private theorem sim_wp_zero_tail {ctx : WpCtx} (hctx : WpCtxOk ctx) {fw : List (BitVec 64)}
    {scrLen : Nat} (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen) :
    ∀ (rem idx : Nat) (buf : List UInt8) (ms : MachineState),
      idx + rem = ctx.arenaLen →
      ctx.inBs.length ≤ idx →
      buf.length = ctx.arenaLen →
      (∀ j < ctx.inBs.length, buf[j]? = ctx.inBs[j]?) →
      (∀ j, ctx.inBs.length ≤ j → j < idx → buf[j]? = some 0) →
      ms.pc = ctx.baseAddr + Int64.ofNat wpZeroLoopOff →
      ms.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 idx →
      ms.data.regs.get64 .rcx = BitVec.ofNat 64 rem →
      ms.data.regs.get64 .rax = 0#64 →
      WpEntryPinned ctx ms.data.regs →
      WpCopyMemInv ctx buf fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' =>
          ms'.pc = ctx.baseAddr + Int64.ofNat wpAbiInitOff ∧
          WpEntryPinned ctx ms'.data.regs ∧
          WpCopyMemInv ctx (ctx.inBs ++ List.replicate (ctx.m.outLen + scrLen) 0) fw
            ms'.data.dmem) ms := by
  have hat62 : AtByteOff (lowerWpMod ctx.m) 0 62 (iCmpImm0 .rcx) := atWpEntryZero51 ctx.m rfl
  have hat66 : AtByteOff (lowerWpMod ctx.m) 0 66 (iJccRel .z wpAbiInitOff) :=
    atWpEntryZero51 ctx.m rfl
  have hat72 : AtByteOff (lowerWpMod ctx.m) 0 72 (iStore8 .rdx .rax 0) := atWpEntryZero51 ctx.m rfl
  have hat74 : AtByteOff (lowerWpMod ctx.m) 0 74 (iAddImm64 .rdx 1) := atWpEntryZero51 ctx.m rfl
  have hat78 : AtByteOff (lowerWpMod ctx.m) 0 78 (iSubImm64 .rcx 1) := atWpEntryZero51 ctx.m rfl
  have hat82 : AtByteOff (lowerWpMod ctx.m) 0 82 (iJmpRel 82 wpZeroLoopOff) :=
    atWpEntryZero51 ctx.m rfl
  intro rem
  induction rem with
  | zero =>
    intro idx buf ms hsum hge hbufLen hpre hzero hpc _ hrcx _ hpin hmem
    have hs62 := wp_step_cmpImm0 hctx hat62 hpc
    rw [show jitInstrBytes (iCmpImm0 .rcx) = 4 from rfl] at hs62
    refine wp_ev_step1 hs62 ?_
    have hs66 := wp_step_jccRel hctx hat66
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat 66 }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = true := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]; decide
    rw [hzf] at hs66; simp only [↓reduceIte] at hs66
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
    exact wp_ev_step1 hs66 (.done _ ⟨rfl, hpin, hmem⟩)
  | succ rem' ih =>
    intro idx buf ms hsum hge hbufLen hpre hzero hpc hrdx hrcx hrax hpin hmem
    have hbufIdxLt : idx < buf.length := by omega
    have hremLt : rem' + 1 < 2 ^ 64 := by
      have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
    have hs62 := wp_step_cmpImm0 hctx hat62 hpc
    rw [show jitInstrBytes (iCmpImm0 .rcx) = 4 from rfl] at hs62
    refine wp_ev_step1 hs62 ?_
    have hs66 := wp_step_jccRel hctx hat66
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat 66 }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = false := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]
      apply decide_eq_false
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at hn; omega
    rw [hzf, jitInstrBytes_iJccRel] at hs66
    simp only [Bool.false_eq_true, ↓reduceIte] at hs66
    refine wp_ev_step1 hs66 ?_
    let ms0 : MachineState :=
      { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
        pc := ctx.baseAddr + Int64.ofNat 72 }
    let sp0 := ctx.sEntry.regs.get64 .rsp
    have hbufSz : buf.length ≤ 2 ^ 64 := by
      have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
    have hbufSep : (Eq (buf.At ctx.arenaBase) ⋆
        (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
          region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth))
            (8 * (ctx.m.maxDepth + 1)) ⋆
          array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
          cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) ms0.data.dmem := by
      dsimp only [ms0]; unfold WpCopyMemInv at hmem; sep_ac hmem
    obtain ⟨hldBuf, hstBuf⟩ := mem_storeInt_bytes_slice (addr := idx) (w := 1)
      (0 : UInt8).toBitVec.toInt hbufSz (by omega) hbufSep
    rw [memToBytes_set_u8 buf idx (0 : UInt8) hbufIdxLt] at hstBuf
    have hrdx0 : ms0.data.regs.get64 .rdx + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 idx := by dsimp only [ms0]; rw [hrdx, BitVec.add_zero]
    have hs72 := wp_step_store8 hctx hat72 (ms := ms0) rfl (by rw [hrdx0]; exact hldBuf)
    rw [show jitInstrBytes (iStore8 .rdx .rax 0) = 2 from rfl] at hs72
    refine wp_ev_step1_bind hs72 fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 74 := by rw [hms1]
    have hregs1 : ms1.data.regs = ms.data.regs := by rw [hms1]
    have htake0 : (0#64 : BitVec 64).take 8 = (0 : UInt8).toBitVec := rfl
    have hmem1 : WpCopyMemInv ctx (buf.set idx 0) fw ms1.data.dmem := by
      rw [hms1]; dsimp only [ms0]; rw [hrdx, BitVec.add_zero, hrax, htake0]
      unfold WpCopyMemInv; dsimp only [sp0] at hstBuf; sep_ac hstBuf
    clear hms1
    have hs74 := wp_step_addImm64 hctx hat74 hpc1
    rw [show jitInstrBytes (iAddImm64 .rdx 1) = 4 from rfl] at hs74
    refine wp_ev_step1_flags_bind hs74 fun ms2 _ hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 78 := by rw [hms2]
    have hrdx2 : ms2.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 (idx + 1) := by
      rw [hms2]; dsimp only
      rw [reg64_get_set_eq, hregs1, hrdx, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrcx2 : ms2.data.regs.get64 .rcx = BitVec.ofNat 64 (rem' + 1) := by
      rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs1, hrcx]
    have hrax2 : ms2.data.regs.get64 .rax = 0#64 := by
      rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs1, hrax]
    have hpin2 : WpEntryPinned ctx ms2.data.regs := by
      rw [hms2]; dsimp only; rw [hregs1]; exact hpin.set_copy (by simp)
    have hmem2 : WpCopyMemInv ctx (buf.set idx 0) fw ms2.data.dmem := by rw [hms2]; exact hmem1
    clear hms2
    have hs78 := wp_step_subImm64 hctx hat78 hpc2
    rw [show jitInstrBytes (iSubImm64 .rcx 1) = 4 from rfl] at hs78
    refine wp_ev_step1_flags_bind hs78 fun ms3 _ hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat 82 := by rw [hms3]
    have hrdx3 : ms3.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 (idx + 1) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx2]
    have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 rem' := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq, hrcx2, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hrax3 : ms3.data.regs.get64 .rax = 0#64 := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax2]
    have hpin3 : WpEntryPinned ctx ms3.data.regs := by
      rw [hms3]; dsimp only; exact hpin2.set_copy (by simp)
    have hmem3 : WpCopyMemInv ctx (buf.set idx 0) fw ms3.data.dmem := by rw [hms3]; exact hmem2
    clear hms3
    refine wp_ev_step1 (wp_step_jmpRel hctx hat82 hpc3) ?_
    refine ih (idx + 1) (buf.set idx 0)
      { data := ms3.data, pc := ctx.baseAddr + Int64.ofNat wpZeroLoopOff }
      (by omega) (by omega) (by rw [List.length_set]; exact hbufLen)
      (fun j hj => by rw [List.getElem?_set_ne (by omega)]; exact hpre j hj)
      (fun j hj1 hj2 => by
        by_cases hjeq : j = idx
        · subst hjeq; rw [List.getElem?_set_self hbufIdxLt]
        · rw [List.getElem?_set_ne (by omega)]; exact hzero j hj1 (by omega))
      rfl hrdx3 hrcx3 hrax3 hpin3 hmem3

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
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat wpAbiInitOff)
    (hpin : WpEntryPinned ctx ms.data.regs)
    (hmem : WpMemInv ctx st0.mem fw0 (ctx.m.maxDepth + 1) [] ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (WpStateInv ctx st0) ms := by
  have hslotLt : ∀ r < 6, r < fw0.length := by
    intro r hr; rw [hfwLen]; unfold jitWpFrameBufWords
    dsimp only [jitWpFrameWords, JitCommon.jitFrameWords]; omega
  have houtLt32 : ctx.m.outLen < u32Mod := by
    have h1 := (headerOk_bounds hctx.hdr_ok).1; dsimp only [maxBufLen, u32Mod] at h1 ⊢; omega
  -- 87: MOV qword ptr [r15 + 0], 0 (7 B -> 94)
  obtain ⟨⟨z0, hz0⟩, hst0⟩ := wpMemInv_store_frame (idx := 0) 0#64 hmem (hslotLt 0 (by decide))
  have hs87 := wp_step_storeImm64 hctx (atWpEntryAbi87 ctx.m rfl) hpc (by rw [hpin.r15]; exact hz0)
  rw [show jitInstrBytes (iStoreImm64 .r15 0 0) = 7 from rfl] at hs87
  refine wp_ev_step1_bind hs87 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 94 := by rw [hms1]
  have hpin1 : WpEntryPinned ctx ms1.data.regs := by rw [hms1]; exact hpin
  let fw1 := fw0.set 0 0#64
  have hmem1 : WpMemInv ctx st0.mem fw1 (ctx.m.maxDepth + 1) [] ms1.data.dmem := by
    rw [hms1]; dsimp only; rw [hpin.r15]; exact hst0
  clear hms1
  -- 94: MOV [r15 + 8], rsi (4 B -> 98)
  obtain ⟨⟨z1, hz1⟩, hst1⟩ := wpMemInv_store_frame (idx := 1)
    (BitVec.ofNat 64 ctx.inBs.length) hmem1 (by simp [fw1]; exact hslotLt 1 (by decide))
  have hs94 := wp_step_store64 hctx (atWpEntryAbi87 ctx.m rfl) hpc1 (by rw [hpin1.r15]; exact hz1)
  rw [show jitInstrBytes (iStore64 .r15 .rsi 8) = 4 from rfl] at hs94
  refine wp_ev_step1_bind hs94 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 98 := by rw [hms2]
  have hpin2 : WpEntryPinned ctx ms2.data.regs := by rw [hms2]; exact hpin1
  let fw2 := fw1.set 1 (BitVec.ofNat 64 ctx.inBs.length)
  have hmem2 : WpMemInv ctx st0.mem fw2 (ctx.m.maxDepth + 1) [] ms2.data.dmem := by
    rw [hms2]; dsimp only; rw [hpin1.r15, hpin1.rsi]; exact hst1
  clear hms2
  -- 98: MOV [r15 + 16], rsi (4 B -> 102)
  obtain ⟨⟨z2, hz2⟩, hst2⟩ := wpMemInv_store_frame (idx := 2)
    (BitVec.ofNat 64 ctx.inBs.length) hmem2 (by simp [fw2, fw1]; exact hslotLt 2 (by decide))
  have hs98 := wp_step_store64 hctx (atWpEntryAbi87 ctx.m rfl) hpc2 (by rw [hpin2.r15]; exact hz2)
  rw [show jitInstrBytes (iStore64 .r15 .rsi 16) = 4 from rfl] at hs98
  refine wp_ev_step1_bind hs98 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat 102 := by rw [hms3]
  have hpin3 : WpEntryPinned ctx ms3.data.regs := by rw [hms3]; exact hpin2
  let fw3 := fw2.set 2 (BitVec.ofNat 64 ctx.inBs.length)
  have hmem3 : WpMemInv ctx st0.mem fw3 (ctx.m.maxDepth + 1) [] ms3.data.dmem := by
    rw [hms3]; dsimp only; rw [hpin2.r15, hpin2.rsi]; exact hst2
  clear hms3
  -- 102: MOV eax, m.outLen % u32Mod (5 B -> 107)
  have hs102 := wp_step_movImm32 hctx (atWpEntry102 ctx.m) hpc3
  rw [jitInstrBytes_iMovImm32_rax] at hs102
  refine wp_ev_step1_bind hs102 fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat 107 := by rw [hms4]
  have hrax4 : ms4.data.regs.get64 .rax = BitVec.ofNat 64 ctx.m.outLen := by
    rw [hms4]; dsimp only; rw [reg64_get_set_eq, Nat.mod_mod, Nat.mod_eq_of_lt houtLt32]
  have hpin4 : WpEntryPinned ctx ms4.data.regs := by
    rw [hms4]; dsimp only; exact hpin3.set_copy (by simp)
  have hmem4 : WpMemInv ctx st0.mem fw3 (ctx.m.maxDepth + 1) [] ms4.data.dmem := by
    rw [hms4]; exact hmem3
  clear hms4
  -- 107: MOV [r15 + 24], rax (4 B -> 111)
  obtain ⟨⟨z3, hz3⟩, hst3⟩ := wpMemInv_store_frame (idx := 3)
    (BitVec.ofNat 64 ctx.m.outLen) hmem4 (by simp [fw3, fw2, fw1]; exact hslotLt 3 (by decide))
  have hs107 := wp_step_store64 hctx (atWpEntryAbi107 ctx.m rfl) hpc4 (by rw [hpin4.r15]; exact hz3)
  rw [show jitInstrBytes (iStore64 .r15 .rax 24) = 4 from rfl] at hs107
  refine wp_ev_step1_bind hs107 fun ms5 hms5 => ?_
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat 111 := by rw [hms5]
  have hrax5 : ms5.data.regs.get64 .rax = BitVec.ofNat 64 ctx.m.outLen := by rw [hms5]; exact hrax4
  have hpin5 : WpEntryPinned ctx ms5.data.regs := by rw [hms5]; exact hpin4
  let fw4 := fw3.set 3 (BitVec.ofNat 64 ctx.m.outLen)
  have hmem5 : WpMemInv ctx st0.mem fw4 (ctx.m.maxDepth + 1) [] ms5.data.dmem := by
    rw [hms5]; dsimp only; rw [hpin4.r15, hrax4]; exact hst3
  clear hms5
  -- 111: ADD rax, rsi (3 B -> 114)
  have hs111 := wp_step_addReg64 hctx (atWpEntryAbi107 ctx.m rfl) hpc5
  rw [show jitInstrBytes (iAddReg64 .rax .rsi) = 3 from rfl] at hs111
  refine wp_ev_step1_flags_bind hs111 fun ms6 _ hms6 => ?_
  have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat 114 := by rw [hms6]
  have hrax6 : ms6.data.regs.get64 .rax = BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen) := by
    rw [hms6]; dsimp only
    rw [reg64_get_set_eq, hrax5, hpin5.rsi, ← BitVec.ofNat_add, Nat.add_comm]
  have hpin6 : WpEntryPinned ctx ms6.data.regs := by
    rw [hms6]; dsimp only; exact hpin5.set_copy (by simp)
  have hmem6 : WpMemInv ctx st0.mem fw4 (ctx.m.maxDepth + 1) [] ms6.data.dmem := by
    rw [hms6]; exact hmem5
  clear hms6
  -- 114: MOV [r15 + 32], rax (4 B -> 118)
  obtain ⟨⟨z4, hz4⟩, hst4⟩ := wpMemInv_store_frame (idx := 4)
    (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen)) hmem6
    (by simp [fw4, fw3, fw2, fw1]; exact hslotLt 4 (by decide))
  have hs114 := wp_step_store64 hctx (atWpEntryAbi107 ctx.m rfl) hpc6 (by rw [hpin6.r15]; exact hz4)
  rw [show jitInstrBytes (iStore64 .r15 .rax 32) = 4 from rfl] at hs114
  refine wp_ev_step1_bind hs114 fun ms7 hms7 => ?_
  have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat 118 := by rw [hms7]
  have hrax7 : ms7.data.regs.get64 .rax = BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen) := by
    rw [hms7]; exact hrax6
  have hpin7 : WpEntryPinned ctx ms7.data.regs := by rw [hms7]; exact hpin6
  let fw5 := fw4.set 4 (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen))
  have hmem7 : WpMemInv ctx st0.mem fw5 (ctx.m.maxDepth + 1) [] ms7.data.dmem := by
    rw [hms7]; dsimp only; rw [hpin6.r15, hrax6]; exact hst4
  clear hms7
  -- 118: MOV rdx, r9 (3 B -> 121)
  have hs118 := wp_step_movReg64 hctx (atWpEntryAbi107 ctx.m rfl) hpc7
  rw [show jitInstrBytes (iMovReg64 .rdx .r9) = 3 from rfl] at hs118
  refine wp_ev_step1_bind hs118 fun ms8 hms8 => ?_
  have hpc8 : ms8.pc = ctx.baseAddr + Int64.ofNat 121 := by rw [hms8]
  have hrax8 : ms8.data.regs.get64 .rax = BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen) := by
    rw [hms8]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax7]
  have hrdx8 : ms8.data.regs.get64 .rdx = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hms8]; dsimp only; rw [reg64_get_set_eq, hpin7.r9]
  have hpin8 : WpEntryPinned ctx ms8.data.regs := by
    rw [hms8]; dsimp only; exact hpin7.set_copy (by simp)
  have hmem8 : WpMemInv ctx st0.mem fw5 (ctx.m.maxDepth + 1) [] ms8.data.dmem := by
    rw [hms8]; exact hmem7
  clear hms8
  -- 121: SUB rdx, rax (3 B -> 124)
  have hs121 := wp_step_subReg64 hctx (atWpEntryAbi107 ctx.m rfl) hpc8
  rw [show jitInstrBytes (iSubReg64 .rdx .rax) = 3 from rfl] at hs121
  refine wp_ev_step1_bind hs121 fun ms9 hms9 => ?_
  have hpc9 : ms9.pc = ctx.baseAddr + Int64.ofNat 124 := by rw [hms9]
  have hrdx9 : ms9.data.regs.get64 .rdx = BitVec.ofNat 64 scrLen := by
    rw [hms9]; dsimp only; rw [reg64_get_set_eq, hrdx8, hrax8]
    rw [harenaEq, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have hpin9 : WpEntryPinned ctx ms9.data.regs := by
    rw [hms9]; dsimp only; exact hpin8.set_copy (by simp)
  have hmem9 : WpMemInv ctx st0.mem fw5 (ctx.m.maxDepth + 1) [] ms9.data.dmem := by
    rw [hms9]; exact hmem8
  clear hms9
  -- 124: MOV [r15 + 40], rdx (4 B -> 128)
  obtain ⟨⟨z5, hz5⟩, hst5⟩ := wpMemInv_store_frame (idx := 5) (BitVec.ofNat 64 scrLen) hmem9
    (by simp [fw5, fw4, fw3, fw2, fw1]; exact hslotLt 5 (by decide))
  have hs124 := wp_step_store64 hctx (atWpEntryAbi107 ctx.m rfl) hpc9 (by rw [hpin9.r15]; exact hz5)
  rw [show jitInstrBytes (iStore64 .r15 .rdx 40) = 4 from rfl] at hs124
  refine wp_ev_step1_bind hs124 fun ms10 hms10 => ?_
  have hpc10 : ms10.pc = ctx.baseAddr + Int64.ofNat 128 := by rw [hms10]
  have hpin10 : WpEntryPinned ctx ms10.data.regs := by rw [hms10]; exact hpin9
  let fw6 := fw5.set 5 (BitVec.ofNat 64 scrLen)
  have hmem10 : WpMemInv ctx st0.mem fw6 (ctx.m.maxDepth + 1) [] ms10.data.dmem := by
    rw [hms10]; dsimp only; rw [hpin9.r15, hrdx9]; exact hst5
  clear hms10
  -- 128: CALL wpEntryStubBytes (pushes wpOkOff = 133, jumps to wpFnStartOff ctx.m 0)
  let raOk := (ctx.baseAddr + Int64.ofNat wpOkOff).toBitVec
  obtain ⟨⟨zPush, hzPush⟩, hmemPushed⟩ := wpMemInv_push_ra hctx raOk (by simp) hmem10
  have hrspSub : ms10.data.regs.get64 .rsp - 8#64 =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (0 + 1)) := by
    rw [hpin10.rsp]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (ctx.sEntry.regs.get64 .rsp).isLt; dsimp only [wpSavedRegsBytes, Width.bits]; omega
  have hs128 := wp_step_callRel hctx (atWpEntryAbi107 ctx.m rfl) hpc10
    (by rw [hrspSub]; exact hzPush)
  refine wp_ev_step1_bind hs128 fun ms11 hms11 => ?_
  have ⟨_, _, fn0', rest', hfs', hna0, hnr0, _⟩ := headerOk_bounds hctx.hdr_ok
  rw [hfs] at hfs'; cases hfs'
  have hfn0Get : getFn? ctx.m.fns st0.fnIdx = some fn0 := by rw [hfn0Idx, hfs]; rfl
  have hfn0Start : wpFnStartOff ctx.m st0.fnIdx = wpEntryStubBytes := by
    rw [hfn0Idx]; exact wpFnStartOff_zero ctx.m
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
    dsimp only [jitWpFrameWords, JitCommon.jitFrameWords, abiNumArgs] at hr ⊢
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
  have hcs0 : WpCallStackRel ctx.m ctx.baseAddr fw6 st0.frames st0.frames.length [raOk] := by
    rw [hfr0]; exact .nil
  have hmem11 : WpMemInv ctx st0.mem fw6 st0.remDepth [raOk] ms11.data.dmem := by
    rw [hms11, hdep0]; dsimp only; rw [hrspSub]; exact hmemPushed
  exact sim_wpFnPrologue hctx hfn0Get hpc0 hregsTake hregsLen hmemLen0
    (by rw [hfr0, hdep0]; simp) (by simp [fw6, fw5, fw4, fw3, fw2, fw1, hfwLen]) hargs hcs0
    (by rw [hms11, hfn0Start])
    (by rw [hms11]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin10.rbx])
    (by rw [hms11, hfr0]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin10.r15]; simp)
    (by rw [hms11, hfr0]; dsimp only; rw [reg64_get_set_eq, hrspSub]; rfl)
    (by rw [hms11]; exact wpUntouched_set64 hpin10.untouched (by simp))
    hmem11

/-- Simulate the complete Mode-V entry stub (`0..132`) plus `fn0` prologue into `WpStateInv`. -/
private theorem sim_wp_entry {ctx : WpCtx} (hctx : WpCtxOk ctx) {scrLen : Nat}
    {st0 : ExecState} {fn0 : FlatFn0} {rest : List FlatFn0}
    {sw0 : List (BitVec 64)} {buf0 : List UInt8} {fw0 : List (BitVec 64)}
    (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen)
    (hfs : ctx.m.fns = fn0 :: rest)
    (hfn0Idx : st0.fnIdx = 0) (hpc0 : st0.pc = 0) (hfr0 : st0.frames = [])
    (hdep0 : st0.remDepth = ctx.m.maxDepth)
    (hregs0 : st0.regs =
      [0, ctx.inBs.length, ctx.inBs.length, ctx.m.outLen, ctx.inBs.length + ctx.m.outLen, scrLen] ++
      List.replicate (fn0.numRegs - abiNumArgs) 0)
    (hmemBytes0 : JitX64.memToBytes st0.mem = ctx.inBs ++ List.replicate (ctx.m.outLen + scrLen) 0)
    (hmemLen0 : st0.mem.length = ctx.arenaLen)
    (hswLen : sw0.length = 2) (hbufLen : buf0.length = ctx.arenaLen)
    (hfwLen : fw0.length = jitWpFrameBufWords ctx.m.maxDepth)
    (ha0 : ctx.sEntry.regs.get64 .rdi = ctx.inPtr)
    (ha1 : ctx.sEntry.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length)
    (ha2 : ctx.sEntry.regs.get64 .rdx = ctx.arenaBase)
    (ha3 : ctx.sEntry.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen)
    (ha4 : ctx.sEntry.regs.get64 .r8 = ctx.frameBase)
    (hmem0 :
      let sp0 := ctx.sEntry.regs.get64 .rsp
      (Eq (ctx.inBs.At ctx.inPtr) ⋆
        Eq (buf0.At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw0 ⋆
        region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * (ctx.m.maxDepth + 1)) ⋆
        array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) sw0 ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆
        ctx.frameR) ctx.sEntry.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (WpStateInv ctx st0)
      ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
  refine wp_ev_trans (sim_wp_entry_pushes hctx hswLen hmem0) fun ms3 ⟨hpc3, hregs3, hcm3⟩ => ?_
  refine wp_ev_trans (sim_wp_entry_pin hctx hpc3 hregs3 ha0 ha1 ha2 ha3 ha4 hcm3)
    fun ms18 ⟨hpc18, hrdi18, hrdx18, hrcx18, hpin18, hcm18⟩ => ?_
  have hevCopy := sim_wp_copy_input hctx harenaEq ctx.inBs.length 0 buf0 ms18
    (by omega) hbufLen (fun _ h => by omega) hpc18 hrdi18 hrdx18 hrcx18 hpin18 hcm18
  refine wp_ev_trans hevCopy fun ms51 ⟨buf', hbuf'Len, hpre', hpc51, hrdx51, hpin51, hcm51⟩ => ?_
  -- 51: MOV rcx, r9 (3 B -> 54)
  have hs51 := wp_step_movReg64 hctx (atWpEntryZero51 ctx.m rfl) hpc51
  rw [show jitInstrBytes (iMovReg64 .rcx .r9) = 3 from rfl] at hs51
  refine wp_ev_step1_bind hs51 fun ms54 hms54 => ?_
  have hpc54 : ms54.pc = ctx.baseAddr + Int64.ofNat 54 := by rw [hms54]
  have hrdx54 : ms54.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 ctx.inBs.length := by
    rw [hms54]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx51]
  have hrcx54 : ms54.data.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hms54]; dsimp only; rw [reg64_get_set_eq, hpin51.r9]
  have hpin54 : WpEntryPinned ctx ms54.data.regs := by
    rw [hms54]; dsimp only; exact hpin51.set_copy (by simp)
  have hcm54 : WpCopyMemInv ctx buf' fw0 ms54.data.dmem := by rw [hms54]; exact hcm51
  clear hms54
  -- 54: SUB rcx, rsi (3 B -> 57)
  have hs54 := wp_step_subReg64 hctx (atWpEntryZero51 ctx.m rfl) hpc54
  rw [show jitInstrBytes (iSubReg64 .rcx .rsi) = 3 from rfl] at hs54
  refine wp_ev_step1_bind hs54 fun ms57 hms57 => ?_
  have hpc57 : ms57.pc = ctx.baseAddr + Int64.ofNat 57 := by rw [hms57]
  have hrdx57 : ms57.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 ctx.inBs.length := by
    rw [hms57]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx54]
  have hrcx57 : ms57.data.regs.get64 .rcx = BitVec.ofNat 64 (ctx.m.outLen + scrLen) := by
    rw [hms57]; dsimp only; rw [reg64_get_set_eq, hrcx54, hpin54.rsi, harenaEq, Nat.add_assoc,
      BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have hpin57 : WpEntryPinned ctx ms57.data.regs := by
    rw [hms57]; dsimp only; exact hpin54.set_copy (by simp)
  have hcm57 : WpCopyMemInv ctx buf' fw0 ms57.data.dmem := by rw [hms57]; exact hcm54
  clear hms57
  -- 57: MOV eax, 0 (5 B -> 62 = wpZeroLoopOff)
  have hs57 := wp_step_movImm32 hctx (atWpEntryZero51 ctx.m rfl) hpc57
  rw [jitInstrBytes_iMovImm32_rax] at hs57
  refine wp_ev_step1_bind hs57 fun ms62 hms62 => ?_
  have hpc62 : ms62.pc = ctx.baseAddr + Int64.ofNat wpZeroLoopOff := by rw [hms62]
  have hrdx62 : ms62.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 ctx.inBs.length := by
    rw [hms62]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx57]
  have hrcx62 : ms62.data.regs.get64 .rcx = BitVec.ofNat 64 (ctx.m.outLen + scrLen) := by
    rw [hms62]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx57]
  have hrax62 : ms62.data.regs.get64 .rax = 0#64 := by
    rw [hms62]; dsimp only; rw [reg64_get_set_eq]; rfl
  have hpin62 : WpEntryPinned ctx ms62.data.regs := by
    rw [hms62]; dsimp only; exact hpin57.set_copy (by simp)
  have hcm62 : WpCopyMemInv ctx buf' fw0 ms62.data.dmem := by rw [hms62]; exact hcm57
  clear hms62
  have hevZero := sim_wp_zero_tail hctx harenaEq (ctx.m.outLen + scrLen) ctx.inBs.length buf' ms62
    (by omega) (Nat.le_refl _) hbuf'Len hpre' (fun _ h1 h2 => by omega)
    hpc62 hrdx62 hrcx62 hrax62 hpin62 hcm62
  refine wp_ev_trans hevZero fun ms87 ⟨hpc87, hpin87, hcm87⟩ => ?_
  have hmem87 : WpMemInv ctx st0.mem fw0 (ctx.m.maxDepth + 1) [] ms87.data.dmem := by
    unfold WpMemInv; dsimp only; rw [wpMemToBytes_eq, hmemBytes0, array64_nil]
    unfold WpCopyMemInv at hcm87; dsimp only at hcm87; sep_ac hcm87
  exact sim_wp_init_abi_and_call hctx harenaEq hfs hfn0Idx hpc0 hfr0 hdep0 hregs0 hmemLen0
    hfwLen hpc87 hpin87 hmem87

/-! ## 5. Top-Level Direct Mode-V `Amd64.Native.byteSem` Specification -/

private theorem jitWpAbi_scratchWellFormed (inLen outLen scrLen maxDepth : Nat) :
    (jitWpAbi inLen outLen scrLen maxDepth).scratchWellFormed = true := by
  unfold NativeAbi.scratchWellFormed NativeAbi.outsWellFormed jitWpAbi NativeAbi.ofArgs
  simp

/-- **Main Mode-V x86-64 Theorem (`<= std3`, zero SFI, zero fuel, zero `ImageCheck`):**
For ANY `FlatMod0` compiled directly via `jitWpCompileMod m = .ok img` and ANY `ModCallSpec`
witness `hwp`, executing the raw zero-SFI x86-64 machine bytes under host-free
`Amd64.Native.byteSem` terminates cleanly and satisfies `JitWpPost m inBs scrLen Q`! -/
theorem jitWpCompileMod_spec_wp {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {Q : Nat × Nat → Prop} {img : CodeImage}
    (hcomp : jitWpCompileMod m = .ok img)
    (hwp : ModCallSpec m (JitCommon.encodeBytesU8 inBs) scrLen Q) :
    img.Spec byteSem (jitWpDom m inBs scrLen) jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth)
      (fun _ obs => JitWpPost m inBs scrLen Q obs) := by
  obtain ⟨hh, hcode⟩ := jitWpCompileMod_codeOk hcomp
  have hsz63 : img.text.size < 2 ^ 63 := by
    have h1 := hcode.2.2.1; have h2 := hcode.2.2.2.1
    dsimp only [wpMaxBytes, jitMaxBytes] at h2; omega
  have h0lt : 0 < img.text.size := by
    have h1 := hcode.2.2.1
    rw [h1]; unfold wpTotalX64Bytes; dsimp only [wpEntryStubBytes]; omega
  have hmd := (headerOk_bounds hh).2.1
  have hboundLe : wpStackBound m.maxDepth ≤ maxNativeStack := by
    unfold wpStackBound
    dsimp only [wpSavedRegsBytes, maxAllowedDepth, maxNativeStack] at hmd ⊢; omega
  refine ⟨⟨hcode.1, ⟨0, hcode.2.1, h0lt⟩, jitWpAbi_scratchWellFormed _ _ _ _⟩, ?_, ?_⟩
  · intro ins hdom
    simp only [jitWpDom, Bool.and_eq_true] at hdom
    exact NativeAbi.wellFormed_of_guardDom hdom.1
  · refine ⟨hsz63, wpStackBound m.maxDepth, hboundLe, by decide, ?_, ?_⟩
    · intro ins hdom
      simp only [jitWpDom, Bool.and_eq_true] at hdom
      exact conformingCall_of_dom x64Machine hsz63 ⟨0, hcode.2.1, h0lt⟩ (Nat.le_refl _) hdom.1
    · intro baseAddr hfit off hoff _ ins hdom inBufs scrBufs s ra R0 hconf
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
            have h1 : sizedBytesLen? (JitCommon.encodeBytesU8 inBs) = some inBs.length := by
              rw [JitCommon.encodeBytesU8_eq_native]
              refine sizedBytesLen?_iff_native.mpr
                ⟨?_, LeanQbe.T.Native.isEncodedBytes_encodeBytes inBs, ?_⟩
              · have hi := (sizedBytesLen?_iff_native.mp hsz).2.2
                have hlen := (sizedBytesLen?_iff_native.mp hsz).1
                have h3 :
                    (LeanQbe.T.Native.decodeBytes (JitCommon.encodeBytesU8 inBs)).length =
                      inLen := by
                  rw [LeanQbe.T.Native.decodeBytes_length, hi]
                rw [JitCommon.encodeBytesU8_eq_native, LeanQbe.T.Native.decodeBytes_encodeBytes]
                  at h3
                omega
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
            { hdr_ok := hh, code_ok := hcode, base_fit := hfit,
              sp_align := hconf.stack_pre,
              arena_le := by dsimp only [ctx]; omega,
              in_le := by dsimp only [ctx]; omega,
              in_out_le := by dsimp only [ctx]; omega,
              arena_nowrap := hnoWrapArena, frame_nowrap := hnoWrapFrame }
          have hargs := hconf.args_in
          have ha0 : s.regs.get64 .rdi = inPtr := by
            have h := hargs 0 (by simp [jitWpAbi, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitWpAbi, NativeAbi.ofArgs, evalNativeArg,
              List.getD] using h
          have ha1 : s.regs.get64 .rsi = BitVec.ofNat 64 inBs.length := by
            have h := hargs 1 (by simp [jitWpAbi, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitWpAbi, NativeAbi.ofArgs, evalNativeArg,
              List.getD] using h
          have ha2 : s.regs.get64 .rdx = arenaBase := by
            have h := hargs 2 (by simp [jitWpAbi, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitWpAbi, NativeAbi.ofArgs, evalNativeArg,
              List.getD] using h
          have ha3 : s.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen := by
            have h := hargs 3 (by simp [jitWpAbi, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitWpAbi, NativeAbi.ofArgs, evalNativeArg, List.getD,
              hscr0Eq, ctx] using h
          have ha4 : s.regs.get64 .r8 = frameBase := by
            have h := hargs 4 (by simp [jitWpAbi, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitWpAbi, NativeAbi.ofArgs, evalNativeArg,
              List.getD] using h
          -- Unpack initial conforming-call memory into free stack headroom, `sw0`, and `fw0`
          have hmemSep := hconf.mem_sep
          dsimp only [x64Machine, x64BenchAbi, arenaMem] at hmemSep
          rw [sep_emp] at hmemSep
          let sp0 := s.regs.get64 .rsp
          dsimp only [maxAllowedDepth] at hmd
          have hbSplit : wpStackBound m.maxDepth = 8 * (m.maxDepth + 1) + wpSavedRegsBytes := by
            unfold wpStackBound wpSavedRegsBytes; omega
          have hbdSplit : 8 * (m.maxDepth + 1) + wpSavedRegsBytes ≤ 2 ^ 64 := by
            dsimp only [wpSavedRegsBytes]; omega
          have haddrSaved : sp0 - BitVec.ofNat 64 (wpStackBound m.maxDepth) +
              BitVec.ofNat 64 (8 * (m.maxDepth + 1)) = sp0 - BitVec.ofNat 64 wpSavedRegsBytes := by
            have hle : 8 * (m.maxDepth + 1) ≤ wpStackBound m.maxDepth := by omega
            rw [wp_bv64_sub_add_const sp0 hle]; congr 2; omega
          have hstkSplit :
              (region (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) 16 ⋆
                (region (sp0 - BitVec.ofNat 64 (wpStackBound m.maxDepth)) (8 * (m.maxDepth + 1)) ⋆
                  cell64 sp0 ra.toBitVec ⋆ Eq (inBs.At inPtr) ⋆ Eq (scr0.At arenaBase) ⋆
                  Eq (scr1.At frameBase) ⋆ (arenaMem inRest ⋆ R0))) s.dmem := by
            have hreg1 :
                (region (sp0 - BitVec.ofNat 64 (wpStackBound m.maxDepth))
                    (8 * (m.maxDepth + 1) + wpSavedRegsBytes) ⋆
                  (cell64 sp0 ra.toBitVec ⋆ Eq (inBs.At inPtr) ⋆ Eq (scr0.At arenaBase) ⋆
                    Eq (scr1.At frameBase) ⋆ (arenaMem inRest ⋆ R0))) s.dmem := by
              rw [← hbSplit]; dsimp only [sp0]; sep_ac hmemSep
            have hreg2 := sep_mono (fun _ =>
              region_split_add (sp0 - BitVec.ofNat 64 (wpStackBound m.maxDepth)) hbdSplit) hreg1
            rw [haddrSaved] at hreg2
            dsimp only [wpSavedRegsBytes] at hreg2 ⊢
            sep_ac hreg2
          obtain ⟨mStk, mRest, hu, hd, hmStk, hmRest⟩ := sep_iff.mp hstkSplit
          obtain ⟨sw0, hswLen, hswArr⟩ := region_16_to_array64 _ hmStk
          have hmemArr : (array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) sw0 ⋆
              (region (sp0 - BitVec.ofNat 64 (wpStackBound m.maxDepth)) (8 * (m.maxDepth + 1)) ⋆
                cell64 sp0 ra.toBitVec ⋆ Eq (inBs.At inPtr) ⋆ Eq (scr0.At arenaBase) ⋆
                Eq (scr1.At frameBase) ⋆ (arenaMem inRest ⋆ R0))) s.dmem :=
            sep_iff.mpr ⟨mStk, mRest, hu, hd, hswArr, hmRest⟩
          have hfwBytesLt : 8 * jitWpFrameBufWords m.maxDepth ≤ 2 ^ 64 := by
            unfold jitWpFrameBufWords
            dsimp only [jitWpFrameWords, JitCommon.jitFrameWords]; omega
          let fw0 := List.replicate (jitWpFrameBufWords m.maxDepth) 0#64
          have hscr1Arr : Eq (scr1.At frameBase) = array64 frameBase fw0 := by
            rw [hscr1Eq]; exact replicate_zero_eq_array64 frameBase _ hfwBytesLt
          rw [hscr1Arr] at hmemArr
          have hmem0 :
              (Eq (ctx.inBs.At ctx.inPtr) ⋆
                Eq (scr0.At ctx.arenaBase) ⋆
                array64 ctx.frameBase fw0 ⋆
                region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth))
                  (8 * (ctx.m.maxDepth + 1)) ⋆
                array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) sw0 ⋆
                cell64 sp0 ctx.ra.toBitVec ⋆
                ctx.frameR) ctx.sEntry.dmem := by
            dsimp only [ctx, sp0]; sep_ac hmemArr
          -- Unpack `initState` fields
          obtain ⟨_, _, fn0, rest, hfs, _, _, _⟩ := headerOk_bounds hh
          have hst0Fields : st0.fnIdx = 0 ∧ st0.pc = 0 ∧ st0.frames = [] ∧
              st0.remDepth = m.maxDepth ∧
              st0.regs = [0, inBs.length, inBs.length, m.outLen, inBs.length + m.outLen, scrLen] ++
                List.replicate (fn0.numRegs - abiNumArgs) 0 ∧
              JitX64.memToBytes st0.mem = inBs ++ List.replicate (m.outLen + scrLen) 0 ∧
              st0.mem.length = ctx.arenaLen := by
            unfold initState at hinit
            rw [hh, hfs, hsz] at hinit; dsimp only at hinit
            have hc : (Nat.ble inLen maxBufLen &&
                Nat.ble (inLen + m.outLen + scrLen) maxArenaLen) = true := by
              simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨hiLe, harenaLe⟩
            rw [hc] at hinit; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hinit
            obtain ⟨hstEq, _⟩ := hinit
            have hdecEq : decodeBytesNatAux (JitCommon.encodeBytesU8 inBs) inLen =
                JitCommon.bytesToNats inBs := by
              rw [← hinLen]
              have hlen28 : inBs.length < 2 ^ 28 := by dsimp only [maxBufLen] at hiLe; omega
              have hbytes : ∀ x ∈ inBs.map UInt8.toNat, x < 256 := by
                intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact b.toFin.isLt
              have hdec := decodeBytesNat?_encodeBytesNat (bs := inBs.map UInt8.toNat) hbytes
                (by simpa using hlen28)
              have hsz' : sizedBytesLen? (JitCommon.encodeBytesU8 inBs) = some inBs.length := by
                simpa [JitCommon.encodeBytesU8, JitCommon.bytesToNats] using
                  sizedBytesLen?_encodeBytesNat (bs := inBs.map UInt8.toNat)
                    (by simpa using hlen28)
              unfold decodeBytesNat? at hdec
              rw [show encodeBytesNat (inBs.map UInt8.toNat) = JitCommon.encodeBytesU8 inBs
                from rfl, hsz'] at hdec
              exact Option.some.inj hdec
            rw [← hstEq, ← hinLen]
            refine ⟨rfl, rfl, rfl, rfl, rfl, ?_,
              by rw [hinLen, hdecEq]; simp [JitCommon.bytesToNats, ctx]; omega⟩
            exact memToBytes_init (by dsimp only [maxBufLen] at hiLe; omega)
          have hevEntry := sim_wp_entry hctx rfl hfs hst0Fields.1 hst0Fields.2.1 hst0Fields.2.2.1
            hst0Fields.2.2.2.1 hst0Fields.2.2.2.2.1 hst0Fields.2.2.2.2.2.1 hst0Fields.2.2.2.2.2.2
            hswLen (by rw [hscr0Eq, List.length_replicate]) List.length_replicate
            ha0 ha1 ha2 ha3 ha4 hmem0
          refine wp_ev_trans hevEntry fun ms0 hinv0 => ?_
          have hevWp := sim_wp hctx hwp0 ms0 hinv0
          refine wp_ev_trans hevWp fun msOk ⟨rc, mem', hq', hok⟩ => ?_
          rw [← hinLen] at hq'
          exact sim_wp_epilogue hctx rfl rfl hq' hok
        · simp at hscr2

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
