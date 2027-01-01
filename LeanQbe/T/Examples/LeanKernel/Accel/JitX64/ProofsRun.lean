/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.ProofsOp
import LeanQbe.T.Logic.MemLemmas

/-!
# Full-Run Refinement, Entry/Epilogue Simulation, & `byteSem` `CodeImage.Spec` (`JitX64.ProofsRun`)

Composes:
1. `sim_runStepsUnchecked`: total 3-way multi-step `byteStep1` induction over
   `SfiWrap.runStepsUnchecked` (`.ok` -> `JitAtOk`, `.stuck` -> `JitAtTrap`, `.outOfFuel` ->
   `JitAtOof`, zero `≠ .outOfFuel` loophole).
2. `sim_ok_epilogue` (`157..174`), `sim_trap_epilogue` (`175..200`), and `sim_oof_epilogue`
   (`201..226`): status store (`0`/`1`/`2`), native stack unwind on trap/OOF, SysV callee-saved
   restore (`R15..RBX`), hardware `RET` to `ra`, and `ReturnPost` assembly (`ArenaReadsOuts` +
   `JitExecRel3`).
3. `sim_entry_pushes` (`0..9`), `sim_entry_pin` (`10..41`, storing runtime `fuel` from `R9` into
   `[R14+8]`), `sim_copy_input` (`42..74`), `sim_zero_tail` (`75..110`, dirty-arena tail zeroing),
   and `sim_init_abi_and_call` (`111..156` + `sim_fnPrologue`).
4. Top-level closed `Amd64.Native.byteSem` specification `jitCompileMod_spec_fuel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open Kraken.X64

public section

/-! ## 1. Entry-Stub Byte-Offset Lookup & `Eventually` / `runStepsUnchecked` Simulation -/

private def findAtByteOff : List JitInstr → Nat → Nat → Option JitInstr
  | [], _, _ => none
  | x :: rest, cur, target =>
    if cur == target then some x else findAtByteOff rest (cur + jitInstrBytes x) target

private theorem atByteOff_of_find : ∀ (xs : List JitInstr) (cur target : Nat) (ji : JitInstr),
    findAtByteOff xs cur target = some ji → AtByteOff xs cur target ji
  | [], _, _, _, h => by cases h
  | x :: rest, cur, target, ji, h => by
    unfold findAtByteOff at h
    by_cases heq : cur = target
    · simp only [heq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact Or.inl ⟨heq, h⟩
    · have hbf : (cur == target) = false := beq_false_of_ne heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr (atByteOff_of_find rest _ target ji h)

private def entryPre0 : List JitInstr :=
  [ iPush .rbx, iPush .rbp, iPush .r12, iPush .r13, iPush .r14, iPush .r15
  , iMovReg64 .rbx .rdx, iMovReg64 .rbp .rcx, iMovReg64 .r14 .r8
  , iStore64 .r14 .r9 8
  , iLeaOff64 .r15 .r14 jitFrameHdrBytes ]

private def entryCopy33 : List JitInstr :=
  [ iMovReg64 .r13 .rsp, iMovReg64 .rdx .rbx, iMovReg64 .rcx .rsi
  , iCmpImm0 .rcx, iJccRel .z jitZeroSetupOff, iLoad8Z .rax .rdi 0, iStore8 .rdx .rax 0
  , iAddImm64 .rdi 1, iAddImm64 .rdx 1, iSubImm64 .rcx 1, iJmpRel 70 jitCopyLoopOff
  , iMovReg64 .rcx .rbp, iSubReg64 .rcx .rsi, iMovImm32 .rax 0
  , iCmpImm0 .rcx, iJccRel .z jitAbiInitOff
  , iStore8 .rdx .rax 0, iAddImm64 .rdx 1, iSubImm64 .rcx 1, iJmpRel 106 jitZeroLoopOff
  , iStoreImm64 .r15 0 0, iStore64 .r15 .rsi 8, iStore64 .r15 .rsi 16 ]

private def entryAbi131 : List JitInstr :=
  [ iStore64 .r15 .rax 24, iAddReg64 .rax .rsi, iStore64 .r15 .rax 32
  , iMovReg64 .rdx .rbp, iSubReg64 .rdx .rax, iStore64 .r15 .rdx 40
  , iCallRel 152 jitEntryStubBytes ]

private def entryOk157 : List JitInstr :=
  [ iStoreImm64 .r14 0 0
  , iPop .r15, iPop .r14, iPop .r13, iPop .r12, iPop .rbp, iPop .rbx, iRet ]

private def entryTrap175 : List JitInstr :=
  [ iStoreImm64 .r14 0 1, iMovImm32 .rax 0, iMovReg64 .rsp .r13
  , iPop .r15, iPop .r14, iPop .r13, iPop .r12, iPop .rbp, iPop .rbx, iRet ]

private def entryOof201 : List JitInstr :=
  [ iStoreImm64 .r14 0 2, iMovImm32 .rax 0, iMovReg64 .rsp .r13
  , iPop .r15, iPop .r14, iPop .r13, iPop .r12, iPop .rbp, iPop .rbx, iRet ]

private theorem lowerEntryStub_split (m : FlatMod0) :
    lowerEntryStub m =
      entryPre0 ++ [iMovImm32 .r12 (m.maxDepth % u32Mod)] ++
        entryCopy33 ++ [iMovImm32 .rax (m.outLen % u32Mod)] ++
        entryAbi131 ++ entryOk157 ++ entryTrap175 ++ entryOof201 := rfl

private theorem listBytes_entryPre0 : listBytes entryPre0 = 27 := rfl
private theorem listBytes_entryCopy33 : listBytes entryCopy33 = 93 := rfl
private theorem listBytes_entryAbi131 : listBytes entryAbi131 = 26 := rfl
private theorem listBytes_entryOk157 : listBytes entryOk157 = 18 := rfl
private theorem listBytes_entryTrap175 : listBytes entryTrap175 = 26 := rfl

private theorem atEntryPre0 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : findAtByteOff entryPre0 0 off = some ji) : AtByteOff (lowerMod m) 0 off ji := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  exact atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
      (atByteOff_append_left _ _ (atByteOff_of_find _ _ _ _ h)))))))

private theorem atEntry27 (m : FlatMod0) :
    AtByteOff (lowerMod m) 0 27 (iMovImm32 .r12 (m.maxDepth % u32Mod)) := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
      (atByteOff_append_right _ _ ?_))))))
  rw [Nat.zero_add, listBytes_entryPre0]
  exact atByteOff_head

private theorem atEntryCopy33 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : findAtByteOff entryCopy33 33 off = some ji) : AtByteOff (lowerMod m) 0 off ji := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_right _ _ ?_)))))
  rw [Nat.zero_add, listBytes_append, listBytes_entryPre0, listBytes, listBytes,
    jitInstrBytes_iMovImm32_r12]
  exact atByteOff_of_find _ _ _ _ h

private theorem atEntry126 (m : FlatMod0) :
    AtByteOff (lowerMod m) 0 126 (iMovImm32 .rax (m.outLen % u32Mod)) := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_left _ _ (atByteOff_append_right _ _ ?_))))
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_entryPre0, listBytes, listBytes,
    jitInstrBytes_iMovImm32_r12, listBytes_entryCopy33]
  exact atByteOff_head

private theorem atEntryAbi131 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : findAtByteOff entryAbi131 131 off = some ji) : AtByteOff (lowerMod m) 0 off ji := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_right _ _ ?_)))
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_append, listBytes_entryPre0,
    listBytes, listBytes, listBytes, listBytes, jitInstrBytes_iMovImm32_r12,
    listBytes_entryCopy33, jitInstrBytes_iMovImm32_rax]
  exact atByteOff_of_find _ _ _ _ h

private theorem atEntryOk157 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : findAtByteOff entryOk157 157 off = some ji) : AtByteOff (lowerMod m) 0 off ji := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_right _ _ ?_))
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_append, listBytes_append,
    listBytes_entryPre0, listBytes, listBytes, listBytes, listBytes, jitInstrBytes_iMovImm32_r12,
    listBytes_entryCopy33, jitInstrBytes_iMovImm32_rax, listBytes_entryAbi131]
  exact atByteOff_of_find _ _ _ _ h

private theorem atEntryTrap175 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : findAtByteOff entryTrap175 175 off = some ji) : AtByteOff (lowerMod m) 0 off ji := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_right _ _ ?_)
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_append, listBytes_append,
    listBytes_append, listBytes_entryPre0, listBytes, listBytes, listBytes, listBytes,
    jitInstrBytes_iMovImm32_r12, listBytes_entryCopy33, jitInstrBytes_iMovImm32_rax,
    listBytes_entryAbi131, listBytes_entryOk157]
  exact atByteOff_of_find _ _ _ _ h

private theorem atEntryOof201 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : findAtByteOff entryOof201 201 off = some ji) : AtByteOff (lowerMod m) 0 off ji := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_right _ _ ?_
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_append, listBytes_append,
    listBytes_append, listBytes_append, listBytes_entryPre0, listBytes, listBytes, listBytes,
    listBytes, jitInstrBytes_iMovImm32_r12, listBytes_entryCopy33, jitInstrBytes_iMovImm32_rax,
    listBytes_entryAbi131, listBytes_entryOk157, listBytes_entryTrap175]
  exact atByteOff_of_find _ _ _ _ h

private theorem ev_trans {ctx : JitCtx} {P Q : MachineState → Prop} {ms : MachineState}
    (h1 : Eventually (byteStep1 ctx.img ctx.baseAddr) P ms)
    (h2 : ∀ ms', P ms' → Eventually (byteStep1 ctx.img ctx.baseAddr) Q ms') :
    Eventually (byteStep1 ctx.img ctx.baseAddr) Q ms := by
  induction h1 with
  | done s hp => exact h2 s hp
  | step s R hs _ ih => exact .step s R hs (fun s' hr => ih s' hr)

private theorem runStepsUnchecked_ok_rc_lt {m : FlatMod0} :
    ∀ (fuel : Nat) (st : ExecState) {rc : Nat} {mem' : List Nat},
      runStepsUnchecked m fuel st = .ok (rc, mem') → rc < u64Mod
  | 0, _, _, _, h => by cases h
  | fuel + 1, st, rc, mem', h => by
    simp only [runStepsUnchecked] at h
    cases hs : stepUnchecked m st with
    | cont st' =>
      rw [hs] at h; exact runStepsUnchecked_ok_rc_lt fuel st' h
    | stuck => rw [hs] at h; cases h
    | halt rc0 mem0 =>
      rw [hs] at h; cases h
      unfold stepUnchecked at hs
      cases hfn : getFn? m.fns st.fnIdx with
      | none => rw [hfn] at hs; cases hs
      | some fn =>
        rw [hfn] at hs; dsimp only at hs
        cases hi : getInstr? fn.code st.pc with
        | none => rw [hi] at hs; cases hs
        | some ins =>
          rw [hi] at hs; dsimp only at hs
          unfold stepUncheckedInstr at hs
          cases hk : opKind ins.op <;> simp only [hk] at hs
          all_goals try cases hs
          · cases hcal : getFn? m.fns ins.imm <;> simp only [hcal] at hs <;> cases hs
          · cases hfr : st.frames with
            | nil =>
              simp only [hfr] at hs; cases hs
              exact Nat.mod_lt _ (by decide)
            | cons fr rest =>
              simp only [hfr] at hs; cases hs
          · split at hs <;> cases hs
          · split at hs <;> cases hs

/-- Total 3-way multi-step simulation of `runStepsUnchecked` from any `JitStateInv ctx st fuel ms`
to `JitAtOk` (`.ok`), `JitAtTrap` (`.stuck`), or `JitAtOof` (`.outOfFuel`) — with ZERO
`≠ .outOfFuel` premise! -/
theorem sim_runStepsUnchecked {ctx : JitCtx} (hctx : JitCtxOk ctx) :
    ∀ (fuel : Nat) (st : ExecState) (ms : MachineState),
      JitStateInv ctx st fuel ms →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' =>
          match runStepsUnchecked ctx.m fuel st with
          | .ok (rc, mem') => JitAtOk ctx rc mem' ms'
          | .stuck => JitAtTrap ctx ms'
          | .outOfFuel => JitAtOof ctx ms') ms
  | 0, st, ms, hinv => sim_fuel_zero hctx hinv
  | fuel + 1, st, ms, hinv => by
    refine ev_trans (sim_fuel_succ hctx hinv) fun ms0 hbody => ?_
    have hstep := sim_stepUnchecked hctx hbody
    simp only [runStepsUnchecked]
    cases hs : stepUnchecked ctx.m st with
    | cont st' =>
      rw [hs] at hstep; dsimp only at hstep ⊢
      exact ev_trans hstep (fun ms1 hinv1 => sim_runStepsUnchecked hctx fuel st' ms1 hinv1)
    | halt rc mem' =>
      rw [hs] at hstep; dsimp only at hstep ⊢
      exact hstep
    | stuck =>
      rw [hs] at hstep; dsimp only at hstep ⊢
      exact hstep

/-! ## 2. Shared Epilogue Restore/Return Helper & `L_ok` / `L_trap` Simulation -/

private theorem bv64_sub_add_const (sp0 : BitVec 64) {a b : Nat} (hle : b ≤ a) :
    sp0 - BitVec.ofNat 64 a + BitVec.ofNat 64 b = sp0 - BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hs := sp0.isLt
  omega

private theorem jitMemInv_load_saved {ctx : JitCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {remDepth : Nat} {raStack : List (BitVec 64)} {dmem : Mem 64} {idx : Nat}
    (hmem : JitMemInv ctx mem fw remDepth raStack dmem) (hi : idx < 6) :
    let sp0 := ctx.sEntry.regs.get64 .rsp
    ∃ z, Mem.loadInt dmem
      ((sp0 - BitVec.ofNat 64 jitSavedRegsBytes) + BitVec.ofNat 64 (8 * idx)) 8 = some z ∧
      BitVec.ofInt 64 z = (savedStackWords ctx.sEntry)[idx]'(by
        dsimp only [savedStackWords]; simp; exact hi) := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have h1 : (array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw ⋆
        region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
        array64 (sp0 - BitVec.ofNat 64 (jitSavedRegsBytes + 8 * raStack.length)) raStack ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
    unfold JitMemInv at hmem; sep_ac hmem
  exact mem_loadInt_array64 (by dsimp only [savedStackWords]; simp; exact hi) h1

private theorem jitMemInv_load_ra {ctx : JitCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {remDepth : Nat} {raStack : List (BitVec 64)} {dmem : Mem 64}
    (hmem : JitMemInv ctx mem fw remDepth raStack dmem) :
    ∃ z, Mem.loadInt dmem (ctx.sEntry.regs.get64 .rsp) 8 = some z ∧
      BitVec.ofInt 64 z = ctx.ra.toBitVec := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have h1 : (cell64 sp0 ctx.ra.toBitVec ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw ⋆
        region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
        array64 (sp0 - BitVec.ofNat 64 (jitSavedRegsBytes + 8 * raStack.length)) raStack ⋆
        array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry) ⋆
        ctx.frameR)) dmem := by
    unfold JitMemInv at hmem; sep_ac hmem
  exact mem_loadInt_cell64 h1

private theorem jitMemInv_return_split {ctx : JitCtx} (hctx : JitCtxOk ctx) {mem : List Nat}
    {fw : List (BitVec 64)} {dmem : Mem 64} {R0 : Mem 64 → Prop}
    {inRest : List (BitVec 64 × List UInt8)}
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (hmem : JitMemInv ctx mem fw (ctx.m.maxDepth + 1) [] dmem) :
    ∃ m', dmem =⋆ Eq m' ⋆
      region (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth))
        (jitStackBound ctx.m.maxDepth + 8) ⋆ R0 := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  let b := jitStackBound ctx.m.maxDepth
  have hmd : ctx.m.maxDepth ≤ maxAllowedDepth := (jitModuleOk_header hctx.mod_ok).2.1
  dsimp only [maxAllowedDepth] at hmd
  have hbEq : b = 8 * (ctx.m.maxDepth + 1) + jitSavedRegsBytes := by
    dsimp only [b, jitStackBound, jitSavedRegsBytes]; omega
  have hbd1 : 8 * (ctx.m.maxDepth + 1) + jitSavedRegsBytes ≤ 2 ^ 64 := by
    dsimp only [jitSavedRegsBytes]; omega
  have hbd2 : b + 8 ≤ 2 ^ 64 := by dsimp only [b, jitStackBound, jitSavedRegsBytes]; omega
  have haddr1 : sp0 - BitVec.ofNat 64 b + BitVec.ofNat 64 (8 * (ctx.m.maxDepth + 1)) =
      sp0 - BitVec.ofNat 64 jitSavedRegsBytes := by
    have hle : 8 * (ctx.m.maxDepth + 1) ≤ b := by omega
    rw [bv64_sub_add_const sp0 hle]
    congr 2; omega
  have haddr2 : sp0 - BitVec.ofNat 64 b + BitVec.ofNat 64 b = sp0 := BitVec.sub_add_cancel _ _
  have hregSaved : ∀ m, array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes)
      (savedStackWords ctx.sEntry) m →
      region (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) jitSavedRegsBytes m := by
    intro m hm
    simpa [savedStackWords, jitSavedRegsBytes] using
      array64_to_region (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry)
        (by change 8 * 6 ≤ 2 ^ 64; decide) hm
  unfold JitMemInv at hmem
  dsimp only at hmem
  rw [hR, array64_nil] at hmem
  have hrearr :
      ((Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
          array64 ctx.frameBase fw ⋆ arenaMem inRest) ⋆
        (((region (sp0 - BitVec.ofNat 64 b) (8 * (ctx.m.maxDepth + 1)) ⋆
            array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry)) ⋆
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

private theorem jitMemInv_arenaReadsOuts {ctx : JitCtx} (hctx : JitCtxOk ctx)
    {mem : List Nat} {fw : List (BitVec 64)} {remDepth : Nat} {raStack : List (BitVec 64)}
    {dmem : Mem 64} {statusBv : BitVec 64} {scr0 scr1 : List UInt8}
    (hmemLen : mem.length = ctx.arenaLen)
    (hfw0 : fw[0]? = some statusBv)
    (hmem : JitMemInv ctx mem fw remDepth raStack dmem) :
    ArenaReadsOuts dmem [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)]
      #[(0, ctx.arenaLen), (1, 8)] #[memToBytes mem, Int.toBytes 8 statusBv.toInt] := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have h1 : (Eq ((memToBytes mem).At ctx.arenaBase) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
        region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
        array64 (sp0 - BitVec.ofNat 64 (jitSavedRegsBytes + 8 * raStack.length)) raStack ⋆
        array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry) ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
    unfold JitMemInv at hmem; sep_ac hmem
  have hlen0 : (memToBytes mem).length = ctx.arenaLen := by rw [memToBytes_length, hmemLen]
  have hload0 : dmem.loadBytes ctx.arenaBase ctx.arenaLen = some (memToBytes mem) := by
    rw [← hlen0]
    have ha := hctx.arena_le
    dsimp only [maxArenaLen] at ha
    exact loadBytes_sep_At (by omega : (memToBytes mem).length ≤ 2 ^ 64) h1
  cases fw with
  | nil => cases hfw0
  | cons v0 rest =>
    cases hfw0
    have h2 : (array64 ctx.frameBase (statusBv :: rest) ⋆
        (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
          region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
          array64 (sp0 - BitVec.ofNat 64 (jitSavedRegsBytes + 8 * raStack.length)) raStack ⋆
          array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry) ⋆
          cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
      unfold JitMemInv at hmem; sep_ac hmem
    have hload1 : dmem.loadBytes ctx.frameBase 8 = some (Int.toBytes 8 statusBv.toInt) :=
      mem_loadBytes_array64_head h2
    refine ⟨rfl, fun k hk => ?_⟩
    match k with
    | 0 => simpa [List.getD] using hload0
    | 1 => simpa [List.getD] using hload1
    | k + 2 => have : k + 2 < 2 := hk; omega

private theorem sim_restore_and_ret {ctx : JitCtx} (hctx : JitCtxOk ctx) {baseOff : Nat}
    {rcBv statusBv : BitVec 64} {mem : List Nat} {fw : List (BitVec 64)}
    {scr0 scr1 : List UInt8} {R0 : Mem 64 → Prop} {inRest : List (BitVec 64 × List UInt8)}
    {Q : NativeObs → Prop} {ms : MachineState}
    (hat0 : AtByteOff (lowerMod ctx.m) 0 baseOff (iPop .r15))
    (hat1 : AtByteOff (lowerMod ctx.m) 0 (baseOff + 2) (iPop .r14))
    (hat2 : AtByteOff (lowerMod ctx.m) 0 (baseOff + 4) (iPop .r13))
    (hat3 : AtByteOff (lowerMod ctx.m) 0 (baseOff + 6) (iPop .r12))
    (hat4 : AtByteOff (lowerMod ctx.m) 0 (baseOff + 8) (iPop .rbp))
    (hat5 : AtByteOff (lowerMod ctx.m) 0 (baseOff + 9) (iPop .rbx))
    (hat6 : AtByteOff (lowerMod ctx.m) 0 (baseOff + 10) iRet)
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat baseOff)
    (hrax : ms.data.regs.get64 .rax = rcBv)
    (hrsp : ms.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes)
    (hmemLen : mem.length = ctx.arenaLen)
    (hfw0 : fw[0]? = some statusBv)
    (hmem : JitMemInv ctx mem fw (ctx.m.maxDepth + 1) [] ms.data.dmem)
    (hq : Q ⟨rcBv, #[memToBytes mem, Int.toBytes 8 statusBv.toInt]⟩) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (ReturnPost x64Machine ctx.sEntry ctx.ra (jitStackBound ctx.m.maxDepth) R0
        [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen), (1, 8)] Q) ms := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  obtain ⟨z0, hz0, hbv0⟩ := jitMemInv_load_saved hmem (idx := 0) (by decide)
  obtain ⟨z1, hz1, hbv1⟩ := jitMemInv_load_saved hmem (idx := 1) (by decide)
  obtain ⟨z2, hz2, hbv2⟩ := jitMemInv_load_saved hmem (idx := 2) (by decide)
  obtain ⟨z3, hz3, hbv3⟩ := jitMemInv_load_saved hmem (idx := 3) (by decide)
  obtain ⟨z4, hz4, hbv4⟩ := jitMemInv_load_saved hmem (idx := 4) (by decide)
  obtain ⟨z5, hz5, hbv5⟩ := jitMemInv_load_saved hmem (idx := 5) (by decide)
  obtain ⟨zRa, hzRa, hbvRa⟩ := jitMemInv_load_ra hmem
  have hsp0 : sp0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 0 = sp0 - 48#64 := BitVec.add_zero _
  have hsp1 : sp0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 8 = sp0 - 40#64 :=
    bv64_sub_add_const sp0 (by decide)
  have hsp2 : sp0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 16 = sp0 - 32#64 :=
    bv64_sub_add_const sp0 (by decide)
  have hsp3 : sp0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 24 = sp0 - 24#64 :=
    bv64_sub_add_const sp0 (by decide)
  have hsp4 : sp0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 32 = sp0 - 16#64 :=
    bv64_sub_add_const sp0 (by decide)
  have hsp5 : sp0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 40 = sp0 - 8#64 :=
    bv64_sub_add_const sp0 (by decide)
  rw [hsp0] at hz0; rw [hsp1] at hz1; rw [hsp2] at hz2
  rw [hsp3] at hz3; rw [hsp4] at hz4; rw [hsp5] at hz5
  have jb_r15 : jitInstrBytes (iPop .r15) = 2 := rfl
  have jb_r14 : jitInstrBytes (iPop .r14) = 2 := rfl
  have jb_r13 : jitInstrBytes (iPop .r13) = 2 := rfl
  have jb_r12 : jitInstrBytes (iPop .r12) = 2 := rfl
  have jb_rbp : jitInstrBytes (iPop .rbp) = 1 := rfl
  have jb_rbx : jitInstrBytes (iPop .rbx) = 1 := rfl
  -- Step 0: POP r15
  have hstep0 := step_pop hctx hat0 hpc (by rw [hrsp]; exact hz0)
  rw [jb_r15] at hstep0
  refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (baseOff + 2) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = rcBv := by
    rw [hms1]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hrax]
  have hr15_1 : ms1.data.regs.get64 .r15 = ctx.sEntry.regs.get64 .r15 := by
    rw [hms1]; dsimp only; rw [reg64_get_set_eq, hbv0]; rfl
  have hrsp1 : ms1.data.regs.get64 .rsp = sp0 - 40#64 := by
    rw [hms1]; dsimp only; rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hrsp]; exact hsp1
  have hdmem1 : ms1.data.dmem = ms.data.dmem := by rw [hms1]
  clear hms1
  -- Step 1: POP r14
  have hstep1 := step_pop hctx hat1 hpc1 (by rw [hdmem1, hrsp1]; exact hz1)
  rw [jb_r14] at hstep1
  refine ev_step1_bind hstep1 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (baseOff + 4) := by rw [hms2]
  have hrax2 : ms2.data.regs.get64 .rax = rcBv := by
    rw [hms2]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hrax1]
  have hr15_2 : ms2.data.regs.get64 .r15 = ctx.sEntry.regs.get64 .r15 := by
    rw [hms2]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr15_1]
  have hr14_2 : ms2.data.regs.get64 .r14 = ctx.sEntry.regs.get64 .r14 := by
    rw [hms2]; dsimp only; rw [reg64_get_set_eq, hbv1]; rfl
  have hrsp2 : ms2.data.regs.get64 .rsp = sp0 - 32#64 := by
    rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hrsp1]
    exact bv64_sub_add_const sp0 (by decide)
  have hdmem2 : ms2.data.dmem = ms.data.dmem := by rw [hms2]; exact hdmem1
  clear hms2
  -- Step 2: POP r13
  have hstep2 := step_pop hctx hat2 hpc2 (by rw [hdmem2, hrsp2]; exact hz2)
  rw [jb_r13] at hstep2
  refine ev_step1_bind hstep2 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (baseOff + 6) := by rw [hms3]
  have hrax3 : ms3.data.regs.get64 .rax = rcBv := by
    rw [hms3]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hrax2]
  have hr15_3 : ms3.data.regs.get64 .r15 = ctx.sEntry.regs.get64 .r15 := by
    rw [hms3]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr15_2]
  have hr14_3 : ms3.data.regs.get64 .r14 = ctx.sEntry.regs.get64 .r14 := by
    rw [hms3]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr14_2]
  have hr13_3 : ms3.data.regs.get64 .r13 = ctx.sEntry.regs.get64 .r13 := by
    rw [hms3]; dsimp only; rw [reg64_get_set_eq, hbv2]; rfl
  have hrsp3 : ms3.data.regs.get64 .rsp = sp0 - 24#64 := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hrsp2]
    exact bv64_sub_add_const sp0 (by decide)
  have hdmem3 : ms3.data.dmem = ms.data.dmem := by rw [hms3]; exact hdmem2
  clear hms3
  -- Step 3: POP r12
  have hstep3 := step_pop hctx hat3 hpc3 (by rw [hdmem3, hrsp3]; exact hz3)
  rw [jb_r12] at hstep3
  refine ev_step1_bind hstep3 fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (baseOff + 8) := by rw [hms4]
  have hrax4 : ms4.data.regs.get64 .rax = rcBv := by
    rw [hms4]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hrax3]
  have hr15_4 : ms4.data.regs.get64 .r15 = ctx.sEntry.regs.get64 .r15 := by
    rw [hms4]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr15_3]
  have hr14_4 : ms4.data.regs.get64 .r14 = ctx.sEntry.regs.get64 .r14 := by
    rw [hms4]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr14_3]
  have hr13_4 : ms4.data.regs.get64 .r13 = ctx.sEntry.regs.get64 .r13 := by
    rw [hms4]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr13_3]
  have hr12_4 : ms4.data.regs.get64 .r12 = ctx.sEntry.regs.get64 .r12 := by
    rw [hms4]; dsimp only; rw [reg64_get_set_eq, hbv3]; rfl
  have hrsp4 : ms4.data.regs.get64 .rsp = sp0 - 16#64 := by
    rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hrsp3]
    exact bv64_sub_add_const sp0 (by decide)
  have hdmem4 : ms4.data.dmem = ms.data.dmem := by rw [hms4]; exact hdmem3
  clear hms4
  -- Step 4: POP rbp
  have hstep4 := step_pop hctx hat4 hpc4 (by rw [hdmem4, hrsp4]; exact hz4)
  rw [jb_rbp] at hstep4
  refine ev_step1_bind hstep4 fun ms5 hms5 => ?_
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (baseOff + 9) := by rw [hms5]
  have hrax5 : ms5.data.regs.get64 .rax = rcBv := by
    rw [hms5]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hrax4]
  have hr15_5 : ms5.data.regs.get64 .r15 = ctx.sEntry.regs.get64 .r15 := by
    rw [hms5]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr15_4]
  have hr14_5 : ms5.data.regs.get64 .r14 = ctx.sEntry.regs.get64 .r14 := by
    rw [hms5]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr14_4]
  have hr13_5 : ms5.data.regs.get64 .r13 = ctx.sEntry.regs.get64 .r13 := by
    rw [hms5]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr13_4]
  have hr12_5 : ms5.data.regs.get64 .r12 = ctx.sEntry.regs.get64 .r12 := by
    rw [hms5]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr12_4]
  have hrbp5 : ms5.data.regs.get64 .rbp = ctx.sEntry.regs.get64 .rbp := by
    rw [hms5]; dsimp only; rw [reg64_get_set_eq, hbv4]; rfl
  have hrsp5 : ms5.data.regs.get64 .rsp = sp0 - 8#64 := by
    rw [hms5]; dsimp only; rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hrsp4]
    exact bv64_sub_add_const sp0 (by decide)
  have hdmem5 : ms5.data.dmem = ms.data.dmem := by rw [hms5]; exact hdmem4
  clear hms5
  -- Step 5: POP rbx
  have hstep5 := step_pop hctx hat5 hpc5 (by rw [hdmem5, hrsp5]; exact hz5)
  rw [jb_rbx] at hstep5
  refine ev_step1_bind hstep5 fun ms6 hms6 => ?_
  have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat (baseOff + 10) := by rw [hms6]
  have hrax6 : ms6.data.regs.get64 .rax = rcBv := by
    rw [hms6]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hrax5]
  have hr15_6 : ms6.data.regs.get64 .r15 = ctx.sEntry.regs.get64 .r15 := by
    rw [hms6]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr15_5]
  have hr14_6 : ms6.data.regs.get64 .r14 = ctx.sEntry.regs.get64 .r14 := by
    rw [hms6]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr14_5]
  have hr13_6 : ms6.data.regs.get64 .r13 = ctx.sEntry.regs.get64 .r13 := by
    rw [hms6]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr13_5]
  have hr12_6 : ms6.data.regs.get64 .r12 = ctx.sEntry.regs.get64 .r12 := by
    rw [hms6]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hr12_5]
  have hrbp6 : ms6.data.regs.get64 .rbp = ctx.sEntry.regs.get64 .rbp := by
    rw [hms6]; dsimp only
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_ne _ (by decide), hrbp5]
  have hrbx6 : ms6.data.regs.get64 .rbx = ctx.sEntry.regs.get64 .rbx := by
    rw [hms6]; dsimp only; rw [reg64_get_set_eq, hbv5]; rfl
  have hrsp6 : ms6.data.regs.get64 .rsp = sp0 := by
    rw [hms6]; dsimp only; rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hrsp5]
    exact BitVec.sub_add_cancel _ _
  have hdmem6 : ms6.data.dmem = ms.data.dmem := by rw [hms6]; exact hdmem5
  clear hms6
  -- Step 6: RET (pops ctx.ra from [sp0], sets RSP := sp0 + 8#64)
  refine ev_step1 (step_ret hctx hat6 hpc6 (by rw [hdmem6, hrsp6]; exact hzRa)) (.done _ ?_)
  have hpcRa : Int64.ofBitVec (BitVec.ofInt 64 zRa) = ctx.ra := by
    rw [hbvRa, int64_ofBitVec_toBitVec]
  have hcal : x64BenchAbi.calleeSavedOk ctx.sEntry
      { ms6.data with regs := ms6.data.regs.set64 .rsp (ms6.data.regs.get64 .rsp + 8#64) } := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [reg64_get_set_ne _ (by decide), hrbx6]
    · rw [reg64_get_set_ne _ (by decide), hrbp6]
    · rw [reg64_get_set_ne _ (by decide), hr12_6]
    · rw [reg64_get_set_ne _ (by decide), hr13_6]
    · rw [reg64_get_set_ne _ (by decide), hr14_6]
    · rw [reg64_get_set_ne _ (by decide), hr15_6]
  have hspRet : x64BenchAbi.spRestored ctx.sEntry
      { ms6.data with regs := ms6.data.regs.set64 .rsp (ms6.data.regs.get64 .rsp + 8#64) } := by
    dsimp only [x64BenchAbi]; rw [reg64_get_set_eq, hrsp6]
  have hmem6 : JitMemInv ctx mem fw (ctx.m.maxDepth + 1) [] ms6.data.dmem := by
    rw [hdmem6]; exact hmem
  have hretGpr : (ms6.data.regs.set64 .rsp (ms6.data.regs.get64 .rsp + 8#64)).get64 .rax = rcBv :=
    by rw [reg64_get_set_ne _ (by decide), hrax6]
  refine ⟨hpcRa, hcal, hspRet, ⟨#[memToBytes mem, Int.toBytes 8 statusBv.toInt],
    jitMemInv_arenaReadsOuts hctx hmemLen hfw0 hmem6, ?_⟩,
    jitMemInv_return_split hctx hR hmem6⟩
  dsimp only [x64Machine, x64BenchAbi]
  rw [hretGpr]
  exact hq

/-- Simulate the `L_ok` epilogue (`157..174`): writes `status = 0`, restores `R15..RBX`, and
executes `RET` to `ctx.ra`, establishing `ReturnPost` with `JitExecRel3`. -/
theorem sim_ok_epilogue {ctx : JitCtx} (hctx : JitCtxOk ctx) {rc : Nat} {mem : List Nat}
    {scr0 scr1 : List UInt8} {R0 : Mem 64 → Prop} {inRest : List (BitVec 64 × List UInt8)}
    {scrLen fuel : Nat} {ms : MachineState}
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen)
    (hrcLt : rc < u64Mod)
    (hrun : runSafeMod0 ctx.m (encodeBytesU8 ctx.inBs) scrLen fuel =
      .ok (rc, encodeBytesNat ((mem.drop ctx.inBs.length).take ctx.m.outLen)))
    (hok : JitAtOk ctx rc mem ms) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (ReturnPost x64Machine ctx.sEntry ctx.ra (jitStackBound ctx.m.maxDepth) R0
        [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen), (1, 8)]
        (JitExecRel ctx.m ctx.inBs scrLen fuel)) ms := by
  obtain ⟨fw, hfwLen, hmem⟩ := hok.fw_ex
  have hfw0Lt : 0 < fw.length := by
    rw [hfwLen]; unfold jitFrameBufWords; dsimp only [jitFrameHdrWords, jitFrameWords]; omega
  obtain ⟨⟨z0, hz0⟩, hmem1⟩ := jitMemInv_store_frame (idx := 0) 0#64 hmem hfw0Lt
  have hat0 : AtByteOff (lowerMod ctx.m) 0 157 (iStoreImm64 .r14 0 0) :=
    atEntryOk157 ctx.m rfl
  have jb0 : jitInstrBytes (iStoreImm64 .r14 0 0) = 7 := rfl
  have haddr0 : ms.data.regs.get64 .r14 + BitVec.ofNat 64 0 =
      ctx.frameBase + BitVec.ofNat 64 (8 * 0) := by rw [hok.r14]
  have hstep0 := step_storeImm64 hctx hat0 hok.pc_eq (by rw [haddr0]; exact hz0)
  rw [jb0] at hstep0
  refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 164 := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 rc := by rw [hms1]; exact hok.rax_eq
  have hrsp1 : ms1.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by rw [hms1]; exact hok.rsp
  have hmem1' : JitMemInv ctx mem (fw.set 0 0#64) (ctx.m.maxDepth + 1) [] ms1.data.dmem := by
    rw [hms1]; dsimp only; rw [haddr0]; exact hmem1
  clear hms1
  refine sim_restore_and_ret hctx (baseOff := 164) (rcBv := BitVec.ofNat 64 rc) (statusBv := 0#64)
    (atEntryOk157 ctx.m rfl) (atEntryOk157 ctx.m rfl) (atEntryOk157 ctx.m rfl)
    (atEntryOk157 ctx.m rfl) (atEntryOk157 ctx.m rfl) (atEntryOk157 ctx.m rfl)
    (atEntryOk157 ctx.m rfl) hR hpc1 hrax1 hrsp1 hok.mem_len
    (List.getElem?_set_self hfw0Lt) hmem1' ?_
  unfold JitExecRel JitCommon.JitExecRel3
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (memToBytes mem).length = _
    rw [memToBytes_length, hok.mem_len, harenaEq]
  · change (Int.toBytes 8 (0#64 : BitVec 64).toInt).length = 8
    exact Int.toBytes_length 8 _
  · rw [hrun]
    refine ⟨?_, ?_, ?_⟩
    · change decodeU64LE (Int.toBytes 8 (0#64 : BitVec 64).toInt) = 0
      rw [decodeU64LE_toBytes8]; rfl
    · change (BitVec.ofNat 64 rc).toNat = rc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrcLt]
    · change encodeBytesU8 (((memToBytes mem).drop ctx.inBs.length).take ctx.m.outLen) = _
      exact encodeBytesU8_memToBytes_slice mem ctx.inBs.length ctx.m.outLen

/-- Shared 26-byte non-ok epilogue helper for `L_trap` (`175..200`, `status = 1`) and
`L_oof` (`201..226`, `status = 2`). -/
private theorem sim_status_epilogue {ctx : JitCtx} (hctx : JitCtxOk ctx) {epOff stNum : Nat}
    {scr0 scr1 : List UInt8} {R0 : Mem 64 → Prop} {inRest : List (BitVec 64 × List UInt8)}
    {scrLen fuel : Nat} {ms : MachineState} {mem : List Nat} {fw : List (BitVec 64)}
    {remDepth : Nat} {raStack : List (BitVec 64)}
    (hat0 : AtByteOff (lowerMod ctx.m) 0 epOff (iStoreImm64 .r14 0 stNum))
    (hat1 : AtByteOff (lowerMod ctx.m) 0 (epOff + 7) (iMovImm32 .rax 0))
    (hat2 : AtByteOff (lowerMod ctx.m) 0 (epOff + 12) (iMovReg64 .rsp .r13))
    (hat3 : AtByteOff (lowerMod ctx.m) 0 (epOff + 15) (iPop .r15))
    (hat4 : AtByteOff (lowerMod ctx.m) 0 (epOff + 17) (iPop .r14))
    (hat5 : AtByteOff (lowerMod ctx.m) 0 (epOff + 19) (iPop .r13))
    (hat6 : AtByteOff (lowerMod ctx.m) 0 (epOff + 21) (iPop .r12))
    (hat7 : AtByteOff (lowerMod ctx.m) 0 (epOff + 23) (iPop .rbp))
    (hat8 : AtByteOff (lowerMod ctx.m) 0 (epOff + 24) (iPop .rbx))
    (hat9 : AtByteOff (lowerMod ctx.m) 0 (epOff + 25) iRet)
    (hjb0 : jitInstrBytes (iStoreImm64 .r14 0 stNum) = 7)
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat epOff)
    (hr13 : ms.data.regs.get64 .r13 =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes)
    (hr14 : ms.data.regs.get64 .r14 = ctx.frameBase)
    (hmemLen : mem.length = ctx.arenaLen)
    (hfwLen : fw.length = jitFrameBufWords ctx.m.maxDepth)
    (hraSum : raStack.length + remDepth = ctx.m.maxDepth + 1)
    (hmem0 : JitMemInv ctx mem fw remDepth raStack ms.data.dmem)
    (hpost : JitExecRel ctx.m ctx.inBs scrLen fuel
      ⟨0#64, #[memToBytes mem, Int.toBytes 8 (BitVec.ofNat 64 stNum).toInt]⟩) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (ReturnPost x64Machine ctx.sEntry ctx.ra (jitStackBound ctx.m.maxDepth) R0
        [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen), (1, 8)]
        (JitExecRel ctx.m ctx.inBs scrLen fuel)) ms := by
  have hmem := jitMemInv_collapse_raStack_trap hctx hraSum hmem0
  have hfw0Lt : 0 < fw.length := by
    rw [hfwLen]; unfold jitFrameBufWords; dsimp only [jitFrameHdrWords, jitFrameWords]; omega
  obtain ⟨⟨z0, hz0⟩, hmemSt⟩ :=
    jitMemInv_store_frame (idx := 0) (BitVec.ofNat 64 stNum) hmem hfw0Lt
  have jb1 : jitInstrBytes (iMovImm32 .rax 0) = 5 := rfl
  have jb2 : jitInstrBytes (iMovReg64 .rsp .r13) = 3 := rfl
  have haddr0 : ms.data.regs.get64 .r14 + BitVec.ofNat 64 0 =
      ctx.frameBase + BitVec.ofNat 64 (8 * 0) := by rw [hr14]
  have hstep0 := step_storeImm64 hctx hat0 hpc (by rw [haddr0]; exact hz0)
  rw [hjb0] at hstep0
  refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (epOff + 7) := by rw [hms1]
  have hr13_1 : ms1.data.regs.get64 .r13 =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hms1]; exact hr13
  have hmem1 : JitMemInv ctx mem (fw.set 0 (BitVec.ofNat 64 stNum))
      (ctx.m.maxDepth + 1) [] ms1.data.dmem := by
    rw [hms1]; dsimp only; rw [haddr0]; exact hmemSt
  clear hms1
  have hstep1 := step_movImm32 hctx hat1 hpc1
  rw [jb1] at hstep1
  refine ev_step1_bind hstep1 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (epOff + 12) := by rw [hms2]
  have hrax2 : ms2.data.regs.get64 .rax = 0#64 := by
    rw [hms2]; dsimp only; rw [reg64_get_set_eq]; rfl
  have hr13_2 : ms2.data.regs.get64 .r13 =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr13_1]
  have hmem2 : JitMemInv ctx mem (fw.set 0 (BitVec.ofNat 64 stNum))
      (ctx.m.maxDepth + 1) [] ms2.data.dmem := by
    rw [hms2]; exact hmem1
  clear hms2
  have hstep2 := step_movReg64 hctx hat2 hpc2
  rw [jb2] at hstep2
  refine ev_step1_bind hstep2 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (epOff + 15) := by rw [hms3]
  have hrax3 : ms3.data.regs.get64 .rax = 0#64 := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax2]
  have hrsp3 : ms3.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hms3]; dsimp only; rw [reg64_get_set_eq, hr13_2]
  have hmem3 : JitMemInv ctx mem (fw.set 0 (BitVec.ofNat 64 stNum))
      (ctx.m.maxDepth + 1) [] ms3.data.dmem := by
    rw [hms3]; exact hmem2
  clear hms3
  exact sim_restore_and_ret hctx (baseOff := epOff + 15) (rcBv := 0#64)
    (statusBv := BitVec.ofNat 64 stNum) hat3 hat4 hat5 hat6 hat7 hat8 hat9
    hR hpc3 hrax3 hrsp3 hmemLen (List.getElem?_set_self hfw0Lt) hmem3 hpost

/-- Simulate the `L_trap` epilogue (`175..200`, `status = 1`, `RAX = 0`, `.stuck`). -/
theorem sim_trap_epilogue {ctx : JitCtx} (hctx : JitCtxOk ctx)
    {scr0 scr1 : List UInt8} {R0 : Mem 64 → Prop} {inRest : List (BitVec 64 × List UInt8)}
    {scrLen fuel : Nat} {ms : MachineState}
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen)
    (hrun : runSafeMod0 ctx.m (encodeBytesU8 ctx.inBs) scrLen fuel = .stuck)
    (htrap : JitAtTrap ctx ms) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (ReturnPost x64Machine ctx.sEntry ctx.ra (jitStackBound ctx.m.maxDepth) R0
        [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen), (1, 8)]
        (JitExecRel ctx.m ctx.inBs scrLen fuel)) ms := by
  obtain ⟨mem, fw, remDepth, raStack, hmemLen, hfwLen, hraSum, hmem0⟩ := htrap.mem_ex
  refine sim_status_epilogue hctx (epOff := 175) (stNum := 1)
    (atEntryTrap175 ctx.m rfl) (atEntryTrap175 ctx.m rfl) (atEntryTrap175 ctx.m rfl)
    (atEntryTrap175 ctx.m rfl) (atEntryTrap175 ctx.m rfl) (atEntryTrap175 ctx.m rfl)
    (atEntryTrap175 ctx.m rfl) (atEntryTrap175 ctx.m rfl) (atEntryTrap175 ctx.m rfl)
    (atEntryTrap175 ctx.m rfl) rfl hR htrap.pc_eq htrap.r13 htrap.r14 hmemLen hfwLen hraSum
    hmem0 ?_
  unfold JitExecRel JitCommon.JitExecRel3
  refine ⟨rfl, by change (memToBytes mem).length = _; rw [memToBytes_length, hmemLen, harenaEq],
    Int.toBytes_length 8 _, ?_⟩
  rw [hrun]
  exact ⟨by change decodeU64LE (Int.toBytes 8 (1#64 : BitVec 64).toInt) = 1
            rw [decodeU64LE_toBytes8]; rfl, rfl⟩

/-- Simulate the `L_oof` epilogue (`201..226`, `status = 2`, `RAX = 0`, `.outOfFuel`). -/
theorem sim_oof_epilogue {ctx : JitCtx} (hctx : JitCtxOk ctx)
    {scr0 scr1 : List UInt8} {R0 : Mem 64 → Prop} {inRest : List (BitVec 64 × List UInt8)}
    {scrLen fuel : Nat} {ms : MachineState}
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen)
    (hrun : runSafeMod0 ctx.m (encodeBytesU8 ctx.inBs) scrLen fuel = .outOfFuel)
    (hoof : JitAtOof ctx ms) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (ReturnPost x64Machine ctx.sEntry ctx.ra (jitStackBound ctx.m.maxDepth) R0
        [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen), (1, 8)]
        (JitExecRel ctx.m ctx.inBs scrLen fuel)) ms := by
  obtain ⟨mem, fw, remDepth, raStack, hmemLen, hfwLen, hraSum, hmem0⟩ := hoof.mem_ex
  refine sim_status_epilogue hctx (epOff := 201) (stNum := 2)
    (atEntryOof201 ctx.m rfl) (atEntryOof201 ctx.m rfl) (atEntryOof201 ctx.m rfl)
    (atEntryOof201 ctx.m rfl) (atEntryOof201 ctx.m rfl) (atEntryOof201 ctx.m rfl)
    (atEntryOof201 ctx.m rfl) (atEntryOof201 ctx.m rfl) (atEntryOof201 ctx.m rfl)
    (atEntryOof201 ctx.m rfl) rfl hR hoof.pc_eq hoof.r13 hoof.r14 hmemLen hfwLen hraSum hmem0 ?_
  unfold JitExecRel JitCommon.JitExecRel3
  refine ⟨rfl, by change (memToBytes mem).length = _; rw [memToBytes_length, hmemLen, harenaEq],
    Int.toBytes_length 8 _, ?_⟩
  rw [hrun]
  exact ⟨by change decodeU64LE (Int.toBytes 8 (2#64 : BitVec 64).toInt) = 2
            rw [decodeU64LE_toBytes8]; rfl, rfl⟩

/-! ## 3. Entry Prologue (`0..41`), Input Copy (`42..74`), Tail Zero (`75..110`), & ABI -/

private def JitCopyMemInv (ctx : JitCtx) (buf : List UInt8) (fw : List (BitVec 64))
    (dmem : Mem 64) : Prop :=
  let sp0 := ctx.sEntry.regs.get64 .rsp
  (Eq (ctx.inBs.At ctx.inPtr) ⋆
    Eq (buf.At ctx.arenaBase) ⋆
    array64 ctx.frameBase fw ⋆
    region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth)) (8 * (ctx.m.maxDepth + 1)) ⋆
    array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry) ⋆
    cell64 sp0 ctx.ra.toBitVec ⋆
    ctx.frameR) dmem

private structure EntryPinned (ctx : JitCtx) (regs : Reg64s) : Prop where
  rsi : regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length
  rbx : regs.get64 .rbx = ctx.arenaBase
  rbp : regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen
  r12 : regs.get64 .r12 = BitVec.ofNat 64 ctx.m.maxDepth
  r13 : regs.get64 .r13 = ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes
  r14 : regs.get64 .r14 = ctx.frameBase
  r15 : regs.get64 .r15 = ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes
  rsp : regs.get64 .rsp = ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes

private theorem EntryPinned.set_copy {ctx : JitCtx} {regs : Reg64s} {r : Reg64} {v : BitVec 64}
    (h : EntryPinned ctx regs) (hr : r ∈ [Reg64.rax, .rcx, .rdx, .rdi]) :
    EntryPinned ctx (regs.set64 r v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    exact ⟨h.rsi, h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15, h.rsp⟩

private theorem list_set6_rev_eq {α : Type _} (ws : List α) (hlen : ws.length = 6)
    (a0 a1 a2 a3 a4 a5 : α) :
    (((((ws.set 5 a5).set 4 a4).set 3 a3).set 2 a2).set 1 a1).set 0 a0 =
      [a0, a1, a2, a3, a4, a5] := by
  rcases ws with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen ⊢

private theorem initState_of_jitDom {m : FlatMod0} (hm : ModuleOk m) {inBs : List UInt8}
    {scrLen : Nat} (hin : inBs.length ≤ maxBufLen)
    (harena : inBs.length + m.outLen + scrLen ≤ maxArenaLen) :
    ∃ fn0 rest st0,
      m.fns = fn0 :: rest ∧
      initState m (encodeBytesU8 inBs) scrLen = some (st0, inBs.length) ∧
      st0.fnIdx = 0 ∧ st0.pc = 0 ∧ st0.frames = [] ∧ st0.remDepth = m.maxDepth ∧
      st0.regs =
        [0, inBs.length, inBs.length, m.outLen, inBs.length + m.outLen, scrLen] ++
        List.replicate (fn0.numRegs - abiNumArgs) 0 ∧
      memToBytes st0.mem = inBs ++ List.replicate (m.outLen + scrLen) 0 ∧
      st0.mem.length = inBs.length + m.outLen + scrLen := by
  obtain ⟨_, _, fn0, rest, hfs, _, _⟩ := jitModuleOk_header hm
  have hhdr : headerOk m = true := by
    unfold ModuleOk moduleOkBool at hm
    exact (Bool.and_eq_true _ _ |>.mp hm).1
  have hinLt28 : inBs.length < 2 ^ 28 := by dsimp only [maxBufLen] at hin; omega
  have hsz : sizedBytesLen? (encodeBytesU8 inBs) = some inBs.length := by
    simpa [encodeBytesU8, NatBytes.bytesToNats] using sizedBytesLen?_encodeBytesNat
      (bs := inBs.map UInt8.toNat) (by simpa using hinLt28)
  have hble : (Nat.ble inBs.length maxBufLen &&
      Nat.ble (inBs.length + m.outLen + scrLen) maxArenaLen) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨hin, harena⟩
  let st0 : ExecState :=
    { fnIdx := 0
      pc := 0
      regs :=
        [0, inBs.length, inBs.length, m.outLen, inBs.length + m.outLen, scrLen] ++
        List.replicate (fn0.numRegs - abiNumArgs) 0
      mem := decodeBytesNatAux (encodeBytesU8 inBs) inBs.length ++
        List.replicate (m.outLen + scrLen) 0
      frames := []
      remDepth := m.maxDepth }
  have hinit : initState m (encodeBytesU8 inBs) scrLen = some (st0, inBs.length) := by
    unfold initState
    simp only [hhdr, ↓reduceIte, hfs, hsz, hble]
    rfl
  have hmemBytes : memToBytes st0.mem = inBs ++ List.replicate (m.outLen + scrLen) 0 :=
    memToBytes_init hinLt28
  have hmemLen : st0.mem.length = inBs.length + m.outLen + scrLen := by
    rw [← memToBytes_length, hmemBytes, List.length_append, List.length_replicate]; omega
  exact ⟨fn0, rest, st0, hfs, hinit, rfl, rfl, rfl, rfl, rfl, hmemBytes, hmemLen⟩

private theorem sim_entry_pushes {ctx : JitCtx} (hctx : JitCtxOk ctx)
    {sw0 : List (BitVec 64)} {fw0 : List (BitVec 64)} {buf0 : List UInt8}
    (hswLen : sw0.length = 6)
    (hmem0 :
      let sp0 := ctx.sEntry.regs.get64 .rsp
      (Eq (ctx.inBs.At ctx.inPtr) ⋆
        Eq (buf0.At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw0 ⋆
        region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth)) (8 * (ctx.m.maxDepth + 1)) ⋆
        array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) sw0 ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆
        ctx.frameR) ctx.sEntry.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (fun ms' =>
        ms'.pc = ctx.baseAddr + Int64.ofNat 10 ∧
        ms'.data.regs = ctx.sEntry.regs.set64 .rsp
          (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes) ∧
        JitCopyMemInv ctx buf0 fw0 ms'.data.dmem)
      ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  let spLow := sp0 - BitVec.ofNat 64 jitSavedRegsBytes
  let P_rest : Mem 64 → Prop :=
    Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq (buf0.At ctx.arenaBase) ⋆
    array64 ctx.frameBase fw0 ⋆
    region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth)) (8 * (ctx.m.maxDepth + 1)) ⋆
    cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR
  have hmemA : (array64 spLow sw0 ⋆ P_rest) ctx.sEntry.dmem := by
    dsimp only [spLow, P_rest, sp0] at hmem0 ⊢; sep_ac hmem0
  have ha5 : sp0 - 8#64 = spLow + BitVec.ofNat 64 (8 * 5) :=
    (bv64_sub_add_const sp0 (by decide : 40 ≤ 48)).symm
  have ha4 : sp0 - 16#64 = spLow + BitVec.ofNat 64 (8 * 4) :=
    (bv64_sub_add_const sp0 (by decide : 32 ≤ 48)).symm
  have ha3 : sp0 - 24#64 = spLow + BitVec.ofNat 64 (8 * 3) :=
    (bv64_sub_add_const sp0 (by decide : 24 ≤ 48)).symm
  have ha2 : sp0 - 32#64 = spLow + BitVec.ofNat 64 (8 * 2) :=
    (bv64_sub_add_const sp0 (by decide : 16 ≤ 48)).symm
  have ha1 : sp0 - 40#64 = spLow + BitVec.ofNat 64 (8 * 1) :=
    (bv64_sub_add_const sp0 (by decide : 8 ≤ 48)).symm
  have ha0 : sp0 - 48#64 = spLow + BitVec.ofNat 64 (8 * 0) :=
    (BitVec.add_zero _).symm
  have hsub8 : ∀ k : Nat, (sp0 - BitVec.ofNat 64 k) - 8#64 = sp0 - BitVec.ofNat 64 (k + 8) := by
    intro k; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := sp0.isLt; dsimp only [Width.bits]; omega
  have hset_rsp : ∀ (regs : Reg64s) (a b : BitVec 64),
      (regs.set64 .rsp a).set64 .rsp b = regs.set64 .rsp b := by
    intro regs a b; rfl
  -- Push 0: RBX -> slot 5 (sp0 - 8)
  obtain ⟨⟨z5, hz5⟩, hst5⟩ := mem_storeInt_array64 (ctx.sEntry.regs.get64 .rbx) (i := 5)
    (by omega) hmemA
  have hstep0 := step_push hctx (atEntryPre0 ctx.m rfl)
    (ms := ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩) rfl (by rw [ha5]; exact hz5)
  rw [show jitInstrBytes (iPush .rbx) = 1 from rfl] at hstep0
  refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 1 := by rw [hms1]
  have hregs1 : ms1.data.regs = ctx.sEntry.regs.set64 .rsp (sp0 - 8#64) := by rw [hms1]
  have hmem1 : (array64 spLow (sw0.set 5 (ctx.sEntry.regs.get64 .rbx)) ⋆ P_rest) ms1.data.dmem := by
    rw [hms1]; dsimp only; rw [ha5]; exact hst5
  clear hms1
  -- Push 1: RBP -> slot 4 (sp0 - 16)
  let sw1 := sw0.set 5 (ctx.sEntry.regs.get64 .rbx)
  obtain ⟨⟨z4, hz4⟩, hst4⟩ := mem_storeInt_array64 (ctx.sEntry.regs.get64 .rbp) (i := 4)
    (by simp [hswLen]) hmem1
  have hrsp1 : ms1.data.regs.get64 .rsp - 8#64 = sp0 - 16#64 := by
    rw [hregs1, reg64_get_set_eq]; exact hsub8 8
  have hstep1 := step_push hctx (atEntryPre0 ctx.m rfl) hpc1 (by rw [hrsp1, ha4]; exact hz4)
  rw [show jitInstrBytes (iPush .rbp) = 1 from rfl] at hstep1
  refine ev_step1_bind hstep1 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 2 := by rw [hms2]
  have hregs2 : ms2.data.regs = ctx.sEntry.regs.set64 .rsp (sp0 - 16#64) := by
    rw [hms2]; dsimp only; rw [hrsp1, hregs1, hset_rsp]
  have hmem2 : (array64 spLow (sw1.set 4 (ctx.sEntry.regs.get64 .rbp)) ⋆ P_rest) ms2.data.dmem := by
    rw [hms2]; dsimp only; rw [hrsp1, ha4, hregs1, reg64_get_set_ne _ (by decide)]; exact hst4
  clear hms2
  -- Push 2: R12 -> slot 3 (sp0 - 24)
  let sw2 := sw1.set 4 (ctx.sEntry.regs.get64 .rbp)
  obtain ⟨⟨z3, hz3⟩, hst3⟩ := mem_storeInt_array64 (ctx.sEntry.regs.get64 .r12) (i := 3)
    (by simp [sw1, hswLen]) hmem2
  have hrsp2 : ms2.data.regs.get64 .rsp - 8#64 = sp0 - 24#64 := by
    rw [hregs2, reg64_get_set_eq]; exact hsub8 16
  have hstep2 := step_push hctx (atEntryPre0 ctx.m rfl) hpc2 (by rw [hrsp2, ha3]; exact hz3)
  rw [show jitInstrBytes (iPush .r12) = 2 from rfl] at hstep2
  refine ev_step1_bind hstep2 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat 4 := by rw [hms3]
  have hregs3 : ms3.data.regs = ctx.sEntry.regs.set64 .rsp (sp0 - 24#64) := by
    rw [hms3]; dsimp only; rw [hrsp2, hregs2, hset_rsp]
  have hmem3 : (array64 spLow (sw2.set 3 (ctx.sEntry.regs.get64 .r12)) ⋆ P_rest) ms3.data.dmem := by
    rw [hms3]; dsimp only; rw [hrsp2, ha3, hregs2, reg64_get_set_ne _ (by decide)]; exact hst3
  clear hms3
  -- Push 3: R13 -> slot 2 (sp0 - 32)
  let sw3 := sw2.set 3 (ctx.sEntry.regs.get64 .r12)
  obtain ⟨⟨z2, hz2⟩, hst2⟩ := mem_storeInt_array64 (ctx.sEntry.regs.get64 .r13) (i := 2)
    (by simp [sw2, sw1, hswLen]) hmem3
  have hrsp3 : ms3.data.regs.get64 .rsp - 8#64 = sp0 - 32#64 := by
    rw [hregs3, reg64_get_set_eq]; exact hsub8 24
  have hstep3 := step_push hctx (atEntryPre0 ctx.m rfl) hpc3 (by rw [hrsp3, ha2]; exact hz2)
  rw [show jitInstrBytes (iPush .r13) = 2 from rfl] at hstep3
  refine ev_step1_bind hstep3 fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat 6 := by rw [hms4]
  have hregs4 : ms4.data.regs = ctx.sEntry.regs.set64 .rsp (sp0 - 32#64) := by
    rw [hms4]; dsimp only; rw [hrsp3, hregs3, hset_rsp]
  have hmem4 : (array64 spLow (sw3.set 2 (ctx.sEntry.regs.get64 .r13)) ⋆ P_rest) ms4.data.dmem := by
    rw [hms4]; dsimp only; rw [hrsp3, ha2, hregs3, reg64_get_set_ne _ (by decide)]; exact hst2
  clear hms4
  -- Push 4: R14 -> slot 1 (sp0 - 40)
  let sw4 := sw3.set 2 (ctx.sEntry.regs.get64 .r13)
  obtain ⟨⟨z1, hz1⟩, hst1⟩ := mem_storeInt_array64 (ctx.sEntry.regs.get64 .r14) (i := 1)
    (by simp [sw3, sw2, sw1, hswLen]) hmem4
  have hrsp4 : ms4.data.regs.get64 .rsp - 8#64 = sp0 - 40#64 := by
    rw [hregs4, reg64_get_set_eq]; exact hsub8 32
  have hstep4 := step_push hctx (atEntryPre0 ctx.m rfl) hpc4 (by rw [hrsp4, ha1]; exact hz1)
  rw [show jitInstrBytes (iPush .r14) = 2 from rfl] at hstep4
  refine ev_step1_bind hstep4 fun ms5 hms5 => ?_
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat 8 := by rw [hms5]
  have hregs5 : ms5.data.regs = ctx.sEntry.regs.set64 .rsp (sp0 - 40#64) := by
    rw [hms5]; dsimp only; rw [hrsp4, hregs4, hset_rsp]
  have hmem5 : (array64 spLow (sw4.set 1 (ctx.sEntry.regs.get64 .r14)) ⋆ P_rest) ms5.data.dmem := by
    rw [hms5]; dsimp only; rw [hrsp4, ha1, hregs4, reg64_get_set_ne _ (by decide)]; exact hst1
  clear hms5
  -- Push 5: R15 -> slot 0 (sp0 - 48)
  let sw5 := sw4.set 1 (ctx.sEntry.regs.get64 .r14)
  obtain ⟨⟨z0, hz0⟩, hst0⟩ := mem_storeInt_array64 (ctx.sEntry.regs.get64 .r15) (i := 0)
    (by simp [sw4, sw3, sw2, sw1, hswLen]) hmem5
  have hrsp5 : ms5.data.regs.get64 .rsp - 8#64 = sp0 - 48#64 := by
    rw [hregs5, reg64_get_set_eq]; exact hsub8 40
  have hstep5 := step_push hctx (atEntryPre0 ctx.m rfl) hpc5 (by rw [hrsp5, ha0]; exact hz0)
  rw [show jitInstrBytes (iPush .r15) = 2 from rfl] at hstep5
  refine ev_step1_bind hstep5 fun ms6 hms6 => .done _ ?_
  refine ⟨by rw [hms6], by rw [hms6]; dsimp only; rw [hrsp5, hregs5, hset_rsp], ?_⟩
  rw [hms6]; dsimp only
  rw [hrsp5, ha0, hregs5, reg64_get_set_ne _ (by decide)]
  have hswEq : sw5.set 0 (ctx.sEntry.regs.get64 .r15) = savedStackWords ctx.sEntry :=
    list_set6_rev_eq sw0 hswLen _ _ _ _ _ _
  rw [hswEq] at hst0
  unfold JitCopyMemInv; dsimp only [P_rest, spLow, sp0] at hst0 ⊢; sep_ac hst0

private theorem sim_entry_pin {ctx : JitCtx} (hctx : JitCtxOk ctx) {fw0 : List (BitVec 64)}
    {buf0 : List UInt8} {fuel : Nat} {ms : MachineState}
    (hfwLen : fw0.length = jitFrameBufWords ctx.m.maxDepth)
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat 10)
    (hregs : ms.data.regs = ctx.sEntry.regs.set64 .rsp
      (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes))
    (hrdi : ctx.sEntry.regs.get64 .rdi = ctx.inPtr)
    (hrsi : ctx.sEntry.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length)
    (hrdx : ctx.sEntry.regs.get64 .rdx = ctx.arenaBase)
    (hrcx : ctx.sEntry.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen)
    (hr8 : ctx.sEntry.regs.get64 .r8 = ctx.frameBase)
    (hr9 : ctx.sEntry.regs.get64 .r9 = BitVec.ofNat 64 fuel)
    (hmem : JitCopyMemInv ctx buf0 fw0 ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (fun ms' =>
        ms'.pc = ctx.baseAddr + Int64.ofNat jitCopyLoopOff ∧
        ms'.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 0 ∧
        ms'.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 0 ∧
        ms'.data.regs.get64 .rcx = BitVec.ofNat 64 ctx.inBs.length ∧
        EntryPinned ctx ms'.data.regs ∧
        JitCopyMemInv ctx buf0 (fw0.set 1 (BitVec.ofNat 64 fuel)) ms'.data.dmem) ms := by
  have hmd := (jitModuleOk_header hctx.mod_ok).2.1
  dsimp only [maxAllowedDepth] at hmd
  -- 10: MOV rbx, rdx (3 B -> 13)
  have hs0 := step_movReg64 hctx (atEntryPre0 ctx.m rfl) hpc
  rw [show jitInstrBytes (iMovReg64 .rbx .rdx) = 3 from rfl] at hs0
  refine ev_step1_bind hs0 fun m1 hm1 => ?_
  have hpc1 : m1.pc = ctx.baseAddr + Int64.ofNat 13 := by rw [hm1]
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
  have hr9_1 : m1.data.regs.get64 .r9 = BitVec.ofNat 64 fuel := by
    rw [hm1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs,
      reg64_get_set_ne _ (by decide), hr9]
  have hrbx1 : m1.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hm1]; dsimp only; rw [reg64_get_set_eq, hregs, reg64_get_set_ne _ (by decide), hrdx]
  have hrsp1 : m1.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hm1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs, reg64_get_set_eq]
  have hmem1 : JitCopyMemInv ctx buf0 fw0 m1.data.dmem := by rw [hm1]; exact hmem
  clear hm1
  -- 13: MOV rbp, rcx (3 B -> 16)
  have hs1 := step_movReg64 hctx (atEntryPre0 ctx.m rfl) hpc1
  rw [show jitInstrBytes (iMovReg64 .rbp .rcx) = 3 from rfl] at hs1
  refine ev_step1_bind hs1 fun m2 hm2 => ?_
  have hpc2 : m2.pc = ctx.baseAddr + Int64.ofNat 16 := by rw [hm2]
  have hrdi2 : m2.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi1]
  have hrsi2 : m2.data.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsi1]
  have hr8_2 : m2.data.regs.get64 .r8 = ctx.frameBase := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr8_1]
  have hr9_2 : m2.data.regs.get64 .r9 = BitVec.ofNat 64 fuel := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr9_1]
  have hrbx2 : m2.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx1]
  have hrbp2 : m2.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hm2]; dsimp only; rw [reg64_get_set_eq, hrcx1]
  have hrsp2 : m2.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsp1]
  have hmem2 : JitCopyMemInv ctx buf0 fw0 m2.data.dmem := by rw [hm2]; exact hmem1
  clear hm2
  -- 16: MOV r14, r8 (3 B -> 19)
  have hs2 := step_movReg64 hctx (atEntryPre0 ctx.m rfl) hpc2
  rw [show jitInstrBytes (iMovReg64 .r14 .r8) = 3 from rfl] at hs2
  refine ev_step1_bind hs2 fun m3 hm3 => ?_
  have hpc3 : m3.pc = ctx.baseAddr + Int64.ofNat 19 := by rw [hm3]
  have hrdi3 : m3.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi2]
  have hrsi3 : m3.data.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length := by
    rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsi2]
  have hr9_3 : m3.data.regs.get64 .r9 = BitVec.ofNat 64 fuel := by
    rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr9_2]
  have hrbx3 : m3.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx2]
  have hrbp3 : m3.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbp2]
  have hr14_3 : m3.data.regs.get64 .r14 = ctx.frameBase := by
    rw [hm3]; dsimp only; rw [reg64_get_set_eq, hr8_2]
  have hrsp3 : m3.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hm3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsp2]
  have hmem3 : JitCopyMemInv ctx buf0 fw0 m3.data.dmem := by rw [hm3]; exact hmem2
  clear hm3
  -- 19: MOV [r14 + 8], r9 (4 B -> 23): store initial runtime fuel in `fw[1]`
  have hfw1Lt : 1 < fw0.length := by
    rw [hfwLen]; unfold jitFrameBufWords; dsimp only [jitFrameHdrWords, jitFrameWords]; omega
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have hfwSep : (array64 ctx.frameBase fw0 ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq (buf0.At ctx.arenaBase) ⋆
        region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth)) (8 * (ctx.m.maxDepth + 1)) ⋆
        array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry) ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) m3.data.dmem := by
    unfold JitCopyMemInv at hmem3; sep_ac hmem3
  obtain ⟨⟨zFuel, hzFuel⟩, hstFuel⟩ :=
    mem_storeInt_array64 (BitVec.ofNat 64 fuel) (i := 1) hfw1Lt hfwSep
  have haddrFuel : m3.data.regs.get64 .r14 + BitVec.ofNat 64 8 =
      ctx.frameBase + BitVec.ofNat 64 (8 * 1) := by rw [hr14_3]
  have hs2b := step_store64 hctx (atEntryPre0 ctx.m rfl) hpc3 (by rw [haddrFuel]; exact hzFuel)
  rw [show jitInstrBytes (iStore64 .r14 .r9 8) = 4 from rfl] at hs2b
  refine ev_step1_bind hs2b fun m3b hm3b => ?_
  have hpc3b : m3b.pc = ctx.baseAddr + Int64.ofNat 23 := by rw [hm3b]
  have hregs3b : m3b.data.regs = m3.data.regs := by rw [hm3b]
  let fwFuel := fw0.set 1 (BitVec.ofNat 64 fuel)
  have hmem3b : JitCopyMemInv ctx buf0 fwFuel m3b.data.dmem := by
    rw [hm3b]; dsimp only [fwFuel]; rw [haddrFuel, hr9_3]
    unfold JitCopyMemInv; dsimp only [sp0] at hstFuel; sep_ac hstFuel
  clear hm3b
  -- 23: LEA r15, [r14 + 16] (4 B -> 27)
  have hs3 := step_leaOff64 hctx (atEntryPre0 ctx.m rfl) hpc3b
  rw [show jitInstrBytes (iLeaOff64 .r15 .r14 jitFrameHdrBytes) = 4 from rfl] at hs3
  refine ev_step1_bind hs3 fun m4 hm4 => ?_
  have hpc4 : m4.pc = ctx.baseAddr + Int64.ofNat 27 := by rw [hm4]
  have hrdi4 : m4.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs3b, hrdi3]
  have hrsi4 : m4.data.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs3b, hrsi3]
  have hrbx4 : m4.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs3b, hrbx3]
  have hrbp4 : m4.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs3b, hrbp3]
  have hr14_4 : m4.data.regs.get64 .r14 = ctx.frameBase := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs3b, hr14_3]
  have hr15_4 : m4.data.regs.get64 .r15 = ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes := by
    rw [hm4]; dsimp only; rw [reg64_get_set_eq, hregs3b, hr14_3]
  have hrsp4 : m4.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs3b, hrsp3]
  have hmem4 : JitCopyMemInv ctx buf0 fwFuel m4.data.dmem := by rw [hm4]; exact hmem3b
  clear hm4
  -- 27: MOV r12d, ctx.m.maxDepth % u32Mod (6 B -> 33)
  have hs4 := step_movImm32 hctx (atEntry27 ctx.m) hpc4
  rw [jitInstrBytes_iMovImm32_r12] at hs4
  refine ev_step1_bind hs4 fun m5 hm5 => ?_
  have hpc5 : m5.pc = ctx.baseAddr + Int64.ofNat 33 := by rw [hm5]
  have hrdi5 : m5.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi4]
  have hrsi5 : m5.data.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length := by
    rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsi4]
  have hrbx5 : m5.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx4]
  have hrbp5 : m5.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbp4]
  have hr12_5 : m5.data.regs.get64 .r12 = BitVec.ofNat 64 ctx.m.maxDepth := by
    rw [hm5]; dsimp only; rw [reg64_get_set_eq, Nat.mod_mod,
      Nat.mod_eq_of_lt (by dsimp only [u32Mod]; omega)]
  have hr14_5 : m5.data.regs.get64 .r14 = ctx.frameBase := by
    rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr14_4]
  have hr15_5 : m5.data.regs.get64 .r15 = ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes := by
    rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr15_4]
  have hrsp5 : m5.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsp4]
  have hmem5 : JitCopyMemInv ctx buf0 fwFuel m5.data.dmem := by rw [hm5]; exact hmem4
  clear hm5
  -- 33: MOV r13, rsp (3 B -> 36)
  have hs5 := step_movReg64 hctx (atEntryCopy33 ctx.m rfl) hpc5
  rw [show jitInstrBytes (iMovReg64 .r13 .rsp) = 3 from rfl] at hs5
  refine ev_step1_bind hs5 fun m6 hm6 => ?_
  have hpc6 : m6.pc = ctx.baseAddr + Int64.ofNat 36 := by rw [hm6]
  have hrdi6 : m6.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm6]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi5]
  have hpin6 : EntryPinned ctx m6.data.regs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hm6]; dsimp only)
    · rw [reg64_get_set_ne _ (by decide), hrsi5]
    · rw [reg64_get_set_ne _ (by decide), hrbx5]
    · rw [reg64_get_set_ne _ (by decide), hrbp5]
    · rw [reg64_get_set_ne _ (by decide), hr12_5]
    · rw [reg64_get_set_eq, hrsp5]
    · rw [reg64_get_set_ne _ (by decide), hr14_5]
    · rw [reg64_get_set_ne _ (by decide), hr15_5]
    · rw [reg64_get_set_ne _ (by decide), hrsp5]
  have hmem6 : JitCopyMemInv ctx buf0 fwFuel m6.data.dmem := by rw [hm6]; exact hmem5
  clear hm6
  -- 36: MOV rdx, rbx (3 B -> 39)
  have hs6 := step_movReg64 hctx (atEntryCopy33 ctx.m rfl) hpc6
  rw [show jitInstrBytes (iMovReg64 .rdx .rbx) = 3 from rfl] at hs6
  refine ev_step1_bind hs6 fun m7 hm7 => ?_
  have hpc7 : m7.pc = ctx.baseAddr + Int64.ofNat 39 := by rw [hm7]
  have hrdi7 : m7.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm7]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi6]
  have hrdx7 : m7.data.regs.get64 .rdx = ctx.arenaBase := by
    rw [hm7]; dsimp only; rw [reg64_get_set_eq, hpin6.rbx]
  have hpin7 : EntryPinned ctx m7.data.regs := by
    rw [hm7]; dsimp only; exact hpin6.set_copy (by simp)
  have hmem7 : JitCopyMemInv ctx buf0 fwFuel m7.data.dmem := by rw [hm7]; exact hmem6
  clear hm7
  -- 39: MOV rcx, rsi (3 B -> 42 = jitCopyLoopOff)
  have hs7 := step_movReg64 hctx (atEntryCopy33 ctx.m rfl) hpc7
  rw [show jitInstrBytes (iMovReg64 .rcx .rsi) = 3 from rfl] at hs7
  refine ev_step1_bind hs7 fun m8 hm8 => .done _ ?_
  refine ⟨by rw [hm8], ?_, ?_, ?_, ?_, by rw [hm8]; exact hmem7⟩
  · rw [hm8]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi7, BitVec.add_zero]
  · rw [hm8]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx7, BitVec.add_zero]
  · rw [hm8]; dsimp only; rw [reg64_get_set_eq, hpin7.rsi]
  · rw [hm8]; dsimp only; exact hpin7.set_copy (by simp)

private theorem sim_copy_input {ctx : JitCtx} (hctx : JitCtxOk ctx) {fw : List (BitVec 64)}
    {scrLen : Nat} (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen) :
    ∀ (rem idx : Nat) (buf : List UInt8) (ms : MachineState),
      idx + rem = ctx.inBs.length →
      buf.length = ctx.arenaLen →
      (∀ j < idx, buf[j]? = ctx.inBs[j]?) →
      ms.pc = ctx.baseAddr + Int64.ofNat jitCopyLoopOff →
      ms.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 idx →
      ms.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 idx →
      ms.data.regs.get64 .rcx = BitVec.ofNat 64 rem →
      EntryPinned ctx ms.data.regs →
      JitCopyMemInv ctx buf fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' =>
          ∃ buf' : List UInt8,
            buf'.length = ctx.arenaLen ∧
            (∀ j < ctx.inBs.length, buf'[j]? = ctx.inBs[j]?) ∧
            ms'.pc = ctx.baseAddr + Int64.ofNat jitZeroSetupOff ∧
            ms'.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 ctx.inBs.length ∧
            EntryPinned ctx ms'.data.regs ∧
            JitCopyMemInv ctx buf' fw ms'.data.dmem) ms := by
  have hat42 : AtByteOff (lowerMod ctx.m) 0 42 (iCmpImm0 .rcx) := atEntryCopy33 ctx.m rfl
  have hat46 : AtByteOff (lowerMod ctx.m) 0 46 (iJccRel .z jitZeroSetupOff) :=
    atEntryCopy33 ctx.m rfl
  have hat52 : AtByteOff (lowerMod ctx.m) 0 52 (iLoad8Z .rax .rdi 0) := atEntryCopy33 ctx.m rfl
  have hat56 : AtByteOff (lowerMod ctx.m) 0 56 (iStore8 .rdx .rax 0) := atEntryCopy33 ctx.m rfl
  have hat58 : AtByteOff (lowerMod ctx.m) 0 58 (iAddImm64 .rdi 1) := atEntryCopy33 ctx.m rfl
  have hat62 : AtByteOff (lowerMod ctx.m) 0 62 (iAddImm64 .rdx 1) := atEntryCopy33 ctx.m rfl
  have hat66 : AtByteOff (lowerMod ctx.m) 0 66 (iSubImm64 .rcx 1) := atEntryCopy33 ctx.m rfl
  have hat70 : AtByteOff (lowerMod ctx.m) 0 70 (iJmpRel 70 jitCopyLoopOff) :=
    atEntryCopy33 ctx.m rfl
  intro rem
  induction rem with
  | zero =>
    intro idx buf ms hsum hbufLen hpre hpc _ hrdx hrcx hpin hmem
    have hidxEq : idx = ctx.inBs.length := by omega
    subst hidxEq
    have hs42 := step_cmpImm0 hctx hat42 hpc
    rw [show jitInstrBytes (iCmpImm0 .rcx) = 4 from rfl] at hs42
    refine ev_step1 hs42 ?_
    have hs46 := step_jccRel hctx hat46
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat 46 }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = true := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]; decide
    rw [hzf] at hs46; simp only [↓reduceIte] at hs46
    exact ev_step1 hs46 (.done _ ⟨buf, hbufLen, hpre, rfl, hrdx, hpin, hmem⟩)
  | succ rem' ih =>
    intro idx buf ms hsum hbufLen hpre hpc hrdi hrdx hrcx hpin hmem
    have hinLt : idx < ctx.inBs.length := by omega
    have hbufIdxLt : idx < buf.length := by omega
    have hremLt : rem' + 1 < 2 ^ 64 := by
      have hi := hctx.in_le; dsimp only [maxBufLen] at hi; omega
    -- 42: CMP rcx, 0 (4 B -> 46)
    have hs42 := step_cmpImm0 hctx hat42 hpc
    rw [show jitInstrBytes (iCmpImm0 .rcx) = 4 from rfl] at hs42
    refine ev_step1 hs42 ?_
    -- 46: JZ 75 (not taken, 6 B -> 52)
    have hs46 := step_jccRel hctx hat46
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat 46 }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = false := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]
      apply decide_eq_false
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at hn; omega
    rw [hzf, jitInstrBytes_iJccRel] at hs46
    simp only [Bool.false_eq_true, ↓reduceIte] at hs46
    refine ev_step1 hs46 ?_
    let ms0 : MachineState :=
      { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
        pc := ctx.baseAddr + Int64.ofNat 52 }
    -- 52: MOVZX rax, byte ptr [rdi + 0] (4 B -> 56)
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
            region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth))
              (8 * (ctx.m.maxDepth + 1)) ⋆
            array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry) ⋆
            cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) ms.data.dmem := by
        unfold JitCopyMemInv at hmem; sep_ac hmem
      have hl := mem_loadInt_bytes_slice (addr := idx) (w := 1) hinSz (by omega) h1
      rwa [hsliceIn] at hl
    have hrdi0 : ms0.data.regs.get64 .rdi + BitVec.ofNat 64 0 = ctx.inPtr + BitVec.ofNat 64 idx :=
      by dsimp only [ms0]; rw [hrdi, BitVec.add_zero]
    have hs52 := step_load8Z hctx hat52 (ms := ms0) rfl (by rw [hrdi0]; exact hldIn)
    rw [show jitInstrBytes (iLoad8Z .rax .rdi 0) = 4 from rfl] at hs52
    refine ev_step1_bind hs52 fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 56 := by rw [hms1]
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
    have hpin1 : EntryPinned ctx ms1.data.regs := by
      rw [hms1]; dsimp only [ms0]; exact hpin.set_copy (by simp)
    have hmem1 : JitCopyMemInv ctx buf fw ms1.data.dmem := by rw [hms1]; exact hmem
    clear hms1
    -- 56: MOV byte ptr [rdx + 0], al (2 B -> 58)
    have hbufSz : buf.length ≤ 2 ^ 64 := by
      have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
    have hbufSep : (Eq (buf.At ctx.arenaBase) ⋆
        (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
          region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth))
            (8 * (ctx.m.maxDepth + 1)) ⋆
          array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry) ⋆
          cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) ms1.data.dmem := by
      unfold JitCopyMemInv at hmem1; sep_ac hmem1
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
    have hs56 := step_store8 hctx hat56 hpc1 (by rw [hrdx0]; exact hldBuf)
    rw [show jitInstrBytes (iStore8 .rdx .rax 0) = 2 from rfl] at hs56
    refine ev_step1_bind hs56 fun ms2 hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 58 := by rw [hms2]
    have hregs2 : ms2.data.regs = ms1.data.regs := by rw [hms2]
    have hmem2 : JitCopyMemInv ctx (buf.set idx b) fw ms2.data.dmem := by
      rw [hms2]; dsimp only; rw [hrdx0, hrax1, htake8]
      unfold JitCopyMemInv; dsimp only [sp0] at hstBuf; sep_ac hstBuf
    clear hms2
    -- 58: ADD rdi, 1 (4 B -> 62)
    have hs58 := step_addImm64 hctx hat58 hpc2
    rw [show jitInstrBytes (iAddImm64 .rdi 1) = 4 from rfl] at hs58
    refine ev_step1_flags_bind hs58 fun ms3 _ hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat 62 := by rw [hms3]
    have hrdi3 : ms3.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 (idx + 1) := by
      rw [hms3]; dsimp only
      rw [reg64_get_set_eq, hregs2, hrdi1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrdx3 : ms3.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 idx := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs2, hrdx1]
    have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 (rem' + 1) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs2, hrcx1]
    have hpin3 : EntryPinned ctx ms3.data.regs := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hpin1.set_copy (by simp)
    have hmem3 : JitCopyMemInv ctx (buf.set idx b) fw ms3.data.dmem := by rw [hms3]; exact hmem2
    clear hms3
    -- 62: ADD rdx, 1 (4 B -> 66)
    have hs62 := step_addImm64 hctx hat62 hpc3
    rw [show jitInstrBytes (iAddImm64 .rdx 1) = 4 from rfl] at hs62
    refine ev_step1_flags_bind hs62 fun ms4 _ hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat 66 := by rw [hms4]
    have hrdi4 : ms4.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 (idx + 1) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi3]
    have hrdx4 : ms4.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 (idx + 1) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_eq, hrdx3, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrcx4 : ms4.data.regs.get64 .rcx = BitVec.ofNat 64 (rem' + 1) := by
      rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx3]
    have hpin4 : EntryPinned ctx ms4.data.regs := by
      rw [hms4]; dsimp only; exact hpin3.set_copy (by simp)
    have hmem4 : JitCopyMemInv ctx (buf.set idx b) fw ms4.data.dmem := by rw [hms4]; exact hmem3
    clear hms4
    -- 66: SUB rcx, 1 (4 B -> 70)
    have hs66 := step_subImm64 hctx hat66 hpc4
    rw [show jitInstrBytes (iSubImm64 .rcx 1) = 4 from rfl] at hs66
    refine ev_step1_flags_bind hs66 fun ms5 _ hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat 70 := by rw [hms5]
    have hrdi5 : ms5.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 (idx + 1) := by
      rw [hms5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi4]
    have hrdx5 : ms5.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 (idx + 1) := by
      rw [hms5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx4]
    have hrcx5 : ms5.data.regs.get64 .rcx = BitVec.ofNat 64 rem' := by
      rw [hms5]; dsimp only; rw [reg64_get_set_eq, hrcx4, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hpin5 : EntryPinned ctx ms5.data.regs := by
      rw [hms5]; dsimp only; exact hpin4.set_copy (by simp)
    have hmem5 : JitCopyMemInv ctx (buf.set idx b) fw ms5.data.dmem := by rw [hms5]; exact hmem4
    clear hms5
    -- 70: JMP jitCopyLoopOff
    refine ev_step1 (step_jmpRel hctx hat70 hpc5) ?_
    refine ih (idx + 1) (buf.set idx b)
      { data := ms5.data, pc := ctx.baseAddr + Int64.ofNat jitCopyLoopOff }
      (by omega) (by rw [List.length_set]; exact hbufLen) ?_ rfl
      hrdi5 hrdx5 hrcx5 hpin5 hmem5
    intro j hj
    by_cases hjeq : j = idx
    · subst hjeq
      rw [List.getElem?_set_self hbufIdxLt, List.getElem?_eq_getElem hinLt]
    · rw [List.getElem?_set_ne (by omega)]; exact hpre j (by omega)

/-- Wave 1 P0-6 dirty-arena tail-zeroing loop (`86..110`): zeroes `[inLen .. arenaLen)` independent
of initial arena contents. -/
private theorem sim_zero_tail_loop {ctx : JitCtx} (hctx : JitCtxOk ctx) {fw : List (BitVec 64)}
    {scrLen : Nat} (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen) :
    ∀ (rem idx : Nat) (buf : List UInt8) (ms : MachineState),
      idx + rem = ctx.arenaLen →
      ctx.inBs.length ≤ idx →
      buf.length = ctx.arenaLen →
      (∀ j < ctx.inBs.length, buf[j]? = ctx.inBs[j]?) →
      (∀ j, ctx.inBs.length ≤ j → j < idx → buf[j]? = some 0) →
      ms.pc = ctx.baseAddr + Int64.ofNat jitZeroLoopOff →
      ms.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 idx →
      ms.data.regs.get64 .rcx = BitVec.ofNat 64 rem →
      ms.data.regs.get64 .rax = 0#64 →
      EntryPinned ctx ms.data.regs →
      JitCopyMemInv ctx buf fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' =>
          ms'.pc = ctx.baseAddr + Int64.ofNat jitAbiInitOff ∧
          EntryPinned ctx ms'.data.regs ∧
          JitCopyMemInv ctx (ctx.inBs ++ List.replicate (ctx.m.outLen + scrLen) 0) fw
            ms'.data.dmem) ms := by
  have hat86 : AtByteOff (lowerMod ctx.m) 0 86 (iCmpImm0 .rcx) := atEntryCopy33 ctx.m rfl
  have hat90 : AtByteOff (lowerMod ctx.m) 0 90 (iJccRel .z jitAbiInitOff) :=
    atEntryCopy33 ctx.m rfl
  have hat96 : AtByteOff (lowerMod ctx.m) 0 96 (iStore8 .rdx .rax 0) := atEntryCopy33 ctx.m rfl
  have hat98 : AtByteOff (lowerMod ctx.m) 0 98 (iAddImm64 .rdx 1) := atEntryCopy33 ctx.m rfl
  have hat102 : AtByteOff (lowerMod ctx.m) 0 102 (iSubImm64 .rcx 1) := atEntryCopy33 ctx.m rfl
  have hat106 : AtByteOff (lowerMod ctx.m) 0 106 (iJmpRel 106 jitZeroLoopOff) :=
    atEntryCopy33 ctx.m rfl
  intro rem
  induction rem with
  | zero =>
    intro idx buf ms hsum hge hbufLen hpre hzero hpc _ hrcx _ hpin hmem
    have hs86 := step_cmpImm0 hctx hat86 hpc
    rw [show jitInstrBytes (iCmpImm0 .rcx) = 4 from rfl] at hs86
    refine ev_step1 hs86 ?_
    have hs90 := step_jccRel hctx hat90
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat 90 }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = true := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]; decide
    rw [hzf] at hs90; simp only [↓reduceIte] at hs90
    have hbufEq : buf = ctx.inBs ++ List.replicate (ctx.m.outLen + scrLen) 0 := by
      apply List.ext_getElem
      · simp [hbufLen, harenaEq]; omega
      · intro j hj1 hj2
        by_cases hlt : j < ctx.inBs.length
        · have hp := hpre j hlt
          rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlt] at hp
          rw [Option.some.inj hp, List.getElem_append_left hlt]
        · have hz' := hzero j (by omega) (by omega)
          rw [List.getElem?_eq_getElem hj1] at hz'
          rw [Option.some.inj hz', List.getElem_append_right (by omega), List.getElem_replicate]
    rw [hbufEq] at hmem
    exact ev_step1 hs90 (.done _ ⟨rfl, hpin, hmem⟩)
  | succ rem' ih =>
    intro idx buf ms hsum hge hbufLen hpre hzero hpc hrdx hrcx hrax hpin hmem
    have hbufIdxLt : idx < buf.length := by omega
    have hremLt : rem' + 1 < 2 ^ 64 := by
      have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
    -- 86: CMP rcx, 0 (4 B -> 90)
    have hs86 := step_cmpImm0 hctx hat86 hpc
    rw [show jitInstrBytes (iCmpImm0 .rcx) = 4 from rfl] at hs86
    refine ev_step1 hs86 ?_
    -- 90: JZ 111 (not taken, 6 B -> 96)
    have hs90 := step_jccRel hctx hat90
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat 90 }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = false := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]
      apply decide_eq_false
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at hn; omega
    rw [hzf, jitInstrBytes_iJccRel] at hs90
    simp only [Bool.false_eq_true, ↓reduceIte] at hs90
    refine ev_step1 hs90 ?_
    let ms0 : MachineState :=
      { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
        pc := ctx.baseAddr + Int64.ofNat 96 }
    -- 96: MOV byte ptr [rdx + 0], al (2 B -> 98)
    let sp0 := ctx.sEntry.regs.get64 .rsp
    have hbufSz : buf.length ≤ 2 ^ 64 := by
      have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
    have hbufSep : (Eq (buf.At ctx.arenaBase) ⋆
        (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
          region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth))
            (8 * (ctx.m.maxDepth + 1)) ⋆
          array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) (savedStackWords ctx.sEntry) ⋆
          cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) ms0.data.dmem := by
      unfold JitCopyMemInv at hmem; sep_ac hmem
    obtain ⟨hldBuf, hstBuf⟩ :=
      mem_storeInt_bytes_slice (addr := idx) (w := 1) (0 : UInt8).toBitVec.toInt hbufSz (by omega)
        hbufSep
    rw [memToBytes_set_u8 buf idx (0 : UInt8) hbufIdxLt] at hstBuf
    have hrdx0 : ms0.data.regs.get64 .rdx + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 idx := by dsimp only [ms0]; rw [hrdx, BitVec.add_zero]
    have hs96 := step_store8 hctx hat96 (ms := ms0) rfl (by rw [hrdx0]; exact hldBuf)
    rw [show jitInstrBytes (iStore8 .rdx .rax 0) = 2 from rfl] at hs96
    refine ev_step1_bind hs96 fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 98 := by rw [hms1]
    have hregs1 : ms1.data.regs = ms.data.regs := by rw [hms1]
    have hmem1 : JitCopyMemInv ctx (buf.set idx 0) fw ms1.data.dmem := by
      rw [hms1]; dsimp only [ms0]; rw [hrdx0, hrax]
      have h0t : (0#64 : BitVec 64).take 8 = (0 : UInt8).toBitVec := rfl
      rw [h0t]; unfold JitCopyMemInv; dsimp only [sp0] at hstBuf; sep_ac hstBuf
    clear hms1
    -- 98: ADD rdx, 1 (4 B -> 102)
    have hs98 := step_addImm64 hctx hat98 hpc1
    rw [show jitInstrBytes (iAddImm64 .rdx 1) = 4 from rfl] at hs98
    refine ev_step1_flags_bind hs98 fun ms2 _ hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 102 := by rw [hms2]
    have hrdx2 : ms2.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 (idx + 1) := by
      rw [hms2]; dsimp only
      rw [reg64_get_set_eq, hregs1, hrdx, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrcx2 : ms2.data.regs.get64 .rcx = BitVec.ofNat 64 (rem' + 1) := by
      rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs1, hrcx]
    have hrax2 : ms2.data.regs.get64 .rax = 0#64 := by
      rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs1, hrax]
    have hpin2 : EntryPinned ctx ms2.data.regs := by
      rw [hms2]; dsimp only; rw [hregs1]; exact hpin.set_copy (by simp)
    have hmem2 : JitCopyMemInv ctx (buf.set idx 0) fw ms2.data.dmem := by rw [hms2]; exact hmem1
    clear hms2
    -- 102: SUB rcx, 1 (4 B -> 106)
    have hs102 := step_subImm64 hctx hat102 hpc2
    rw [show jitInstrBytes (iSubImm64 .rcx 1) = 4 from rfl] at hs102
    refine ev_step1_flags_bind hs102 fun ms3 _ hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat 106 := by rw [hms3]
    have hrdx3 : ms3.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 (idx + 1) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx2]
    have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 rem' := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq, hrcx2, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hrax3 : ms3.data.regs.get64 .rax = 0#64 := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax2]
    have hpin3 : EntryPinned ctx ms3.data.regs := by
      rw [hms3]; dsimp only; exact hpin2.set_copy (by simp)
    have hmem3 : JitCopyMemInv ctx (buf.set idx 0) fw ms3.data.dmem := by rw [hms3]; exact hmem2
    clear hms3
    -- 106: JMP jitZeroLoopOff
    refine ev_step1 (step_jmpRel hctx hat106 hpc3) ?_
    refine ih (idx + 1) (buf.set idx 0)
      { data := ms3.data, pc := ctx.baseAddr + Int64.ofNat jitZeroLoopOff }
      (by omega) (by omega) (by rw [List.length_set]; exact hbufLen) ?_ ?_ rfl
      hrdx3 hrcx3 hrax3 hpin3 hmem3
    · intro j hj
      rw [List.getElem?_set_ne (by omega)]; exact hpre j hj
    · intro j hj1 hj2
      by_cases hjeq : j = idx
      · subst hjeq; rw [List.getElem?_set_self hbufIdxLt]
      · rw [List.getElem?_set_ne (by omega)]; exact hzero j hj1 (by omega)

/-- Setup (`75..85`) + dirty-arena tail-zeroing loop (`86..110`) -> `jitAbiInitOff = 111`. -/
private theorem sim_zero_tail {ctx : JitCtx} (hctx : JitCtxOk ctx) {fw : List (BitVec 64)}
    {scrLen : Nat} {buf : List UInt8} {ms : MachineState}
    (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen)
    (hbufLen : buf.length = ctx.arenaLen)
    (hpre : ∀ j < ctx.inBs.length, buf[j]? = ctx.inBs[j]?)
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat jitZeroSetupOff)
    (hrdx : ms.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 ctx.inBs.length)
    (hpin : EntryPinned ctx ms.data.regs)
    (hmem : JitCopyMemInv ctx buf fw ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (fun ms' =>
        ms'.pc = ctx.baseAddr + Int64.ofNat jitAbiInitOff ∧
        EntryPinned ctx ms'.data.regs ∧
        JitCopyMemInv ctx (ctx.inBs ++ List.replicate (ctx.m.outLen + scrLen) 0) fw
          ms'.data.dmem) ms := by
  -- 75: MOV rcx, rbp (3 B -> 78)
  have hs75 := step_movReg64 hctx (atEntryCopy33 ctx.m rfl) hpc
  rw [show jitInstrBytes (iMovReg64 .rcx .rbp) = 3 from rfl] at hs75
  refine ev_step1_bind hs75 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 78 := by rw [hms1]
  have hrdx1 : ms1.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 ctx.inBs.length := by
    rw [hms1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx]
  have hrcx1 : ms1.data.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hms1]; dsimp only; rw [reg64_get_set_eq, hpin.rbp]
  have hpin1 : EntryPinned ctx ms1.data.regs := by
    rw [hms1]; dsimp only; exact hpin.set_copy (by simp)
  have hmem1 : JitCopyMemInv ctx buf fw ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  -- 78: SUB rcx, rsi (3 B -> 81)
  have hs78 := step_subReg64 hctx (atEntryCopy33 ctx.m rfl) hpc1
  rw [show jitInstrBytes (iSubReg64 .rcx .rsi) = 3 from rfl] at hs78
  refine ev_step1_bind hs78 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 81 := by rw [hms2]
  have hrdx2 : ms2.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 ctx.inBs.length := by
    rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx1]
  have hrcx2 : ms2.data.regs.get64 .rcx = BitVec.ofNat 64 (ctx.m.outLen + scrLen) := by
    rw [hms2]; dsimp only; rw [reg64_get_set_eq, hrcx1, hpin1.rsi, harenaEq, Nat.add_assoc,
      BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have hpin2 : EntryPinned ctx ms2.data.regs := by
    rw [hms2]; dsimp only; exact hpin1.set_copy (by simp)
  have hmem2 : JitCopyMemInv ctx buf fw ms2.data.dmem := by rw [hms2]; exact hmem1
  clear hms2
  -- 81: MOV eax, 0 (5 B -> 86 = jitZeroLoopOff)
  have hs81 := step_movImm32 hctx (atEntryCopy33 ctx.m rfl) hpc2
  rw [show jitInstrBytes (iMovImm32 .rax 0) = 5 from rfl] at hs81
  refine ev_step1_bind hs81 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat jitZeroLoopOff := by rw [hms3]
  have hrdx3 : ms3.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 ctx.inBs.length := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdx2]
  have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 (ctx.m.outLen + scrLen) := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx2]
  have hrax3 : ms3.data.regs.get64 .rax = 0#64 := by
    rw [hms3]; dsimp only; rw [reg64_get_set_eq]; rfl
  have hpin3 : EntryPinned ctx ms3.data.regs := by
    rw [hms3]; dsimp only; exact hpin2.set_copy (by simp)
  have hmem3 : JitCopyMemInv ctx buf fw ms3.data.dmem := by rw [hms3]; exact hmem2
  clear hms3
  exact sim_zero_tail_loop hctx harenaEq (ctx.m.outLen + scrLen) ctx.inBs.length buf ms3
    (by omega) (Nat.le_refl _) hbufLen hpre (fun _ h1 h2 => by omega)
    hpc3 hrdx3 hrcx3 hrax3 hpin3 hmem3

private theorem sim_init_abi_and_call {ctx : JitCtx} (hctx : JitCtxOk ctx) {scrLen fuel : Nat}
    {st0 : ExecState} {fn0 : FlatFn0} {rest : List FlatFn0} {fw0 : List (BitVec 64)}
    {ms : MachineState}
    (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen)
    (hfs : ctx.m.fns = fn0 :: rest)
    (hinit : initState ctx.m (encodeBytesU8 ctx.inBs) scrLen = some (st0, ctx.inBs.length))
    (hfn0Idx : st0.fnIdx = 0) (hpc0 : st0.pc = 0) (hfr0 : st0.frames = [])
    (hdep0 : st0.remDepth = ctx.m.maxDepth)
    (hregs0 : st0.regs =
      [0, ctx.inBs.length, ctx.inBs.length, ctx.m.outLen, ctx.inBs.length + ctx.m.outLen, scrLen] ++
      List.replicate (fn0.numRegs - abiNumArgs) 0)
    (hmemLen0 : st0.mem.length = ctx.arenaLen)
    (hfuelLt : fuel < u64Mod)
    (hfwLen : fw0.length = jitFrameBufWords ctx.m.maxDepth)
    (hfwFuel : fw0[1]? = some (BitVec.ofNat 64 fuel))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat jitAbiInitOff)
    (hpin : EntryPinned ctx ms.data.regs)
    (hmem : JitMemInv ctx st0.mem fw0 (ctx.m.maxDepth + 1) [] ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (JitStateInv ctx st0 fuel) ms := by
  have hslotLt : ∀ r < 6, 2 + r < fw0.length := by
    intro r hr; rw [hfwLen]; unfold jitFrameBufWords; dsimp only [jitFrameHdrWords, jitFrameWords]
    omega
  have hr15Slot : ∀ (regs : Reg64s) (r : Nat),
      regs.get64 .r15 = ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes →
      regs.get64 .r15 + BitVec.ofNat 64 (8 * r) =
        ctx.frameBase + BitVec.ofNat 64 (8 * (2 + r)) := by
    intro regs r h15; rw [h15]
    simpa [jitFrameHdrWords, jitFrameWords, jitFrameHdrBytes, jitFrameBytes] using
      frameSlot_addr ctx.frameBase 0 r
  -- 111: MOV qword ptr [r15 + 0], 0 (7 B -> 118)
  obtain ⟨⟨z0, hz0⟩, hst0⟩ := jitMemInv_store_frame (idx := 2) 0#64 hmem (hslotLt 0 (by decide))
  have hs111 := step_storeImm64 hctx (atEntryCopy33 ctx.m rfl) hpc
    (by rw [hr15Slot _ 0 hpin.r15]; exact hz0)
  rw [show jitInstrBytes (iStoreImm64 .r15 0 0) = 7 from rfl] at hs111
  refine ev_step1_bind hs111 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 118 := by rw [hms1]
  have hpin1 : EntryPinned ctx ms1.data.regs := by rw [hms1]; exact hpin
  let fw1 := fw0.set 2 0#64
  have hmem1 : JitMemInv ctx st0.mem fw1 (ctx.m.maxDepth + 1) [] ms1.data.dmem := by
    rw [hms1]; dsimp only; rw [hr15Slot _ 0 hpin.r15]; exact hst0
  clear hms1
  -- 118: MOV [r15 + 8], rsi (4 B -> 122)
  obtain ⟨⟨z1, hz1⟩, hst1⟩ := jitMemInv_store_frame (idx := 3)
    (BitVec.ofNat 64 ctx.inBs.length) hmem1 (by simp [fw1]; exact hslotLt 1 (by decide))
  have hs118 := step_store64 hctx (atEntryCopy33 ctx.m rfl) hpc1
    (by rw [hr15Slot _ 1 hpin1.r15]; exact hz1)
  rw [show jitInstrBytes (iStore64 .r15 .rsi 8) = 4 from rfl] at hs118
  refine ev_step1_bind hs118 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 122 := by rw [hms2]
  have hpin2 : EntryPinned ctx ms2.data.regs := by rw [hms2]; exact hpin1
  let fw2 := fw1.set 3 (BitVec.ofNat 64 ctx.inBs.length)
  have hmem2 : JitMemInv ctx st0.mem fw2 (ctx.m.maxDepth + 1) [] ms2.data.dmem := by
    rw [hms2]; dsimp only; rw [hr15Slot _ 1 hpin1.r15, hpin1.rsi]; exact hst1
  clear hms2
  -- 122: MOV [r15 + 16], rsi (4 B -> 126)
  obtain ⟨⟨z2, hz2⟩, hst2⟩ := jitMemInv_store_frame (idx := 4)
    (BitVec.ofNat 64 ctx.inBs.length) hmem2 (by simp [fw2, fw1]; exact hslotLt 2 (by decide))
  have hs122 := step_store64 hctx (atEntryCopy33 ctx.m rfl) hpc2
    (by rw [hr15Slot _ 2 hpin2.r15]; exact hz2)
  rw [show jitInstrBytes (iStore64 .r15 .rsi 16) = 4 from rfl] at hs122
  refine ev_step1_bind hs122 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat 126 := by rw [hms3]
  have hpin3 : EntryPinned ctx ms3.data.regs := by rw [hms3]; exact hpin2
  let fw3 := fw2.set 4 (BitVec.ofNat 64 ctx.inBs.length)
  have hmem3 : JitMemInv ctx st0.mem fw3 (ctx.m.maxDepth + 1) [] ms3.data.dmem := by
    rw [hms3]; dsimp only; rw [hr15Slot _ 2 hpin2.r15, hpin2.rsi]; exact hst2
  clear hms3
  -- 126: MOV eax, ctx.m.outLen % u32Mod (5 B -> 131)
  have houtLt : ctx.m.outLen < u32Mod := by
    have h1 := hctx.in_out_le; have h2 := hctx.arena_le
    dsimp only [maxArenaLen, u32Mod] at h2 ⊢; omega
  have hs126 := step_movImm32 hctx (atEntry126 ctx.m) hpc3
  rw [jitInstrBytes_iMovImm32_rax] at hs126
  refine ev_step1_bind hs126 fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat 131 := by rw [hms4]
  have hrax4 : ms4.data.regs.get64 .rax = BitVec.ofNat 64 ctx.m.outLen := by
    rw [hms4]; dsimp only; rw [reg64_get_set_eq, Nat.mod_mod, Nat.mod_eq_of_lt houtLt]
  have hpin4 : EntryPinned ctx ms4.data.regs := by
    rw [hms4]; dsimp only; exact hpin3.set_copy (by simp)
  have hmem4 : JitMemInv ctx st0.mem fw3 (ctx.m.maxDepth + 1) [] ms4.data.dmem := by
    rw [hms4]; exact hmem3
  clear hms4
  -- 131: MOV [r15 + 24], rax (4 B -> 135)
  obtain ⟨⟨z3, hz3⟩, hst3⟩ := jitMemInv_store_frame (idx := 5)
    (BitVec.ofNat 64 ctx.m.outLen) hmem4 (by simp [fw3, fw2, fw1]; exact hslotLt 3 (by decide))
  have hs131 := step_store64 hctx (atEntryAbi131 ctx.m rfl) hpc4
    (by rw [hr15Slot _ 3 hpin4.r15]; exact hz3)
  rw [show jitInstrBytes (iStore64 .r15 .rax 24) = 4 from rfl] at hs131
  refine ev_step1_bind hs131 fun ms5 hms5 => ?_
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat 135 := by rw [hms5]
  have hrax5 : ms5.data.regs.get64 .rax = BitVec.ofNat 64 ctx.m.outLen := by
    rw [hms5]; exact hrax4
  have hpin5 : EntryPinned ctx ms5.data.regs := by rw [hms5]; exact hpin4
  let fw4 := fw3.set 5 (BitVec.ofNat 64 ctx.m.outLen)
  have hmem5 : JitMemInv ctx st0.mem fw4 (ctx.m.maxDepth + 1) [] ms5.data.dmem := by
    rw [hms5]; dsimp only; rw [hr15Slot _ 3 hpin4.r15, hrax4]; exact hst3
  clear hms5
  -- 135: ADD rax, rsi (3 B -> 138)
  have hs135 := step_addReg64 hctx (atEntryAbi131 ctx.m rfl) hpc5
  rw [show jitInstrBytes (iAddReg64 .rax .rsi) = 3 from rfl] at hs135
  refine ev_step1_flags_bind hs135 fun ms6 _ hms6 => ?_
  have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat 138 := by rw [hms6]
  have hrax6 : ms6.data.regs.get64 .rax = BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen) := by
    rw [hms6]; dsimp only; rw [reg64_get_set_eq, hrax5, hpin5.rsi, ← BitVec.ofNat_add, Nat.add_comm]
  have hpin6 : EntryPinned ctx ms6.data.regs := by
    rw [hms6]; dsimp only; exact hpin5.set_copy (by simp)
  have hmem6 : JitMemInv ctx st0.mem fw4 (ctx.m.maxDepth + 1) [] ms6.data.dmem := by
    rw [hms6]; exact hmem5
  clear hms6
  -- 138: MOV [r15 + 32], rax (4 B -> 142)
  obtain ⟨⟨z4, hz4⟩, hst4⟩ := jitMemInv_store_frame (idx := 6)
    (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen)) hmem6
    (by simp [fw4, fw3, fw2, fw1]; exact hslotLt 4 (by decide))
  have hs138 := step_store64 hctx (atEntryAbi131 ctx.m rfl) hpc6
    (by rw [hr15Slot _ 4 hpin6.r15]; exact hz4)
  rw [show jitInstrBytes (iStore64 .r15 .rax 32) = 4 from rfl] at hs138
  refine ev_step1_bind hs138 fun ms7 hms7 => ?_
  have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat 142 := by rw [hms7]
  have hrax7 : ms7.data.regs.get64 .rax = BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen) := by
    rw [hms7]; exact hrax6
  have hpin7 : EntryPinned ctx ms7.data.regs := by rw [hms7]; exact hpin6
  let fw5 := fw4.set 6 (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen))
  have hmem7 : JitMemInv ctx st0.mem fw5 (ctx.m.maxDepth + 1) [] ms7.data.dmem := by
    rw [hms7]; dsimp only; rw [hr15Slot _ 4 hpin6.r15, hrax6]; exact hst4
  clear hms7
  -- 142: MOV rdx, rbp (3 B -> 145)
  have hs142 := step_movReg64 hctx (atEntryAbi131 ctx.m rfl) hpc7
  rw [show jitInstrBytes (iMovReg64 .rdx .rbp) = 3 from rfl] at hs142
  refine ev_step1_bind hs142 fun ms8 hms8 => ?_
  have hpc8 : ms8.pc = ctx.baseAddr + Int64.ofNat 145 := by rw [hms8]
  have hrax8 : ms8.data.regs.get64 .rax = BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen) := by
    rw [hms8]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax7]
  have hrdx8 : ms8.data.regs.get64 .rdx = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hms8]; dsimp only; rw [reg64_get_set_eq, hpin7.rbp]
  have hpin8 : EntryPinned ctx ms8.data.regs := by
    rw [hms8]; dsimp only; exact hpin7.set_copy (by simp)
  have hmem8 : JitMemInv ctx st0.mem fw5 (ctx.m.maxDepth + 1) [] ms8.data.dmem := by
    rw [hms8]; exact hmem7
  clear hms8
  -- 145: SUB rdx, rax (3 B -> 148)
  have hs145 := step_subReg64 hctx (atEntryAbi131 ctx.m rfl) hpc8
  rw [show jitInstrBytes (iSubReg64 .rdx .rax) = 3 from rfl] at hs145
  refine ev_step1_bind hs145 fun ms9 hms9 => ?_
  have hpc9 : ms9.pc = ctx.baseAddr + Int64.ofNat 148 := by rw [hms9]
  have hrdx9 : ms9.data.regs.get64 .rdx = BitVec.ofNat 64 scrLen := by
    rw [hms9]; dsimp only; rw [reg64_get_set_eq, hrdx8, hrax8]
    rw [harenaEq, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have hpin9 : EntryPinned ctx ms9.data.regs := by
    rw [hms9]; dsimp only; exact hpin8.set_copy (by simp)
  have hmem9 : JitMemInv ctx st0.mem fw5 (ctx.m.maxDepth + 1) [] ms9.data.dmem := by
    rw [hms9]; exact hmem8
  clear hms9
  -- 148: MOV [r15 + 40], rdx (4 B -> 152)
  obtain ⟨⟨z5, hz5⟩, hst5⟩ := jitMemInv_store_frame (idx := 7) (BitVec.ofNat 64 scrLen) hmem9
    (by simp [fw5, fw4, fw3, fw2, fw1]; exact hslotLt 5 (by decide))
  have hs148 := step_store64 hctx (atEntryAbi131 ctx.m rfl) hpc9
    (by rw [hr15Slot _ 5 hpin9.r15]; exact hz5)
  rw [show jitInstrBytes (iStore64 .r15 .rdx 40) = 4 from rfl] at hs148
  refine ev_step1_bind hs148 fun ms10 hms10 => ?_
  have hpc10 : ms10.pc = ctx.baseAddr + Int64.ofNat 152 := by rw [hms10]
  have hpin10 : EntryPinned ctx ms10.data.regs := by rw [hms10]; exact hpin9
  let fw6 := fw5.set 7 (BitVec.ofNat 64 scrLen)
  have hmem10 : JitMemInv ctx st0.mem fw6 (ctx.m.maxDepth + 1) [] ms10.data.dmem := by
    rw [hms10]; dsimp only; rw [hr15Slot _ 5 hpin9.r15, hrdx9]; exact hst5
  clear hms10
  -- 152: CALL jitEntryStubBytes (pushes jitOkOff = 157, jumps to fnStartOff ctx.m 0)
  let raOk := (ctx.baseAddr + Int64.ofNat jitOkOff).toBitVec
  obtain ⟨⟨zPush, hzPush⟩, hmemPushed⟩ := jitMemInv_push_ra hctx raOk (by simp) hmem10
  have hrspSub : ms10.data.regs.get64 .rsp - 8#64 =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (0 + 1)) := by
    rw [hpin10.rsp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, jitSavedRegsBytes]
    have := (ctx.sEntry.regs.get64 .rsp).isLt; dsimp only [Width.bits]; omega
  have hs152 := step_callRel hctx (atEntryAbi131 ctx.m rfl) hpc10 (by rw [hrspSub]; exact hzPush)
  refine ev_step1_bind hs152 fun ms11 hms11 => ?_
  have hfn0Start : fnStartOff ctx.m 0 = jitEntryStubBytes := by
    unfold fnStartOff; rw [hfs]; rfl
  have hfn0Get : getFn? ctx.m.fns st0.fnIdx = some fn0 := by rw [hfn0Idx, hfs]; rfl
  have ⟨_, _, fn0', rest', hfs', hna0, _⟩ := jitModuleOk_header hctx.mod_ok
  rw [hfs] at hfs'; cases hfs'
  have hregsTake : st0.regs =
      st0.regs.take fn0.numArgs ++ List.replicate (fn0.numRegs - fn0.numArgs) 0 := by
    rw [hna0, hregs0]
    have h6 : ([0, ctx.inBs.length, ctx.inBs.length, ctx.m.outLen,
        ctx.inBs.length + ctx.m.outLen, scrLen] : List Nat).length = abiNumArgs := rfl
    rw [List.take_append_of_le_length (by rw [h6]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [h6]; exact Nat.le_refl _)]
  have hfw6Len : fw6.length = jitFrameBufWords ctx.m.maxDepth := by
    simp [fw6, fw5, fw4, fw3, fw2, fw1, hfwLen]
  have hfw6Fuel : fw6[1]? = some (BitVec.ofNat 64 fuel) := by
    simp only [fw6, fw5, fw4, fw3, fw2, fw1]
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
    exact hfwFuel
  have hargs : ∀ r < fn0.numArgs,
      fw6[jitFrameHdrWords + jitFrameWords * st0.frames.length + r]? =
        some (BitVec.ofNat 64 (nthNat st0.regs r)) := by
    intro r hr
    rw [hna0] at hr; rw [hfr0, hregs0]
    dsimp only [jitFrameHdrWords, jitFrameWords, abiNumArgs] at hr ⊢
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
    match r with
    | 0 =>
      simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
      rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_ne (by decide), List.getElem?_set_self (hslotLt 0 (by decide))]
    | 1 =>
      simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
      rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_self (by simp; exact hslotLt 1 (by decide))]
    | 2 =>
      simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
      rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_ne (by decide),
        List.getElem?_set_self (by simp; exact hslotLt 2 (by decide))]
    | 3 =>
      simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
      rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_self (by simp; exact hslotLt 3 (by decide))]
    | 4 =>
      simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
      rw [List.getElem?_set_ne (by decide),
        List.getElem?_set_self (by simp; exact hslotLt 4 (by decide))]
    | 5 =>
      simp only [fw6, fw5, fw4, fw3, fw2, fw1, nthNat, List.cons_append]
      rw [List.getElem?_set_self (by simp; exact hslotLt 5 (by decide))]
    | r + 6 => omega
  have hpc11 : ms11.pc = ctx.baseAddr + Int64.ofNat (fnStartOff ctx.m st0.fnIdx) := by
    rw [hms11, hfn0Idx, hfn0Start]
  have hrbx11 : ms11.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hms11]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin10.rbx]
  have hrbp11 : ms11.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hms11]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin10.rbp]
  have hr12_11 : ms11.data.regs.get64 .r12 = BitVec.ofNat 64 st0.remDepth := by
    rw [hms11]; dsimp only; rw [reg64_get_set_ne _ (by decide), hdep0, hpin10.r12]
  have hr13_11 : ms11.data.regs.get64 .r13 =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hms11]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin10.r13]
  have hr14_11 : ms11.data.regs.get64 .r14 = ctx.frameBase := by
    rw [hms11]; dsimp only; rw [reg64_get_set_ne _ (by decide), hpin10.r14]
  have hr15_11 : ms11.data.regs.get64 .r15 =
      ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st0.frames.length) := by
    rw [hms11]; dsimp only; rw [reg64_get_set_ne _ (by decide), hfr0]
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact hpin10.r15
  have hrsp11 : ms11.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp -
        BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (st0.frames.length + 1)) := by
    rw [hms11]; dsimp only; rw [reg64_get_set_eq, hrspSub, hfr0]; rfl
  have hmem11 : JitMemInv ctx st0.mem fw6 st0.remDepth [raOk] ms11.data.dmem := by
    rw [hms11]; dsimp only; rw [hrspSub, hdep0]; exact hmemPushed
  have hcs0 : CallStackRel ctx.m ctx.baseAddr fw6 st0.frames st0.frames.length [raOk] := by
    rw [hfr0]; exact .nil
  exact sim_fnPrologue hctx (initState_guardInv hctx.mod_ok hinit) hfn0Get hpc0 hregsTake hmemLen0
    hfuelLt (by rw [hfr0, hdep0]; simp) hfw6Len hfw6Fuel hargs hcs0 hpc11 hrbx11 hrbp11 hr12_11
    hr13_11 hr14_11 hr15_11 hrsp11 hmem11

/-! ## 4. Top-Level Direct `byteSem` Specification (`jitCompileMod_spec_fuel`) -/

private theorem jitAbi_scratchWellFormed (inLen outLen scrLen maxDepth fuel : Nat) :
    (jitAbi inLen outLen scrLen maxDepth fuel).scratchWellFormed = true := by
  unfold NativeAbi.scratchWellFormed NativeAbi.outsWellFormed jitAbi JitCommon.jitAbiFuel
    NativeAbi.ofArgs
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp, ?_, ?_⟩
  · simp
  · have h8 : 8 ≤ jitFrameBufBytes maxDepth := by
      unfold jitFrameBufBytes jitFrameBufWords
      dsimp only [jitFrameHdrWords, jitFrameWords]; omega
    simp [h8]

/-- **Main Milestone 2b Option J-A Theorem (`<= std3`, zero `ImageCheck`, zero QBE IR):**
For any `LQB0` module `p : FlatMod0` compiled cleanly via `jitCompileMod p = .ok img`, executing
the raw emitted x86-64 machine bytes under host-free `Amd64.Native.byteSem` refines
`Lqb0.InterpSpec.runSafeMod0 (sfiWrap p)` identically across ALL three outcomes (`.ok` with
`status = 0`, `.stuck` with `status = 1`, `.outOfFuel` with `status = 2`) on the purely
structural domain `jitFuelDom` (runtime fuel in `R9`, dirty-arena tail zeroing, zero termination
assumption!). -/
theorem jitCompileMod_spec_fuel (p : FlatMod0) (inLen scrLen fuel : Nat) {img : CodeImage}
    (hcomp : jitCompileMod p = .ok img) :
    img.Spec byteSem (jitFuelDom p inLen scrLen fuel) jitEntrySym
      (jitAbi inLen (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth fuel)
      (jitFuelPost p scrLen fuel) := by
  let m := sfiWrap p
  have hm : ModuleOk m := sfiWrap_total_safe p
  have hcode : JitCodeOk m img := jitCompileMod_codeOk hcomp
  have hsz63 : img.text.size < 2 ^ 63 := by
    have h1 := hcode.2.2.1; have h2 := hcode.2.2.2.1
    dsimp only [jitMaxBytes] at h2; omega
  have h0lt : 0 < img.text.size := by
    have h1 := hcode.2.2.1
    rw [h1]; unfold totalX64Bytes; dsimp only [jitEntryStubBytes]; omega
  have hboundLe : jitStackBound m.maxDepth ≤ maxNativeStack := by
    have hmd := (jitModuleOk_header hm).2.1
    unfold jitStackBound
    dsimp only [jitSavedRegsBytes, maxAllowedDepth, maxNativeStack] at hmd ⊢
    omega
  refine ⟨⟨hcode.1, ⟨0, hcode.2.1, h0lt⟩, jitAbi_scratchWellFormed _ _ _ _ _⟩, ?_, ?_⟩
  · intro ins hdom
    simp only [jitFuelDom, JitCommon.jitFuelDomTotal, JitCommon.jitDomBaseFuel,
      Bool.and_eq_true] at hdom
    exact NativeAbi.wellFormed_of_guardDom hdom.1.1.1.1
  · refine ⟨hsz63, jitStackBound m.maxDepth, hboundLe, by decide, ?_, ?_⟩
    · intro ins hdom
      simp only [jitFuelDom, JitCommon.jitFuelDomTotal, JitCommon.jitDomBaseFuel,
        Bool.and_eq_true] at hdom
      exact conformingCall_of_dom x64Machine hsz63 ⟨0, hcode.2.1, h0lt⟩ (Nat.le_refl _)
        hdom.1.1.1.1
    · intro baseAddr hfit off hoff _ ins hdom inBufs scrBufs s ra R0 hconf
      have hoff0 : off = 0 := Option.some.inj (hoff.symm.trans hcode.2.1)
      subst hoff0
      simp only [jitFuelDom, JitCommon.jitFuelDomTotal, JitCommon.jitDomBaseFuel,
        Bool.and_eq_true, decide_eq_true_eq] at hdom
      obtain ⟨⟨⟨⟨_, hinLenEq⟩, hinLe⟩, harenaLe⟩, hfuelLt⟩ := hdom
      have hwfAbi := hconf.abi_wf
      have hinsPos : 1 ≤ ins.size := by
        simp only [NativeAbi.wellFormed, jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs,
          List.size_toArray, List.toList_toArray, List.all_cons, Bool.and_eq_true,
          decide_eq_true_eq] at hwfAbi
        omega
      rcases hconf.matches_inputs with ⟨hinBufLen, hinBufEq⟩
      rcases hconf.matches_scratch with ⟨hscrBufLen, hscrBufEq⟩
      have hscr2 : scrBufs.length = 2 := by
        simpa [jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs] using hscrBufLen
      rcases inBufs with _ | ⟨⟨inPtr, inBs⟩, inRest⟩
      · simp at hinBufLen; omega
      · rcases scrBufs with _ | ⟨⟨arenaBase, scr0⟩, _ | ⟨⟨frameBase, scr1⟩, _ | _⟩⟩
        · simp at hscr2
        · simp at hscr2
        · have hinBsEq : inBs = ins[0] := hinBufEq 0 (by omega)
          have hins0 : ins[0]! = inBs := by rw [hinBsEq, getElem!_pos ins 0 (by omega)]
          have hinLen : inBs.length = inLen := by rwa [hins0] at hinLenEq
          have hscr0Eq : scr0 = List.replicate (inLen + m.outLen + scrLen) 0 :=
            hscrBufEq 0 (by simp [jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs])
          have hscr1Eq : scr1 = List.replicate (jitFrameBufBytes m.maxDepth) 0 :=
            hscrBufEq 1 (by simp [jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs])
          have hnoWrapArena : arenaBase.toNat + (inLen + m.outLen + scrLen) < 2 ^ 64 := by
            have h := hconf.no_wrap_scr (arenaBase, scr0) (by simp)
            simpa [hscr0Eq] using h
          have hnoWrapFrame : frameBase.toNat + jitFrameBufBytes m.maxDepth < 2 ^ 64 := by
            have h := hconf.no_wrap_scr (frameBase, scr1) (by simp)
            simpa [hscr1Eq] using h
          let ctx : JitCtx :=
            { m := m
              img := img
              baseAddr := baseAddr
              ra := ra
              sEntry := s
              inPtr := inPtr
              inBs := inBs
              arenaBase := arenaBase
              arenaLen := inLen + m.outLen + scrLen
              frameBase := frameBase
              frameR := arenaMem inRest ⋆ R0 }
          have hctx : JitCtxOk ctx :=
            { mod_ok := hm
              code_ok := hcode
              base_fit := hfit
              sp_align := hconf.stack_pre
              arena_le := by dsimp only [ctx]; omega
              in_le := by dsimp only [ctx]; omega
              in_out_le := by dsimp only [ctx]; omega
              arena_nowrap := hnoWrapArena
              frame_nowrap := hnoWrapFrame }
          have hargs := hconf.args_in
          have ha0 : s.regs.get64 .rdi = inPtr := by
            have h := hargs 0 (by simp [jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs,
              evalNativeArg, List.getD] using h
          have ha1 : s.regs.get64 .rsi = BitVec.ofNat 64 inBs.length := by
            have h := hargs 1 (by simp [jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs,
              evalNativeArg, List.getD] using h
          have ha2 : s.regs.get64 .rdx = arenaBase := by
            have h := hargs 2 (by simp [jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs,
              evalNativeArg, List.getD] using h
          have ha3 : s.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen := by
            have h := hargs 3 (by simp [jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs,
              evalNativeArg, List.getD, hscr0Eq, ctx] using h
          have ha4 : s.regs.get64 .r8 = frameBase := by
            have h := hargs 4 (by simp [jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs,
              evalNativeArg, List.getD] using h
          have ha5 : s.regs.get64 .r9 = BitVec.ofNat 64 fuel := by
            have h := hargs 5 (by simp [jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, JitCommon.jitAbiFuel, NativeAbi.ofArgs,
              evalNativeArg, List.getD, UInt64.toBitVec_ofNat'] using h
          -- Unpack initial conforming-call memory into free stack headroom, `sw0`, and `fw0`
          have hmemSep := hconf.mem_sep
          dsimp only [x64Machine, x64BenchAbi, arenaMem] at hmemSep
          rw [sep_emp] at hmemSep
          let sp0 := s.regs.get64 .rsp
          have hmd := (jitModuleOk_header hm).2.1
          dsimp only [maxAllowedDepth] at hmd
          have hbSplit : jitStackBound m.maxDepth = 8 * (m.maxDepth + 1) + jitSavedRegsBytes := by
            unfold jitStackBound jitSavedRegsBytes; omega
          have hbdSplit : 8 * (m.maxDepth + 1) + jitSavedRegsBytes ≤ 2 ^ 64 := by
            dsimp only [jitSavedRegsBytes]; omega
          have haddrSaved : sp0 - BitVec.ofNat 64 (jitStackBound m.maxDepth) +
              BitVec.ofNat 64 (8 * (m.maxDepth + 1)) =
              sp0 - BitVec.ofNat 64 jitSavedRegsBytes := by
            have hle : 8 * (m.maxDepth + 1) ≤ jitStackBound m.maxDepth := by omega
            rw [bv64_sub_add_const sp0 hle]
            congr 2; omega
          have hstkSplit :
              (region (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) 48 ⋆
                (region (sp0 - BitVec.ofNat 64 (jitStackBound m.maxDepth)) (8 * (m.maxDepth + 1)) ⋆
                  cell64 sp0 ra.toBitVec ⋆ Eq (inBs.At inPtr) ⋆ Eq (scr0.At arenaBase) ⋆
                  Eq (scr1.At frameBase) ⋆ (arenaMem inRest ⋆ R0))) s.dmem := by
            have hreg1 :
                (region (sp0 - BitVec.ofNat 64 (jitStackBound m.maxDepth))
                    (8 * (m.maxDepth + 1) + jitSavedRegsBytes) ⋆
                  (cell64 sp0 ra.toBitVec ⋆ Eq (inBs.At inPtr) ⋆ Eq (scr0.At arenaBase) ⋆
                    Eq (scr1.At frameBase) ⋆ (arenaMem inRest ⋆ R0))) s.dmem := by
              rw [← hbSplit]; dsimp only [sp0]; sep_ac hmemSep
            have hreg2 := sep_mono (fun _ =>
              region_split_add (sp0 - BitVec.ofNat 64 (jitStackBound m.maxDepth)) hbdSplit) hreg1
            rw [haddrSaved] at hreg2
            dsimp only [jitSavedRegsBytes] at hreg2 ⊢
            sep_ac hreg2
          obtain ⟨mStk, mRest, hu, hd, hmStk, hmRest⟩ := sep_iff.mp hstkSplit
          obtain ⟨sw0, hswLen, hswArr⟩ := region_48_to_array64 _ hmStk
          have hmemArr : (array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) sw0 ⋆
              (region (sp0 - BitVec.ofNat 64 (jitStackBound m.maxDepth)) (8 * (m.maxDepth + 1)) ⋆
                cell64 sp0 ra.toBitVec ⋆ Eq (inBs.At inPtr) ⋆ Eq (scr0.At arenaBase) ⋆
                Eq (scr1.At frameBase) ⋆ (arenaMem inRest ⋆ R0))) s.dmem :=
            sep_iff.mpr ⟨mStk, mRest, hu, hd, hswArr, hmRest⟩
          have hfwBytesLt : 8 * jitFrameBufWords m.maxDepth ≤ 2 ^ 64 := by
            unfold jitFrameBufWords
            dsimp only [jitFrameHdrWords, jitFrameWords]
            omega
          let fw0 : List (BitVec 64) := List.replicate (jitFrameBufWords ctx.m.maxDepth) 0#64
          have hfw0Len : fw0.length = jitFrameBufWords ctx.m.maxDepth := List.length_replicate
          let fwFuel : List (BitVec 64) := fw0.set 1 (BitVec.ofNat 64 fuel)
          have hfwFuelLen : fwFuel.length = jitFrameBufWords ctx.m.maxDepth := by
            simp [fwFuel, hfw0Len]
          have hfwFuel1 : fwFuel[1]? = some (BitVec.ofNat 64 fuel) := by
            refine List.getElem?_set_self ?_
            rw [hfw0Len]; unfold jitFrameBufWords
            dsimp only [jitFrameHdrWords, jitFrameWords]; omega
          have hscr1Arr : Eq (scr1.At frameBase) = array64 frameBase fw0 := by
            rw [hscr1Eq]; exact replicate_zero_eq_array64 frameBase _ hfwBytesLt
          rw [hscr1Arr] at hmemArr
          have hscr0Len : scr0.length = ctx.arenaLen := by
            rw [hscr0Eq, List.length_replicate]
          have hmem0 :
              (Eq (ctx.inBs.At ctx.inPtr) ⋆
                Eq (scr0.At ctx.arenaBase) ⋆
                array64 ctx.frameBase fw0 ⋆
                region (sp0 - BitVec.ofNat 64 (jitStackBound ctx.m.maxDepth))
                  (8 * (ctx.m.maxDepth + 1)) ⋆
                array64 (sp0 - BitVec.ofNat 64 jitSavedRegsBytes) sw0 ⋆
                cell64 sp0 ctx.ra.toBitVec ⋆
                ctx.frameR) ctx.sEntry.dmem := by
            dsimp only [ctx, sp0]; sep_ac hmemArr
          -- Construct `initState` and connect `runSafeMod0` / `runStepsUnchecked`
          obtain ⟨fn0, rest, st0, hfs, hinit, hfn0Idx, hpc0, hfr0, hdep0, hregs0, hmemBytes0,
            hmemLen0⟩ := initState_of_jitDom hm (scrLen := scrLen)
              (by rw [hinLen]; exact hinLe) (by rw [hinLen]; exact harenaLe)
          have harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen := by
            dsimp only [ctx]; rw [hinLen]
          have hrunEq : runUnchecked m (encodeBytesU8 inBs) scrLen fuel =
              runSafeMod0 m (encodeBytesU8 inBs) scrLen fuel :=
            sfiWrap_execUnchecked_eq_safe p (encodeBytesU8 inBs) scrLen fuel
          -- Phase 1: entry pushes (`0..9`) + register pinning (`10..41`, storing `R9 = fuel`)
          have hevPush := sim_entry_pushes hctx hswLen hmem0
          have hevPin : Eventually (byteStep1 ctx.img ctx.baseAddr)
              (fun ms' =>
                ms'.pc = ctx.baseAddr + Int64.ofNat jitCopyLoopOff ∧
                ms'.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 0 ∧
                ms'.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 0 ∧
                ms'.data.regs.get64 .rcx = BitVec.ofNat 64 ctx.inBs.length ∧
                EntryPinned ctx ms'.data.regs ∧
                JitCopyMemInv ctx scr0 fwFuel ms'.data.dmem)
              ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
            refine ev_trans hevPush fun ms10 ⟨hpc10, hregs10, hcm10⟩ => ?_
            exact sim_entry_pin hctx hfw0Len hpc10 hregs10 ha0 ha1 ha2 ha3 ha4 ha5 hcm10
          -- Phase 2: input copy loop (`42..74`) + dirty-arena tail-zero loop (`75..110`)
          have hevCopy : Eventually (byteStep1 ctx.img ctx.baseAddr)
              (fun ms' =>
                ms'.pc = ctx.baseAddr + Int64.ofNat jitAbiInitOff ∧
                EntryPinned ctx ms'.data.regs ∧
                JitMemInv ctx st0.mem fwFuel (ctx.m.maxDepth + 1) [] ms'.data.dmem)
              ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
            refine ev_trans hevPin fun ms42 ⟨hpc42, hrdi42, hrdx42, hrcx42, hpin42, hcm42⟩ => ?_
            have hevLoop := sim_copy_input hctx harenaEq ctx.inBs.length 0 scr0 ms42
              (by omega) hscr0Len (fun j hj => by omega)
              hpc42 hrdi42 hrdx42 hrcx42 hpin42 hcm42
            refine ev_trans hevLoop
              fun ms75 ⟨buf', hbuf'Len, hpre', hpc75, hrdx75, hpin75, hcm75⟩ => ?_
            have hevZero := sim_zero_tail hctx harenaEq hbuf'Len hpre' hpc75 hrdx75 hpin75 hcm75
            refine eventually_weaken _ _ _ _ (fun ms111 ⟨hpc111, hpin111, hcm111⟩ => ?_) hevZero
            refine ⟨hpc111, hpin111, ?_⟩
            unfold JitMemInv
            dsimp only
            rw [hmemBytes0, array64_nil]
            unfold JitCopyMemInv at hcm111
            dsimp only at hcm111
            sep_ac hcm111
          -- Phase 3: ABI init (`111..156`) + `fn0` prologue -> `JitStateInv ctx st0 fuel`
          have hevInit : Eventually (byteStep1 ctx.img ctx.baseAddr) (JitStateInv ctx st0 fuel)
              ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
            refine ev_trans hevCopy fun ms111 ⟨hpc111, hpin111, hjm111⟩ => ?_
            exact sim_init_abi_and_call hctx harenaEq hfs hinit hfn0Idx hpc0 hfr0 hdep0 hregs0
              (by rw [hmemLen0, ← harenaEq]) hfuelLt hfwFuelLen hfwFuel1 hpc111 hpin111 hjm111
          -- Phase 4: total 3-way `runStepsUnchecked` + epilogue (`L_ok` / `L_trap` / `L_oof`)
          have hevFinal : Eventually (byteStep1 ctx.img ctx.baseAddr)
              (ReturnPost x64Machine ctx.sEntry ctx.ra (jitStackBound ctx.m.maxDepth) R0
                [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen), (1, 8)]
                (jitFuelPost p scrLen fuel ins))
              ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
            refine ev_trans hevInit fun ms0 hinv0 => ?_
            have hevRun := sim_runStepsUnchecked hctx fuel st0 ms0 hinv0
            refine ev_trans hevRun fun msEnd hEnd => ?_
            have hpostEq :
                jitFuelPost p scrLen fuel ins = JitExecRel ctx.m ctx.inBs scrLen fuel := by
              funext obs; unfold jitFuelPost JitCommon.jitFuelPostTotal; rw [hins0]
            rw [hpostEq]
            cases hstRes : runStepsUnchecked ctx.m fuel st0 with
            | ok res =>
              rcases res with ⟨rc, mem'⟩
              rw [hstRes] at hEnd
              have hrcLt := runStepsUnchecked_ok_rc_lt fuel st0 hstRes
              have hsafeOk : runSafeMod0 ctx.m (encodeBytesU8 ctx.inBs) scrLen fuel =
                  .ok (rc, encodeBytesNat ((mem'.drop ctx.inBs.length).take ctx.m.outLen)) := by
                rw [← hrunEq]; unfold runUnchecked; rw [hinit]; dsimp only; rw [hstRes]
              exact sim_ok_epilogue hctx rfl harenaEq hrcLt hsafeOk hEnd
            | stuck =>
              rw [hstRes] at hEnd
              have hsafeStuck :
                  runSafeMod0 ctx.m (encodeBytesU8 ctx.inBs) scrLen fuel = .stuck := by
                rw [← hrunEq]; unfold runUnchecked; rw [hinit]; dsimp only; rw [hstRes]
              exact sim_trap_epilogue hctx rfl harenaEq hsafeStuck hEnd
            | outOfFuel =>
              rw [hstRes] at hEnd
              have hsafeOof :
                  runSafeMod0 ctx.m (encodeBytesU8 ctx.inBs) scrLen fuel = .outOfFuel := by
                rw [← hrunEq]; unfold runUnchecked; rw [hinit]; dsimp only; rw [hstRes]
              exact sim_oof_epilogue hctx rfl harenaEq hsafeOof hEnd
          exact hevFinal
        · simp at hscr2

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64
