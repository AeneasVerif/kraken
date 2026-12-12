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
1. `sim_runStepsUnchecked`: multi-step `byteStep1` induction over `SfiWrap.runStepsUnchecked`.
2. `sim_ok_epilogue` (`115..132`) and `sim_trap_epilogue` (`133..158`): status store (`0` or `1`),
   native stack unwind on trap, SysV callee-saved restore (`R15..RBX`), hardware `RET` to `ra`, and
   `ReturnPost` assembly (`ArenaReadsOuts` + `JitExecRel`).
3. `sim_entry_prologue` (`0..37`), `sim_copy_input` (`38..70`), and `sim_init_abi_and_call`
   (`71..114` + `sim_fnPrologue`): SysV AMD64 `X64ConformingCall` prologue, input byte copy into
   contiguous `[in | out | scr]` arena, 6-register ABI initialization in frame 0, hardware
   `CALL fn0`, and `fn0` prologue.
4. Top-level closed `Amd64.Native.byteSem` specification `jitCompileMod_spec_fuel` plus
   corollaries `jitCompileMod_returns_sound`, `jitCompileMod_exists_returns`, and
   `jitCompileMod_returns_ok_eq_evalFuelFree`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel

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
  , iLeaOff64 .r15 .r14 jitFrameHdrBytes ]

private def entryCopy29 : List JitInstr :=
  [ iMovReg64 .r13 .rsp, iMovReg64 .rdx .rbx, iMovReg64 .rcx .rsi
  , iCmpImm0 .rcx, iJccRel .z jitAbiInitOff, iLoad8Z .rax .rdi 0, iStore8 .rdx .rax 0
  , iAddImm64 .rdi 1, iAddImm64 .rdx 1, iSubImm64 .rcx 1, iJmpRel 66 jitCopyLoopOff ]

private def entryAbi71 : List JitInstr :=
  [ iStoreImm64 .r15 0 0, iStore64 .r15 .rsi 8, iStore64 .r15 .rsi 16, iStore64 .r15 .r9 24
  , iMovReg64 .rax .rsi, iAddReg64 .rax .r9, iStore64 .r15 .rax 32
  , iMovReg64 .rdx .rbp, iSubReg64 .rdx .rax, iStore64 .r15 .rdx 40
  , iCallRel 110 jitEntryStubBytes ]

private def entryOk115 : List JitInstr :=
  [ iStoreImm64 .r14 0 0
  , iPop .r15, iPop .r14, iPop .r13, iPop .r12, iPop .rbp, iPop .rbx, iRet ]

private def entryTrap133 : List JitInstr :=
  [ iStoreImm64 .r14 0 1, iMovImm32 .rax 0, iMovReg64 .rsp .r13
  , iPop .r15, iPop .r14, iPop .r13, iPop .r12, iPop .rbp, iPop .rbx, iRet ]

private theorem lowerEntryStub_split (m : FlatMod0) :
    lowerEntryStub m =
      entryPre0 ++ [iMovImm32 .r12 (m.maxDepth % u32Mod)] ++
        entryCopy29 ++ entryAbi71 ++ entryOk115 ++ entryTrap133 := rfl

private theorem listBytes_entryPre0 : listBytes entryPre0 = 23 := rfl
private theorem listBytes_entryCopy29 : listBytes entryCopy29 = 42 := rfl
private theorem listBytes_entryAbi71 : listBytes entryAbi71 = 44 := rfl
private theorem listBytes_entryOk115 : listBytes entryOk115 = 18 := rfl

private theorem atEntryPre0 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : findAtByteOff entryPre0 0 off = some ji) : AtByteOff (lowerMod m) 0 off ji := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  exact atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_of_find _ _ _ _ h)))))

private theorem atEntry23 (m : FlatMod0) :
    AtByteOff (lowerMod m) 0 23 (iMovImm32 .r12 (m.maxDepth % u32Mod)) := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_left _ _ (atByteOff_append_right _ _ ?_))))
  rw [Nat.zero_add, listBytes_entryPre0]
  exact atByteOff_head

private theorem atEntryCopy29 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : findAtByteOff entryCopy29 29 off = some ji) : AtByteOff (lowerMod m) 0 off ji := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_left _ _
    (atByteOff_append_right _ _ ?_)))
  rw [Nat.zero_add, listBytes_append, listBytes_entryPre0, listBytes, listBytes,
    jitInstrBytes_iMovImm32_r12]
  exact atByteOff_of_find _ _ _ _ h

private theorem atEntryAbi71 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : findAtByteOff entryAbi71 71 off = some ji) : AtByteOff (lowerMod m) 0 off ji := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_left _ _ (atByteOff_append_right _ _ ?_))
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_entryPre0, listBytes, listBytes,
    jitInstrBytes_iMovImm32_r12, listBytes_entryCopy29]
  exact atByteOff_of_find _ _ _ _ h

private theorem atEntryOk115 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : findAtByteOff entryOk115 115 off = some ji) : AtByteOff (lowerMod m) 0 off ji := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_left _ _ (atByteOff_append_right _ _ ?_)
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_append, listBytes_entryPre0,
    listBytes, listBytes, jitInstrBytes_iMovImm32_r12, listBytes_entryCopy29, listBytes_entryAbi71]
  exact atByteOff_of_find _ _ _ _ h

private theorem atEntryTrap133 (m : FlatMod0) {off : Nat} {ji : JitInstr}
    (h : findAtByteOff entryTrap133 133 off = some ji) : AtByteOff (lowerMod m) 0 off ji := by
  refine lowerMod_at_entryStub m ?_
  rw [lowerEntryStub_split]
  refine atByteOff_append_right _ _ ?_
  rw [Nat.zero_add, listBytes_append, listBytes_append, listBytes_append, listBytes_append,
    listBytes_entryPre0, listBytes, listBytes, jitInstrBytes_iMovImm32_r12,
    listBytes_entryCopy29, listBytes_entryAbi71, listBytes_entryOk115]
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

/-- Multi-step simulation of `runStepsUnchecked` from any `JitStateInv` state to either
`JitAtOk` (for `.ok (rc, mem')`) or `JitAtTrap` (for `.stuck`). -/
theorem sim_runStepsUnchecked {ctx : JitCtx} (hctx : JitCtxOk ctx) :
    ∀ (fuel : Nat) (st : ExecState) (ms : MachineState),
      JitStateInv ctx st ms →
      runStepsUnchecked ctx.m fuel st ≠ .outOfFuel →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' =>
          match runStepsUnchecked ctx.m fuel st with
          | .ok (rc, mem') => JitAtOk ctx rc mem' ms'
          | .stuck => JitAtTrap ctx ms'
          | .outOfFuel => False) ms
  | 0, _, _, _, hnof => absurd rfl hnof
  | fuel + 1, st, ms, hinv, hnof => by
    have hstep := sim_stepUnchecked hctx hinv
    simp only [runStepsUnchecked] at hnof ⊢
    cases hs : stepUnchecked ctx.m st with
    | cont st' =>
      rw [hs] at hstep hnof; dsimp only at hstep hnof ⊢
      exact ev_trans hstep (fun ms1 hinv1 => sim_runStepsUnchecked hctx fuel st' ms1 hinv1 hnof)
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

/-- Simulate the `L_ok` epilogue (`115..132`): writes `status = 0`, restores `R15..RBX`, and
executes `RET` to `ctx.ra`, establishing `ReturnPost` with `JitExecRel`. -/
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
  have hat0 : AtByteOff (lowerMod ctx.m) 0 115 (iStoreImm64 .r14 0 0) :=
    atEntryOk115 ctx.m rfl
  have jb0 : jitInstrBytes (iStoreImm64 .r14 0 0) = 7 := rfl
  have haddr0 : ms.data.regs.get64 .r14 + BitVec.ofNat 64 0 =
      ctx.frameBase + BitVec.ofNat 64 (8 * 0) := by rw [hok.r14]
  have hstep0 := step_storeImm64 hctx hat0 hok.pc_eq (by rw [haddr0]; exact hz0)
  rw [jb0] at hstep0
  refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 122 := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 rc := by rw [hms1]; exact hok.rax_eq
  have hrsp1 : ms1.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by rw [hms1]; exact hok.rsp
  have hmem1' : JitMemInv ctx mem (fw.set 0 0#64) (ctx.m.maxDepth + 1) [] ms1.data.dmem := by
    rw [hms1]; dsimp only; rw [haddr0]; exact hmem1
  clear hms1
  refine sim_restore_and_ret hctx (baseOff := 122) (rcBv := BitVec.ofNat 64 rc) (statusBv := 0#64)
    (atEntryOk115 ctx.m rfl) (atEntryOk115 ctx.m rfl) (atEntryOk115 ctx.m rfl)
    (atEntryOk115 ctx.m rfl) (atEntryOk115 ctx.m rfl) (atEntryOk115 ctx.m rfl)
    (atEntryOk115 ctx.m rfl) hR hpc1 hrax1 hrsp1 hok.mem_len
    (List.getElem?_set_self hfw0Lt) hmem1' ?_
  unfold JitExecRel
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

/-- Simulate the `L_trap` epilogue (`133..158`): collapses any live hardware `CALL` stack, writes
`status = 1`, sets `RAX = 0`, restores `RSP := R13` and `R15..RBX`, and executes `RET` to `ctx.ra`,
establishing `ReturnPost` with `JitExecRel` for `.stuck`. -/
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
  have hmem := jitMemInv_collapse_raStack_trap hctx hraSum hmem0
  have hfw0Lt : 0 < fw.length := by
    rw [hfwLen]; unfold jitFrameBufWords; dsimp only [jitFrameHdrWords, jitFrameWords]; omega
  obtain ⟨⟨z0, hz0⟩, hmemSt⟩ := jitMemInv_store_frame (idx := 0) 1#64 hmem hfw0Lt
  have hat0 : AtByteOff (lowerMod ctx.m) 0 133 (iStoreImm64 .r14 0 1) :=
    atEntryTrap133 ctx.m rfl
  have hat1 : AtByteOff (lowerMod ctx.m) 0 140 (iMovImm32 .rax 0) :=
    atEntryTrap133 ctx.m rfl
  have hat2 : AtByteOff (lowerMod ctx.m) 0 145 (iMovReg64 .rsp .r13) :=
    atEntryTrap133 ctx.m rfl
  have jb0 : jitInstrBytes (iStoreImm64 .r14 0 1) = 7 := rfl
  have jb1 : jitInstrBytes (iMovImm32 .rax 0) = 5 := rfl
  have jb2 : jitInstrBytes (iMovReg64 .rsp .r13) = 3 := rfl
  -- Step 133: MOV qword ptr [r14 + 0], 1
  have haddr0 : ms.data.regs.get64 .r14 + BitVec.ofNat 64 0 =
      ctx.frameBase + BitVec.ofNat 64 (8 * 0) := by rw [htrap.r14]
  have hstep0 := step_storeImm64 hctx hat0 htrap.pc_eq (by rw [haddr0]; exact hz0)
  rw [jb0] at hstep0
  refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 140 := by rw [hms1]
  have hr13_1 : ms1.data.regs.get64 .r13 =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hms1]; exact htrap.r13
  have hmem1 : JitMemInv ctx mem (fw.set 0 1#64) (ctx.m.maxDepth + 1) [] ms1.data.dmem := by
    rw [hms1]; dsimp only; rw [haddr0]; exact hmemSt
  clear hms1
  -- Step 140: MOV eax, 0
  have hstep1 := step_movImm32 hctx hat1 hpc1
  rw [jb1] at hstep1
  refine ev_step1_bind hstep1 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 145 := by rw [hms2]
  have hrax2 : ms2.data.regs.get64 .rax = 0#64 := by
    rw [hms2]; dsimp only; rw [reg64_get_set_eq]; rfl
  have hr13_2 : ms2.data.regs.get64 .r13 =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr13_1]
  have hmem2 : JitMemInv ctx mem (fw.set 0 1#64) (ctx.m.maxDepth + 1) [] ms2.data.dmem := by
    rw [hms2]; exact hmem1
  clear hms2
  -- Step 145: MOV rsp, r13
  have hstep2 := step_movReg64 hctx hat2 hpc2
  rw [jb2] at hstep2
  refine ev_step1_bind hstep2 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat 148 := by rw [hms3]
  have hrax3 : ms3.data.regs.get64 .rax = 0#64 := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax2]
  have hrsp3 : ms3.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hms3]; dsimp only; rw [reg64_get_set_eq, hr13_2]
  have hmem3 : JitMemInv ctx mem (fw.set 0 1#64) (ctx.m.maxDepth + 1) [] ms3.data.dmem := by
    rw [hms3]; exact hmem2
  clear hms3
  refine sim_restore_and_ret hctx (baseOff := 148) (rcBv := 0#64) (statusBv := 1#64)
    (atEntryTrap133 ctx.m rfl) (atEntryTrap133 ctx.m rfl) (atEntryTrap133 ctx.m rfl)
    (atEntryTrap133 ctx.m rfl) (atEntryTrap133 ctx.m rfl) (atEntryTrap133 ctx.m rfl)
    (atEntryTrap133 ctx.m rfl) hR hpc3 hrax3 hrsp3 hmemLen
    (List.getElem?_set_self hfw0Lt) hmem3 ?_
  unfold JitExecRel
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (memToBytes mem).length = _
    rw [memToBytes_length, hmemLen, harenaEq]
  · change (Int.toBytes 8 (1#64 : BitVec 64).toInt).length = 8
    exact Int.toBytes_length 8 _
  · rw [hrun]
    refine ⟨?_, rfl⟩
    change decodeU64LE (Int.toBytes 8 (1#64 : BitVec 64).toInt) = 1
    rw [decodeU64LE_toBytes8]; rfl

/-! ## 3. Entry Prologue (`0..37`), Input Copy (`38..70`), & ABI Init (`71..114` + `fn0`) -/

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
  r9 : regs.get64 .r9 = BitVec.ofNat 64 ctx.m.outLen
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
    exact ⟨h.rsi, h.r9, h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15, h.rsp⟩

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
    simpa [encodeBytesU8] using sizedBytesLen?_encodeBytesNat (bs := inBs.map UInt8.toNat)
      (by simpa using hinLt28)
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
    {sw0 : List (BitVec 64)} {fw0 : List (BitVec 64)}
    (hswLen : sw0.length = 6)
    (hmem0 :
      let sp0 := ctx.sEntry.regs.get64 .rsp
      (Eq (ctx.inBs.At ctx.inPtr) ⋆
        Eq ((List.replicate ctx.arenaLen (0 : UInt8)).At ctx.arenaBase) ⋆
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
        JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms'.data.dmem)
      ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  let spLow := sp0 - BitVec.ofNat 64 jitSavedRegsBytes
  let P_rest : Mem 64 → Prop :=
    Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((List.replicate ctx.arenaLen (0 : UInt8)).At ctx.arenaBase) ⋆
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
    {ms : MachineState}
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat 10)
    (hregs : ms.data.regs = ctx.sEntry.regs.set64 .rsp
      (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes))
    (hrdi : ctx.sEntry.regs.get64 .rdi = ctx.inPtr)
    (hrsi : ctx.sEntry.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length)
    (hrdx : ctx.sEntry.regs.get64 .rdx = ctx.arenaBase)
    (hrcx : ctx.sEntry.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen)
    (hr8 : ctx.sEntry.regs.get64 .r8 = ctx.frameBase)
    (hr9 : ctx.sEntry.regs.get64 .r9 = BitVec.ofNat 64 ctx.m.outLen)
    (hmem : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (fun ms' =>
        ms'.pc = ctx.baseAddr + Int64.ofNat jitCopyLoopOff ∧
        ms'.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 0 ∧
        ms'.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 0 ∧
        ms'.data.regs.get64 .rcx = BitVec.ofNat 64 ctx.inBs.length ∧
        EntryPinned ctx ms'.data.regs ∧
        JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms'.data.dmem) ms := by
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
  have hr9_1 : m1.data.regs.get64 .r9 = BitVec.ofNat 64 ctx.m.outLen := by
    rw [hm1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs,
      reg64_get_set_ne _ (by decide), hr9]
  have hrbx1 : m1.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hm1]; dsimp only; rw [reg64_get_set_eq, hregs, reg64_get_set_ne _ (by decide), hrdx]
  have hrsp1 : m1.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hm1]; dsimp only; rw [reg64_get_set_ne _ (by decide), hregs, reg64_get_set_eq]
  have hmem1 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 m1.data.dmem := by
    rw [hm1]; exact hmem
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
  have hr9_2 : m2.data.regs.get64 .r9 = BitVec.ofNat 64 ctx.m.outLen := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr9_1]
  have hrbx2 : m2.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx1]
  have hrbp2 : m2.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hm2]; dsimp only; rw [reg64_get_set_eq, hrcx1]
  have hrsp2 : m2.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hm2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsp1]
  have hmem2 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 m2.data.dmem := by
    rw [hm2]; exact hmem1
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
  have hr9_3 : m3.data.regs.get64 .r9 = BitVec.ofNat 64 ctx.m.outLen := by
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
  have hmem3 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 m3.data.dmem := by
    rw [hm3]; exact hmem2
  clear hm3
  -- 19: LEA r15, [r14 + 16] (4 B -> 23)
  have hs3 := step_leaOff64 hctx (atEntryPre0 ctx.m rfl) hpc3
  rw [show jitInstrBytes (iLeaOff64 .r15 .r14 jitFrameHdrBytes) = 4 from rfl] at hs3
  refine ev_step1_bind hs3 fun m4 hm4 => ?_
  have hpc4 : m4.pc = ctx.baseAddr + Int64.ofNat 23 := by rw [hm4]
  have hrdi4 : m4.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi3]
  have hrsi4 : m4.data.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsi3]
  have hr9_4 : m4.data.regs.get64 .r9 = BitVec.ofNat 64 ctx.m.outLen := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr9_3]
  have hrbx4 : m4.data.regs.get64 .rbx = ctx.arenaBase := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbx3]
  have hrbp4 : m4.data.regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrbp3]
  have hr14_4 : m4.data.regs.get64 .r14 = ctx.frameBase := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr14_3]
  have hr15_4 : m4.data.regs.get64 .r15 = ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes := by
    rw [hm4]; dsimp only; rw [reg64_get_set_eq, hr14_3]
  have hrsp4 : m4.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes := by
    rw [hm4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsp3]
  have hmem4 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 m4.data.dmem := by
    rw [hm4]; exact hmem3
  clear hm4
  -- 23: MOV r12d, ctx.m.maxDepth % u32Mod (6 B -> 29)
  have hs4 := step_movImm32 hctx (atEntry23 ctx.m) hpc4
  rw [jitInstrBytes_iMovImm32_r12] at hs4
  refine ev_step1_bind hs4 fun m5 hm5 => ?_
  have hpc5 : m5.pc = ctx.baseAddr + Int64.ofNat 29 := by rw [hm5]
  have hrdi5 : m5.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi4]
  have hrsi5 : m5.data.regs.get64 .rsi = BitVec.ofNat 64 ctx.inBs.length := by
    rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrsi4]
  have hr9_5 : m5.data.regs.get64 .r9 = BitVec.ofNat 64 ctx.m.outLen := by
    rw [hm5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hr9_4]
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
  have hmem5 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 m5.data.dmem := by
    rw [hm5]; exact hmem4
  clear hm5
  -- 29: MOV r13, rsp (3 B -> 32)
  have hs5 := step_movReg64 hctx (atEntryCopy29 ctx.m rfl) hpc5
  rw [show jitInstrBytes (iMovReg64 .r13 .rsp) = 3 from rfl] at hs5
  refine ev_step1_bind hs5 fun m6 hm6 => ?_
  have hpc6 : m6.pc = ctx.baseAddr + Int64.ofNat 32 := by rw [hm6]
  have hrdi6 : m6.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm6]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi5]
  have hpin6 : EntryPinned ctx m6.data.regs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hm6]; dsimp only)
    · rw [reg64_get_set_ne _ (by decide), hrsi5]
    · rw [reg64_get_set_ne _ (by decide), hr9_5]
    · rw [reg64_get_set_ne _ (by decide), hrbx5]
    · rw [reg64_get_set_ne _ (by decide), hrbp5]
    · rw [reg64_get_set_ne _ (by decide), hr12_5]
    · rw [reg64_get_set_eq, hrsp5]
    · rw [reg64_get_set_ne _ (by decide), hr14_5]
    · rw [reg64_get_set_ne _ (by decide), hr15_5]
    · rw [reg64_get_set_ne _ (by decide), hrsp5]
  have hmem6 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 m6.data.dmem := by
    rw [hm6]; exact hmem5
  clear hm6
  -- 32: MOV rdx, rbx (3 B -> 35)
  have hs6 := step_movReg64 hctx (atEntryCopy29 ctx.m rfl) hpc6
  rw [show jitInstrBytes (iMovReg64 .rdx .rbx) = 3 from rfl] at hs6
  refine ev_step1_bind hs6 fun m7 hm7 => ?_
  have hpc7 : m7.pc = ctx.baseAddr + Int64.ofNat 35 := by rw [hm7]
  have hrdi7 : m7.data.regs.get64 .rdi = ctx.inPtr := by
    rw [hm7]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrdi6]
  have hrdx7 : m7.data.regs.get64 .rdx = ctx.arenaBase := by
    rw [hm7]; dsimp only; rw [reg64_get_set_eq, hpin6.rbx]
  have hpin7 : EntryPinned ctx m7.data.regs := by
    rw [hm7]; dsimp only; exact hpin6.set_copy (by simp)
  have hmem7 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 m7.data.dmem := by
    rw [hm7]; exact hmem6
  clear hm7
  -- 35: MOV rcx, rsi (3 B -> 38 = jitCopyLoopOff)
  have hs7 := step_movReg64 hctx (atEntryCopy29 ctx.m rfl) hpc7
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
      (∀ j, idx ≤ j → j < ctx.arenaLen → buf[j]? = some 0) →
      ms.pc = ctx.baseAddr + Int64.ofNat jitCopyLoopOff →
      ms.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 idx →
      ms.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 idx →
      ms.data.regs.get64 .rcx = BitVec.ofNat 64 rem →
      EntryPinned ctx ms.data.regs →
      JitCopyMemInv ctx buf fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' =>
          ms'.pc = ctx.baseAddr + Int64.ofNat jitAbiInitOff ∧
          EntryPinned ctx ms'.data.regs ∧
          JitCopyMemInv ctx (ctx.inBs ++ List.replicate (ctx.m.outLen + scrLen) 0) fw
            ms'.data.dmem) ms := by
  have hat38 : AtByteOff (lowerMod ctx.m) 0 38 (iCmpImm0 .rcx) := atEntryCopy29 ctx.m rfl
  have hat42 : AtByteOff (lowerMod ctx.m) 0 42 (iJccRel .z jitAbiInitOff) := atEntryCopy29 ctx.m rfl
  have hat48 : AtByteOff (lowerMod ctx.m) 0 48 (iLoad8Z .rax .rdi 0) := atEntryCopy29 ctx.m rfl
  have hat52 : AtByteOff (lowerMod ctx.m) 0 52 (iStore8 .rdx .rax 0) := atEntryCopy29 ctx.m rfl
  have hat54 : AtByteOff (lowerMod ctx.m) 0 54 (iAddImm64 .rdi 1) := atEntryCopy29 ctx.m rfl
  have hat58 : AtByteOff (lowerMod ctx.m) 0 58 (iAddImm64 .rdx 1) := atEntryCopy29 ctx.m rfl
  have hat62 : AtByteOff (lowerMod ctx.m) 0 62 (iSubImm64 .rcx 1) := atEntryCopy29 ctx.m rfl
  have hat66 : AtByteOff (lowerMod ctx.m) 0 66 (iJmpRel 66 jitCopyLoopOff) :=
    atEntryCopy29 ctx.m rfl
  intro rem
  induction rem with
  | zero =>
    intro idx buf ms hsum hbufLen hpre hzero hpc _ _ hrcx hpin hmem
    have hs38 := step_cmpImm0 hctx hat38 hpc
    rw [show jitInstrBytes (iCmpImm0 .rcx) = 4 from rfl] at hs38
    refine ev_step1 hs38 ?_
    have hs42 := step_jccRel hctx hat42
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat 42 }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = true := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]; decide
    rw [hzf] at hs42; simp only [↓reduceIte] at hs42
    have hbufEq : buf = ctx.inBs ++ List.replicate (ctx.m.outLen + scrLen) 0 := by
      apply List.ext_getElem
      · simp [hbufLen, harenaEq]; omega
      · intro j hj1 hj2
        by_cases hlt : j < ctx.inBs.length
        · have hp := hpre j (by omega)
          rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlt] at hp
          rw [Option.some.inj hp, List.getElem_append_left hlt]
        · have hz' := hzero j (by omega) (by omega)
          rw [List.getElem?_eq_getElem hj1] at hz'
          rw [Option.some.inj hz', List.getElem_append_right (by omega), List.getElem_replicate]
    rw [hbufEq] at hmem
    exact ev_step1 hs42 (.done _ ⟨rfl, hpin, hmem⟩)
  | succ rem' ih =>
    intro idx buf ms hsum hbufLen hpre hzero hpc hrdi hrdx hrcx hpin hmem
    have hinLt : idx < ctx.inBs.length := by omega
    have hbufIdxLt : idx < buf.length := by omega
    have hremLt : rem' + 1 < 2 ^ 64 := by
      have hi := hctx.in_le; dsimp only [maxBufLen] at hi; omega
    -- 38: CMP rcx, 0 (4 B -> 42)
    have hs38 := step_cmpImm0 hctx hat38 hpc
    rw [show jitInstrBytes (iCmpImm0 .rcx) = 4 from rfl] at hs38
    refine ev_step1 hs38 ?_
    -- 42: JZ 71 (not taken, 6 B -> 48)
    have hs42 := step_jccRel hctx hat42
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat 42 }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = false := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]
      apply decide_eq_false
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at hn; omega
    rw [hzf, jitInstrBytes_iJccRel] at hs42
    simp only [Bool.false_eq_true, ↓reduceIte] at hs42
    refine ev_step1 hs42 ?_
    let ms0 : MachineState :=
      { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
        pc := ctx.baseAddr + Int64.ofNat 48 }
    -- 48: MOVZX rax, byte ptr [rdi + 0] (4 B -> 52)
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
    have hs48 := step_load8Z hctx hat48 (ms := ms0) rfl (by rw [hrdi0]; exact hldIn)
    rw [show jitInstrBytes (iLoad8Z .rax .rdi 0) = 4 from rfl] at hs48
    refine ev_step1_bind hs48 fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 52 := by rw [hms1]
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
    -- 52: MOV byte ptr [rdx + 0], al (2 B -> 54)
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
    have hs52 := step_store8 hctx hat52 hpc1 (by rw [hrdx0]; exact hldBuf)
    rw [show jitInstrBytes (iStore8 .rdx .rax 0) = 2 from rfl] at hs52
    refine ev_step1_bind hs52 fun ms2 hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 54 := by rw [hms2]
    have hregs2 : ms2.data.regs = ms1.data.regs := by rw [hms2]
    have hmem2 : JitCopyMemInv ctx (buf.set idx b) fw ms2.data.dmem := by
      rw [hms2]; dsimp only; rw [hrdx0, hrax1, htake8]
      unfold JitCopyMemInv; dsimp only [sp0] at hstBuf; sep_ac hstBuf
    clear hms2
    -- 54: ADD rdi, 1 (4 B -> 58)
    have hs54 := step_addImm64 hctx hat54 hpc2
    rw [show jitInstrBytes (iAddImm64 .rdi 1) = 4 from rfl] at hs54
    refine ev_step1_flags_bind hs54 fun ms3 _ hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat 58 := by rw [hms3]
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
    -- 58: ADD rdx, 1 (4 B -> 62)
    have hs58 := step_addImm64 hctx hat58 hpc3
    rw [show jitInstrBytes (iAddImm64 .rdx 1) = 4 from rfl] at hs58
    refine ev_step1_flags_bind hs58 fun ms4 _ hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat 62 := by rw [hms4]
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
    -- 62: SUB rcx, 1 (4 B -> 66)
    have hs62 := step_subImm64 hctx hat62 hpc4
    rw [show jitInstrBytes (iSubImm64 .rcx 1) = 4 from rfl] at hs62
    refine ev_step1_flags_bind hs62 fun ms5 _ hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat 66 := by rw [hms5]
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
    -- 66: JMP jitCopyLoopOff
    refine ev_step1 (step_jmpRel hctx hat66 hpc5) ?_
    refine ih (idx + 1) (buf.set idx b)
      { data := ms5.data, pc := ctx.baseAddr + Int64.ofNat jitCopyLoopOff }
      (by omega) (by rw [List.length_set]; exact hbufLen) ?_ ?_ rfl
      hrdi5 hrdx5 hrcx5 hpin5 hmem5
    · intro j hj
      by_cases hjeq : j = idx
      · subst hjeq
        rw [List.getElem?_set_self hbufIdxLt, List.getElem?_eq_getElem hinLt]
      · rw [List.getElem?_set_ne (by omega)]; exact hpre j (by omega)
    · intro j hj1 hj2
      rw [List.getElem?_set_ne (by omega)]; exact hzero j (by omega) hj2

private theorem sim_init_abi_and_call {ctx : JitCtx} (hctx : JitCtxOk ctx) {scrLen : Nat}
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
    (hfwLen : fw0.length = jitFrameBufWords ctx.m.maxDepth)
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat jitAbiInitOff)
    (hpin : EntryPinned ctx ms.data.regs)
    (hmem : JitMemInv ctx st0.mem fw0 (ctx.m.maxDepth + 1) [] ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (JitStateInv ctx st0) ms := by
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
  -- 71: MOV qword ptr [r15 + 0], 0 (7 B -> 78)
  obtain ⟨⟨z0, hz0⟩, hst0⟩ := jitMemInv_store_frame (idx := 2) 0#64 hmem (hslotLt 0 (by decide))
  have hs71 := step_storeImm64 hctx (atEntryAbi71 ctx.m rfl) hpc
    (by rw [hr15Slot _ 0 hpin.r15]; exact hz0)
  rw [show jitInstrBytes (iStoreImm64 .r15 0 0) = 7 from rfl] at hs71
  refine ev_step1_bind hs71 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat 78 := by rw [hms1]
  have hpin1 : EntryPinned ctx ms1.data.regs := by rw [hms1]; exact hpin
  let fw1 := fw0.set 2 0#64
  have hmem1 : JitMemInv ctx st0.mem fw1 (ctx.m.maxDepth + 1) [] ms1.data.dmem := by
    rw [hms1]; dsimp only; rw [hr15Slot _ 0 hpin.r15]; exact hst0
  clear hms1
  -- 78: MOV [r15 + 8], rsi (4 B -> 82)
  obtain ⟨⟨z1, hz1⟩, hst1⟩ := jitMemInv_store_frame (idx := 3)
    (BitVec.ofNat 64 ctx.inBs.length) hmem1 (by simp [fw1]; exact hslotLt 1 (by decide))
  have hs78 := step_store64 hctx (atEntryAbi71 ctx.m rfl) hpc1
    (by rw [hr15Slot _ 1 hpin1.r15]; exact hz1)
  rw [show jitInstrBytes (iStore64 .r15 .rsi 8) = 4 from rfl] at hs78
  refine ev_step1_bind hs78 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat 82 := by rw [hms2]
  have hpin2 : EntryPinned ctx ms2.data.regs := by rw [hms2]; exact hpin1
  let fw2 := fw1.set 3 (BitVec.ofNat 64 ctx.inBs.length)
  have hmem2 : JitMemInv ctx st0.mem fw2 (ctx.m.maxDepth + 1) [] ms2.data.dmem := by
    rw [hms2]; dsimp only; rw [hr15Slot _ 1 hpin1.r15, hpin1.rsi]; exact hst1
  clear hms2
  -- 82: MOV [r15 + 16], rsi (4 B -> 86)
  obtain ⟨⟨z2, hz2⟩, hst2⟩ := jitMemInv_store_frame (idx := 4)
    (BitVec.ofNat 64 ctx.inBs.length) hmem2 (by simp [fw2, fw1]; exact hslotLt 2 (by decide))
  have hs82 := step_store64 hctx (atEntryAbi71 ctx.m rfl) hpc2
    (by rw [hr15Slot _ 2 hpin2.r15]; exact hz2)
  rw [show jitInstrBytes (iStore64 .r15 .rsi 16) = 4 from rfl] at hs82
  refine ev_step1_bind hs82 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat 86 := by rw [hms3]
  have hpin3 : EntryPinned ctx ms3.data.regs := by rw [hms3]; exact hpin2
  let fw3 := fw2.set 4 (BitVec.ofNat 64 ctx.inBs.length)
  have hmem3 : JitMemInv ctx st0.mem fw3 (ctx.m.maxDepth + 1) [] ms3.data.dmem := by
    rw [hms3]; dsimp only; rw [hr15Slot _ 2 hpin2.r15, hpin2.rsi]; exact hst2
  clear hms3
  -- 86: MOV [r15 + 24], r9 (4 B -> 90)
  obtain ⟨⟨z3, hz3⟩, hst3⟩ := jitMemInv_store_frame (idx := 5)
    (BitVec.ofNat 64 ctx.m.outLen) hmem3 (by simp [fw3, fw2, fw1]; exact hslotLt 3 (by decide))
  have hs86 := step_store64 hctx (atEntryAbi71 ctx.m rfl) hpc3
    (by rw [hr15Slot _ 3 hpin3.r15]; exact hz3)
  rw [show jitInstrBytes (iStore64 .r15 .r9 24) = 4 from rfl] at hs86
  refine ev_step1_bind hs86 fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat 90 := by rw [hms4]
  have hpin4 : EntryPinned ctx ms4.data.regs := by rw [hms4]; exact hpin3
  let fw4 := fw3.set 5 (BitVec.ofNat 64 ctx.m.outLen)
  have hmem4 : JitMemInv ctx st0.mem fw4 (ctx.m.maxDepth + 1) [] ms4.data.dmem := by
    rw [hms4]; dsimp only; rw [hr15Slot _ 3 hpin3.r15, hpin3.r9]; exact hst3
  clear hms4
  -- 90: MOV rax, rsi (3 B -> 93)
  have hs90 := step_movReg64 hctx (atEntryAbi71 ctx.m rfl) hpc4
  rw [show jitInstrBytes (iMovReg64 .rax .rsi) = 3 from rfl] at hs90
  refine ev_step1_bind hs90 fun ms5 hms5 => ?_
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat 93 := by rw [hms5]
  have hrax5 : ms5.data.regs.get64 .rax = BitVec.ofNat 64 ctx.inBs.length := by
    rw [hms5]; dsimp only; rw [reg64_get_set_eq, hpin4.rsi]
  have hpin5 : EntryPinned ctx ms5.data.regs := by
    rw [hms5]; dsimp only; exact hpin4.set_copy (by simp)
  have hmem5 : JitMemInv ctx st0.mem fw4 (ctx.m.maxDepth + 1) [] ms5.data.dmem := by
    rw [hms5]; exact hmem4
  clear hms5
  -- 93: ADD rax, r9 (3 B -> 96)
  have hs93 := step_addReg64 hctx (atEntryAbi71 ctx.m rfl) hpc5
  rw [show jitInstrBytes (iAddReg64 .rax .r9) = 3 from rfl] at hs93
  refine ev_step1_flags_bind hs93 fun ms6 _ hms6 => ?_
  have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat 96 := by rw [hms6]
  have hrax6 : ms6.data.regs.get64 .rax = BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen) := by
    rw [hms6]; dsimp only; rw [reg64_get_set_eq, hrax5, hpin5.r9, ← BitVec.ofNat_add]
  have hpin6 : EntryPinned ctx ms6.data.regs := by
    rw [hms6]; dsimp only; exact hpin5.set_copy (by simp)
  have hmem6 : JitMemInv ctx st0.mem fw4 (ctx.m.maxDepth + 1) [] ms6.data.dmem := by
    rw [hms6]; exact hmem5
  clear hms6
  -- 96: MOV [r15 + 32], rax (4 B -> 100)
  obtain ⟨⟨z4, hz4⟩, hst4⟩ := jitMemInv_store_frame (idx := 6)
    (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen)) hmem6
    (by simp [fw4, fw3, fw2, fw1]; exact hslotLt 4 (by decide))
  have hs96 := step_store64 hctx (atEntryAbi71 ctx.m rfl) hpc6
    (by rw [hr15Slot _ 4 hpin6.r15]; exact hz4)
  rw [show jitInstrBytes (iStore64 .r15 .rax 32) = 4 from rfl] at hs96
  refine ev_step1_bind hs96 fun ms7 hms7 => ?_
  have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat 100 := by rw [hms7]
  have hrax7 : ms7.data.regs.get64 .rax = BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen) := by
    rw [hms7]; exact hrax6
  have hpin7 : EntryPinned ctx ms7.data.regs := by rw [hms7]; exact hpin6
  let fw5 := fw4.set 6 (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen))
  have hmem7 : JitMemInv ctx st0.mem fw5 (ctx.m.maxDepth + 1) [] ms7.data.dmem := by
    rw [hms7]; dsimp only; rw [hr15Slot _ 4 hpin6.r15, hrax6]; exact hst4
  clear hms7
  -- 100: MOV rdx, rbp (3 B -> 103)
  have hs100 := step_movReg64 hctx (atEntryAbi71 ctx.m rfl) hpc7
  rw [show jitInstrBytes (iMovReg64 .rdx .rbp) = 3 from rfl] at hs100
  refine ev_step1_bind hs100 fun ms8 hms8 => ?_
  have hpc8 : ms8.pc = ctx.baseAddr + Int64.ofNat 103 := by rw [hms8]
  have hrax8 : ms8.data.regs.get64 .rax = BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen) := by
    rw [hms8]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax7]
  have hrdx8 : ms8.data.regs.get64 .rdx = BitVec.ofNat 64 ctx.arenaLen := by
    rw [hms8]; dsimp only; rw [reg64_get_set_eq, hpin7.rbp]
  have hpin8 : EntryPinned ctx ms8.data.regs := by
    rw [hms8]; dsimp only; exact hpin7.set_copy (by simp)
  have hmem8 : JitMemInv ctx st0.mem fw5 (ctx.m.maxDepth + 1) [] ms8.data.dmem := by
    rw [hms8]; exact hmem7
  clear hms8
  -- 103: SUB rdx, rax (3 B -> 106)
  have hs103 := step_subReg64 hctx (atEntryAbi71 ctx.m rfl) hpc8
  rw [show jitInstrBytes (iSubReg64 .rdx .rax) = 3 from rfl] at hs103
  refine ev_step1_bind hs103 fun ms9 hms9 => ?_
  have hpc9 : ms9.pc = ctx.baseAddr + Int64.ofNat 106 := by rw [hms9]
  have hrdx9 : ms9.data.regs.get64 .rdx = BitVec.ofNat 64 scrLen := by
    rw [hms9]; dsimp only; rw [reg64_get_set_eq, hrdx8, hrax8]
    rw [harenaEq, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have hpin9 : EntryPinned ctx ms9.data.regs := by
    rw [hms9]; dsimp only; exact hpin8.set_copy (by simp)
  have hmem9 : JitMemInv ctx st0.mem fw5 (ctx.m.maxDepth + 1) [] ms9.data.dmem := by
    rw [hms9]; exact hmem8
  clear hms9
  -- 106: MOV [r15 + 40], rdx (4 B -> 110)
  obtain ⟨⟨z5, hz5⟩, hst5⟩ := jitMemInv_store_frame (idx := 7) (BitVec.ofNat 64 scrLen) hmem9
    (by simp [fw5, fw4, fw3, fw2, fw1]; exact hslotLt 5 (by decide))
  have hs106 := step_store64 hctx (atEntryAbi71 ctx.m rfl) hpc9
    (by rw [hr15Slot _ 5 hpin9.r15]; exact hz5)
  rw [show jitInstrBytes (iStore64 .r15 .rdx 40) = 4 from rfl] at hs106
  refine ev_step1_bind hs106 fun ms10 hms10 => ?_
  have hpc10 : ms10.pc = ctx.baseAddr + Int64.ofNat 110 := by rw [hms10]
  have hpin10 : EntryPinned ctx ms10.data.regs := by rw [hms10]; exact hpin9
  let fw6 := fw5.set 7 (BitVec.ofNat 64 scrLen)
  have hmem10 : JitMemInv ctx st0.mem fw6 (ctx.m.maxDepth + 1) [] ms10.data.dmem := by
    rw [hms10]; dsimp only; rw [hr15Slot _ 5 hpin9.r15, hrdx9]; exact hst5
  clear hms10
  -- 110: CALL jitEntryStubBytes (pushes jitOkOff = 115, jumps to fnStartOff ctx.m 0)
  let raOk := (ctx.baseAddr + Int64.ofNat jitOkOff).toBitVec
  obtain ⟨⟨zPush, hzPush⟩, hmemPushed⟩ := jitMemInv_push_ra hctx raOk (by simp) hmem10
  have hrspSub : ms10.data.regs.get64 .rsp - 8#64 =
      ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (0 + 1)) := by
    rw [hpin10.rsp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, jitSavedRegsBytes]
    have := (ctx.sEntry.regs.get64 .rsp).isLt; dsimp only [Width.bits]; omega
  have hs110 := step_callRel hctx (atEntryAbi71 ctx.m rfl) hpc10 (by rw [hrspSub]; exact hzPush)
  refine ev_step1_bind hs110 fun ms11 hms11 => ?_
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
    (by rw [hfr0, hdep0]; simp) hfw6Len hargs hcs0 hpc11 hrbx11 hrbp11 hr12_11 hr13_11 hr14_11
    hr15_11 hrsp11 hmem11

/-! ## 4. Top-Level Direct `byteSem` Specification (`jitCompileMod_spec_fuel`) & Corollaries -/

private theorem jitAbi_scratchWellFormed (inLen outLen scrLen maxDepth : Nat) :
    (jitAbi inLen outLen scrLen maxDepth).scratchWellFormed = true := by
  unfold NativeAbi.scratchWellFormed NativeAbi.outsWellFormed jitAbi NativeAbi.ofArgs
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
`Lqb0.InterpSpec.runSafeMod0 (sfiWrap p)` identically on every fuel-terminating input (both normal
`.ok (rc, outBuf)` returns with `status = 0` and SFI traps `.stuck` with `status = 1`). -/
theorem jitCompileMod_spec_fuel (p : FlatMod0) (inLen scrLen fuel : Nat) {img : CodeImage}
    (hcomp : jitCompileMod p = .ok img) :
    img.Spec byteSem (jitFuelDom p inLen scrLen fuel) jitEntrySym
      (jitAbi inLen (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth)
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
  refine ⟨⟨hcode.1, ⟨0, hcode.2.1, h0lt⟩, jitAbi_scratchWellFormed _ _ _ _⟩, ?_, ?_⟩
  · intro ins hdom
    simp only [jitFuelDom, jitDomBase, Bool.and_eq_true] at hdom
    exact NativeAbi.wellFormed_of_guardDom hdom.1.1.1.1
  · refine ⟨hsz63, jitStackBound m.maxDepth, hboundLe, by decide, ?_, ?_⟩
    · intro ins hdom
      simp only [jitFuelDom, jitDomBase, Bool.and_eq_true] at hdom
      exact conformingCall_of_dom x64Machine hsz63 ⟨0, hcode.2.1, h0lt⟩ (Nat.le_refl _)
        hdom.1.1.1.1
    · intro baseAddr hfit off hoff _ ins hdom inBufs scrBufs s ra R0 hconf
      have hoff0 : off = 0 := Option.some.inj (hoff.symm.trans hcode.2.1)
      subst hoff0
      simp only [jitFuelDom, jitDomBase, Bool.and_eq_true, decide_eq_true_eq] at hdom
      obtain ⟨⟨⟨⟨_, hinLenEq⟩, hinLe⟩, harenaLe⟩, hnofMatch⟩ := hdom
      have hwfAbi := hconf.abi_wf
      have hinsPos : 1 ≤ ins.size := by
        simp only [NativeAbi.wellFormed, jitAbi, NativeAbi.ofArgs, List.size_toArray,
          List.toList_toArray, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hwfAbi
        omega
      rcases hconf.matches_inputs with ⟨hinBufLen, hinBufEq⟩
      rcases hconf.matches_scratch with ⟨hscrBufLen, hscrBufEq⟩
      have hscr2 : scrBufs.length = 2 := by
        simpa [jitAbi, NativeAbi.ofArgs] using hscrBufLen
      rcases inBufs with _ | ⟨⟨inPtr, inBs⟩, inRest⟩
      · simp at hinBufLen; omega
      · rcases scrBufs with _ | ⟨⟨arenaBase, scr0⟩, _ | ⟨⟨frameBase, scr1⟩, _ | _⟩⟩
        · simp at hscr2
        · simp at hscr2
        · have hinBsEq : inBs = ins[0] := hinBufEq 0 (by omega)
          have hins0 : ins[0]! = inBs := by rw [hinBsEq, getElem!_pos ins 0 (by omega)]
          have hinLen : inBs.length = inLen := by rwa [hins0] at hinLenEq
          have hscr0Eq : scr0 = List.replicate (inLen + m.outLen + scrLen) 0 :=
            hscrBufEq 0 (by simp [jitAbi, NativeAbi.ofArgs])
          have hscr1Eq : scr1 = List.replicate (jitFrameBufBytes m.maxDepth) 0 :=
            hscrBufEq 1 (by simp [jitAbi, NativeAbi.ofArgs])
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
            have h := hargs 0 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, NativeAbi.ofArgs, evalNativeArg,
              List.getD] using h
          have ha1 : s.regs.get64 .rsi = BitVec.ofNat 64 inBs.length := by
            have h := hargs 1 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, NativeAbi.ofArgs, evalNativeArg,
              List.getD] using h
          have ha2 : s.regs.get64 .rdx = arenaBase := by
            have h := hargs 2 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, NativeAbi.ofArgs, evalNativeArg,
              List.getD] using h
          have ha3 : s.regs.get64 .rcx = BitVec.ofNat 64 ctx.arenaLen := by
            have h := hargs 3 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, NativeAbi.ofArgs, evalNativeArg, List.getD,
              hscr0Eq, ctx] using h
          have ha4 : s.regs.get64 .r8 = frameBase := by
            have h := hargs 4 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, NativeAbi.ofArgs, evalNativeArg,
              List.getD] using h
          have ha5 : s.regs.get64 .r9 = BitVec.ofNat 64 m.outLen := by
            have h := hargs 5 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            simpa [x64BenchAbi, x64ArgAt, jitAbi, NativeAbi.ofArgs, evalNativeArg, List.getD,
              UInt64.toBitVec_ofNat', m] using h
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
          have hscr1Arr : Eq (scr1.At frameBase) =
              array64 frameBase (List.replicate (jitFrameBufWords m.maxDepth) 0#64) := by
            rw [hscr1Eq]; exact replicate_zero_eq_array64 frameBase _ hfwBytesLt
          rw [hscr0Eq, hscr1Arr] at hmemArr
          have hmem0 :
              (Eq (ctx.inBs.At ctx.inPtr) ⋆
                Eq ((List.replicate ctx.arenaLen (0 : UInt8)).At ctx.arenaBase) ⋆
                array64 ctx.frameBase (List.replicate (jitFrameBufWords ctx.m.maxDepth) 0#64) ⋆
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
          have hnofSafe : runSafeMod0 m (encodeBytesU8 inBs) scrLen fuel ≠ .outOfFuel := by
            intro h; rw [hins0] at hnofMatch; rw [h] at hnofMatch; cases hnofMatch
          have hnofSteps : runStepsUnchecked ctx.m fuel st0 ≠ .outOfFuel := by
            intro h; apply hnofSafe; rw [← hrunEq]; unfold runUnchecked
            rw [hinit]; dsimp only; rw [h]
          -- Phase 1: entry pushes (`0..9`) + register pinning (`10..37`)
          have hevPush := sim_entry_pushes hctx hswLen hmem0
          have hevPin : Eventually (byteStep1 ctx.img ctx.baseAddr)
              (fun ms' =>
                ms'.pc = ctx.baseAddr + Int64.ofNat jitCopyLoopOff ∧
                ms'.data.regs.get64 .rdi = ctx.inPtr + BitVec.ofNat 64 0 ∧
                ms'.data.regs.get64 .rdx = ctx.arenaBase + BitVec.ofNat 64 0 ∧
                ms'.data.regs.get64 .rcx = BitVec.ofNat 64 ctx.inBs.length ∧
                EntryPinned ctx ms'.data.regs ∧
                JitCopyMemInv ctx (List.replicate ctx.arenaLen 0)
                  (List.replicate (jitFrameBufWords ctx.m.maxDepth) 0#64) ms'.data.dmem)
              ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
            refine ev_trans hevPush fun ms10 ⟨hpc10, hregs10, hcm10⟩ => ?_
            exact sim_entry_pin hctx hpc10 hregs10 ha0 ha1 ha2 ha3 ha4 ha5 hcm10
          -- Phase 2: input copy loop (`38..70`)
          have hevCopy : Eventually (byteStep1 ctx.img ctx.baseAddr)
              (fun ms' =>
                ms'.pc = ctx.baseAddr + Int64.ofNat jitAbiInitOff ∧
                EntryPinned ctx ms'.data.regs ∧
                JitMemInv ctx st0.mem (List.replicate (jitFrameBufWords ctx.m.maxDepth) 0#64)
                  (ctx.m.maxDepth + 1) [] ms'.data.dmem)
              ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
            refine ev_trans hevPin fun ms38 ⟨hpc38, hrdi38, hrdx38, hrcx38, hpin38, hcm38⟩ => ?_
            have hevLoop := sim_copy_input hctx harenaEq ctx.inBs.length 0
              (List.replicate ctx.arenaLen 0) ms38 (by omega) (List.length_replicate)
              (fun j hj => by omega)
              (fun j _ hj => by rw [List.getElem?_replicate]; simp [hj])
              hpc38 hrdi38 hrdx38 hrcx38 hpin38 hcm38
            refine eventually_weaken _ _ _ _ (fun ms71 ⟨hpc71, hpin71, hcm71⟩ => ?_) hevLoop
            refine ⟨hpc71, hpin71, ?_⟩
            unfold JitMemInv
            dsimp only
            rw [hmemBytes0, array64_nil]
            unfold JitCopyMemInv at hcm71
            dsimp only at hcm71
            sep_ac hcm71
          -- Phase 3: ABI init (`71..114`) + `fn0` prologue -> `JitStateInv ctx st0`
          have hevInit : Eventually (byteStep1 ctx.img ctx.baseAddr) (JitStateInv ctx st0)
              ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
            refine ev_trans hevCopy fun ms71 ⟨hpc71, hpin71, hjm71⟩ => ?_
            exact sim_init_abi_and_call hctx harenaEq hfs hinit hfn0Idx hpc0 hfr0 hdep0 hregs0
              (by rw [hmemLen0, ← harenaEq]) (List.length_replicate) hpc71 hpin71 hjm71
          -- Phase 4: `runStepsUnchecked` + epilogue (`L_ok` or `L_trap`)
          have hevFinal : Eventually (byteStep1 ctx.img ctx.baseAddr)
              (ReturnPost x64Machine ctx.sEntry ctx.ra (jitStackBound ctx.m.maxDepth) R0
                [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen), (1, 8)]
                (jitFuelPost p scrLen fuel ins))
              ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
            refine ev_trans hevInit fun ms0 hinv0 => ?_
            have hevRun := sim_runStepsUnchecked hctx fuel st0 ms0 hinv0 hnofSteps
            refine ev_trans hevRun fun msEnd hEnd => ?_
            have hpostEq :
                jitFuelPost p scrLen fuel ins = JitExecRel ctx.m ctx.inBs scrLen fuel := by
              funext obs; unfold jitFuelPost; rw [hins0]
            rw [hpostEq]
            cases hstRes : runStepsUnchecked ctx.m fuel st0 with
            | outOfFuel => exact absurd hstRes hnofSteps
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
          exact hevFinal
        · simp at hscr2

/-- Operational soundness corollary: every conforming x86-64 `byteSem` run of `jitCompileMod p` on
an admitted input satisfies `JitExecRel (sfiWrap p) inBs scrLen fuel obs`. -/
theorem jitCompileMod_returns_sound {p : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat}
    {img : CodeImage} {obs : NativeObs}
    (hcomp : jitCompileMod p = .ok img)
    (hdom : jitFuelDom p inBs.length scrLen fuel #[inBs] = true)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth) #[inBs] obs) :
    JitExecRel (sfiWrap p) inBs scrLen fuel obs := by
  have hp := CodeImage.post_of_returns (jitCompileMod_spec_fuel p inBs.length scrLen fuel hcomp)
    hdom hret
  simpa [jitFuelPost] using hp

/-- Per-input operational totality corollary: every admitted input has at least one conforming
x86-64 `byteSem` run satisfying `JitExecRel (sfiWrap p) inBs scrLen fuel obs`. -/
theorem jitCompileMod_exists_returns {p : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat}
    {img : CodeImage}
    (hcomp : jitCompileMod p = .ok img)
    (hdom : jitFuelDom p inBs.length scrLen fuel #[inBs] = true) :
    ∃ obs,
      img.Returns byteSem jitEntrySym
        (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth) #[inBs] obs ∧
      JitExecRel (sfiWrap p) inBs scrLen fuel obs := by
  obtain ⟨obs, hret, hp⟩ :=
    CodeImage.exists_returns_of_spec (jitCompileMod_spec_fuel p inBs.length scrLen fuel hcomp) hdom
  exact ⟨obs, hret, by simpa [jitFuelPost] using hp⟩

/-- Direct `evalFuelFree` refinement for x86-64 `byteSem`: whenever `runSafeMod0 p ... fuel = .ok`
and `jitCompileMod p = .ok img`, every conforming x86-64 `byteSem` run returns `status = 0` and
`decodeJitOk` equals `some (evalFuelFree prog (encodeBytesU8 inBs) scrLen h)`! -/
theorem jitCompileMod_returns_ok_eq_evalFuelFree {prog : Nat} {p : FlatMod0} {inBs : List UInt8}
    {scrLen fuel : Nat} {img : CodeImage} {obs : NativeObs} {res : Nat × Nat}
    (hdec : decodeMod0 prog = some p)
    (hcomp : jitCompileMod p = .ok img)
    (hrun : runSafeMod0 p (encodeBytesU8 inBs) scrLen fuel = .ok res)
    (hdom : jitFuelDom p inBs.length scrLen (2 * fuel) #[inBs] = true)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi inBs.length (sfiWrap p).outLen scrLen (sfiWrap p).maxDepth) #[inBs] obs)
    (h : ∃ e, (runSafeLqb0 prog (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk) :
    decodeJitOk inBs.length (sfiWrap p).outLen obs =
      some (evalFuelFree prog (encodeBytesU8 inBs) scrLen h) := by
  have hrel := jitCompileMod_returns_sound hcomp hdom hret
  have hwrap : runSafeMod0 (sfiWrap p) (encodeBytesU8 inBs) scrLen (2 * fuel) = .ok res :=
    sfiWrap_preserves_ok p (encodeBytesU8 inBs) scrLen fuel res hrun
  rcases res with ⟨rc, outBuf⟩
  obtain ⟨hsz, _, _, hmatch⟩ := hrel
  rw [hwrap] at hmatch
  obtain ⟨hst0, hrc, hout⟩ := hmatch
  have hspec : runSafeLqb0 prog (encodeBytesU8 inBs) scrLen fuel = .ok (rc, outBuf) := by
    unfold runSafeLqb0; rw [hdec]; exact hrun
  have heval : (rc, outBuf) = evalFuelFree prog (encodeBytesU8 inBs) scrLen h :=
    evalFuelFree_eq_soundOutcome h (fun _ hQ => runSafeLqb0_sound hQ hspec)
  unfold decodeJitOk
  simp only [hsz, hst0, beq_self_eq_true, Bool.and_self, ↓reduceIte, hrc, hout, heval]

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64
