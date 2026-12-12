/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.ProofsOp
import LeanQbe.T.Logic.MemLemmas

/-!
# Full-Run Refinement, Entry/Epilogue Simulation, & `byteSem` `CodeImage.Spec` (`JitA64.ProofsRun`)

Composes:
1. `sim_runStepsUnchecked`: multi-step `byteStep1` induction over `SfiWrap.runStepsUnchecked`.
2. `sim_ok_epilogue` (`28..33`) and `sim_trap_epilogue` (`34..41`): status store (`0` or `1`),
   callee-saved register restore (`X19..X23`, `X30`, `SP`), `RET` to `ra`, and `ReturnPost`
   assembly (`ArenaReadsOuts` + `JitExecRel`).
3. `sim_copy_input` (`12..18`) and `sim_entryStub` (`0..27` + `sim_fnPrologue`): AAPCS64
   `Arm64ConformingCall` prologue, input byte copy into contiguous `[in | out | scr]` arena,
   6-register ABI initialization in frame 0, `BL fn0`, and `fn0` prologue.
4. Top-level closed `byteSem` specification `jitCompileMod_spec_fuel` plus corollaries
   `jitCompileMod_returns_sound`, `jitCompileMod_exists_returns`, and
   `jitCompileMod_returns_ok_eq_evalFuelFree`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel

public section

/-! ## 1. `Eventually` Transitivity & Multi-Step `runStepsUnchecked` Simulation -/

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

private theorem sp_sub48_align {ctx : JitCtx} (hctx : JitCtxOk ctx) :
    (UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)).toNat % 16 =
      0 := by
  change (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound).toNat % 16 = 0
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, jitStackBound]
  have hsp : ctx.sEntry.regs.SP.toBitVec.toNat % 16 = 0 := hctx.sp_align
  have hlt := ctx.sEntry.regs.SP.toBitVec.isLt
  omega

private theorem jitMemInv_load_saved {ctx : JitCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {dmem : Mem 64} {idx : Nat}
    (hmem : JitMemInv ctx mem fw dmem) (hi : idx < 6) :
    ∃ z, Mem.loadInt dmem
      ((ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) +
        BitVec.ofNat 64 (8 * idx)) 8 = some z ∧
      BitVec.ofInt 64 z = (savedStackWords ctx.sEntry)[idx]'(by
        dsimp only [savedStackWords]; simp; exact hi) := by
  have h1 : (array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
      (savedStackWords ctx.sEntry) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw ⋆ ctx.frameR)) dmem := by
    unfold JitMemInv at hmem
    sep_ac hmem
  exact mem_loadInt_array64 (by dsimp only [savedStackWords]; simp; exact hi) h1

private theorem jitMemInv_return_split {ctx : JitCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {dmem : Mem 64} {R0 : Mem 64 → Prop} {inRest : List (BitVec 64 × List UInt8)}
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (hmem : JitMemInv ctx mem fw dmem) :
    ∃ m', dmem =⋆ Eq m' ⋆
      region (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) jitStackBound ⋆ R0 := by
  have hreg : ∀ m, array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
      (savedStackWords ctx.sEntry) m →
      region (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) jitStackBound m := by
    intro m hm
    simpa [savedStackWords, jitStackBound] using
      array64_to_region (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
        (savedStackWords ctx.sEntry) (by change 8 * 6 ≤ 2 ^ 64; decide) hm
  unfold JitMemInv at hmem
  rw [hR] at hmem
  have hrearr :
      ((Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
          array64 ctx.frameBase fw ⋆ arenaMem inRest) ⋆
        (array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
          (savedStackWords ctx.sEntry) ⋆ R0)) dmem := by
    sep_ac hmem
  obtain ⟨m1, m2, hu, hd, _, hm2⟩ := sep_iff.mp hrearr
  have hm2' : (region (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) jitStackBound ⋆
      R0) m2 := sep_mono hreg hm2
  have hcomb : (Eq m1 ⋆
      (region (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) jitStackBound ⋆ R0))
      dmem := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2'⟩
  refine ⟨m1, ?_⟩
  sep_ac hcomb

private theorem jitMemInv_arenaReadsOuts {ctx : JitCtx} (hctx : JitCtxOk ctx)
    {mem : List Nat} {fw : List (BitVec 64)} {dmem : Mem 64} {statusBv : BitVec 64}
    {scr0 scr1 : List UInt8}
    (hmemLen : mem.length = ctx.arenaLen)
    (hfw0 : fw[0]? = some statusBv)
    (hmem : JitMemInv ctx mem fw dmem) :
    ArenaReadsOuts dmem [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)]
      #[(0, ctx.arenaLen), (1, 8)] #[memToBytes mem, Int.toBytes 8 statusBv.toInt] := by
  have h1 : (Eq ((memToBytes mem).At ctx.arenaBase) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
        array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
          (savedStackWords ctx.sEntry) ⋆ ctx.frameR)) dmem := by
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
          array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
            (savedStackWords ctx.sEntry) ⋆ ctx.frameR)) dmem := by
      unfold JitMemInv at hmem; sep_ac hmem
    have hload1 : dmem.loadBytes ctx.frameBase 8 = some (Int.toBytes 8 statusBv.toInt) :=
      mem_loadBytes_array64_head h2
    refine ⟨rfl, fun k hk => ?_⟩
    match k with
    | 0 => simpa [List.getD] using hload0
    | 1 => simpa [List.getD] using hload1
    | k + 2 => have : k + 2 < 2 := hk; omega

private theorem sim_restore_and_ret {ctx : JitCtx} (hctx : JitCtxOk ctx) {baseIdx : Nat}
    {rcBv statusBv : BitVec 64} {mem : List Nat} {fw : List (BitVec 64)}
    {scr0 scr1 : List UInt8} {R0 : Mem 64 → Prop} {inRest : List (BitVec 64 × List UInt8)}
    {Q : NativeObs → Prop} {ms : MachineState}
    (hg0 : (lowerMod ctx.m)[baseIdx + 0]? = some (iLdp64 .X19 .X20 .SP 0))
    (hg1 : (lowerMod ctx.m)[baseIdx + 1]? = some (iLdp64 .X21 .X22 .SP 16))
    (hg2 : (lowerMod ctx.m)[baseIdx + 2]? = some (iLdp64 .X23 .X30 .SP 32))
    (hg3 : (lowerMod ctx.m)[baseIdx + 3]? = some (iAddImm .SP .SP jitStackBound))
    (hg4 : (lowerMod ctx.m)[baseIdx + 4]? = some iRet)
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * baseIdx))
    (hx0 : ms.data.regs.X0 = UInt64.ofBitVec rcBv)
    (hsp : ms.data.regs.SP =
      UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound))
    (hhi : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r)
    (hmemLen : mem.length = ctx.arenaLen)
    (hfw0 : fw[0]? = some statusBv)
    (hmem : JitMemInv ctx mem fw ms.data.dmem)
    (hq : Q ⟨rcBv, #[memToBytes mem, Int.toBytes 8 statusBv.toInt]⟩) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (ReturnPost arm64Machine ctx.sEntry ctx.ra jitStackBound R0
        [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen), (1, 8)] Q) ms := by
  have hspAl : ms.data.regs.SP.toNat % 16 = 0 := by rw [hsp]; exact sp_sub48_align hctx
  let spLow := ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound
  have hspBv : ms.data.regs.SP.toBitVec = spLow := by
    rw [hsp, UInt64.toBitVec_ofBitVec]
  obtain ⟨z0, hz0, hbv0⟩ := jitMemInv_load_saved hmem (idx := 0) (by decide)
  obtain ⟨z1, hz1, hbv1⟩ := jitMemInv_load_saved hmem (idx := 1) (by decide)
  obtain ⟨z2, hz2, hbv2⟩ := jitMemInv_load_saved hmem (idx := 2) (by decide)
  obtain ⟨z3, hz3, hbv3⟩ := jitMemInv_load_saved hmem (idx := 3) (by decide)
  obtain ⟨z4, hz4, hbv4⟩ := jitMemInv_load_saved hmem (idx := 4) (by decide)
  obtain ⟨z5, hz5, hbv5⟩ := jitMemInv_load_saved hmem (idx := 5) (by decide)
  -- Step 0: LDP X19, X20, [SP, #0]
  have hz1' : Mem.loadInt ms.data.dmem (spLow + BitVec.ofNat 64 0 + 8#64) 8 = some z1 := by
    simpa [BitVec.add_zero] using hz1
  refine ev_step1_bind
    (step_ldp64_sp hctx (by simpa using hg0) hpc hspAl (by rw [hspBv]; exact hz0)
      (by rw [hspBv]; exact hz1')) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * (baseIdx + 1)) := by rw [hms1]
  have hx0_1 : ms1.data.regs.X0 = UInt64.ofBitVec rcBv := by rw [hms1]; exact hx0
  have hx19_1 : ms1.data.regs.X19 = ctx.sEntry.regs.X19 := by
    rw [hms1]; dsimp only; change UInt64.ofBitVec (BitVec.ofInt 64 z0) = _
    rw [hbv0]; exact UInt64.ofBitVec_toBitVec _
  have hx20_1 : ms1.data.regs.X20 = ctx.sEntry.regs.X20 := by
    rw [hms1]; dsimp only; change UInt64.ofBitVec (BitVec.ofInt 64 z1) = _
    rw [hbv1]; exact UInt64.ofBitVec_toBitVec _
  have hsp1 : ms1.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms1]; exact hsp
  have hhi1 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms1]; exact callee_hi_setXReg (callee_hi_setXReg hhi (by simp)) (by simp)
  have hdmem1 : ms1.data.dmem = ms.data.dmem := by rw [hms1]
  clear hms1
  -- Step 1: LDP X21, X22, [SP, #16]
  have hspAl1 : ms1.data.regs.SP.toNat % 16 = 0 := by rw [hsp1]; exact sp_sub48_align hctx
  have hspBv1 : ms1.data.regs.SP.toBitVec = spLow := by rw [hsp1, UInt64.toBitVec_ofBitVec]
  have hz3' : Mem.loadInt ms.data.dmem (spLow + BitVec.ofNat 64 16 + 8#64) 8 = some z3 := by
    rw [BitVec.add_assoc]; exact hz3
  refine ev_step1_bind
    (step_ldp64_sp hctx hg1 hpc1 hspAl1 (by rw [hdmem1, hspBv1]; exact hz2)
      (by rw [hdmem1, hspBv1]; exact hz3')) fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * (baseIdx + 2)) := by rw [hms2]
  have hx0_2 : ms2.data.regs.X0 = UInt64.ofBitVec rcBv := by rw [hms2]; exact hx0_1
  have hx19_2 : ms2.data.regs.X19 = ctx.sEntry.regs.X19 := by rw [hms2]; exact hx19_1
  have hx20_2 : ms2.data.regs.X20 = ctx.sEntry.regs.X20 := by rw [hms2]; exact hx20_1
  have hx21_2 : ms2.data.regs.X21 = ctx.sEntry.regs.X21 := by
    rw [hms2]; dsimp only; change UInt64.ofBitVec (BitVec.ofInt 64 z2) = _
    rw [hbv2]; exact UInt64.ofBitVec_toBitVec _
  have hx22_2 : ms2.data.regs.X22 = ctx.sEntry.regs.X22 := by
    rw [hms2]; dsimp only; change UInt64.ofBitVec (BitVec.ofInt 64 z3) = _
    rw [hbv3]; exact UInt64.ofBitVec_toBitVec _
  have hsp2 : ms2.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms2]; exact hsp1
  have hhi2 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms2]; exact callee_hi_setXReg (callee_hi_setXReg hhi1 (by simp)) (by simp)
  have hdmem2 : ms2.data.dmem = ms.data.dmem := by rw [hms2]; exact hdmem1
  clear hms2
  -- Step 2: LDP X23, X30, [SP, #32]
  have hspAl2 : ms2.data.regs.SP.toNat % 16 = 0 := by rw [hsp2]; exact sp_sub48_align hctx
  have hspBv2 : ms2.data.regs.SP.toBitVec = spLow := by rw [hsp2, UInt64.toBitVec_ofBitVec]
  have hz5' : Mem.loadInt ms.data.dmem (spLow + BitVec.ofNat 64 32 + 8#64) 8 = some z5 := by
    rw [BitVec.add_assoc]; exact hz5
  refine ev_step1_bind
    (step_ldp64_sp hctx hg2 hpc2 hspAl2 (by rw [hdmem2, hspBv2]; exact hz4)
      (by rw [hdmem2, hspBv2]; exact hz5')) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (baseIdx + 3)) := by rw [hms3]
  have hx0_3 : ms3.data.regs.X0 = UInt64.ofBitVec rcBv := by rw [hms3]; exact hx0_2
  have hx19_3 : ms3.data.regs.X19 = ctx.sEntry.regs.X19 := by rw [hms3]; exact hx19_2
  have hx20_3 : ms3.data.regs.X20 = ctx.sEntry.regs.X20 := by rw [hms3]; exact hx20_2
  have hx21_3 : ms3.data.regs.X21 = ctx.sEntry.regs.X21 := by rw [hms3]; exact hx21_2
  have hx22_3 : ms3.data.regs.X22 = ctx.sEntry.regs.X22 := by rw [hms3]; exact hx22_2
  have hx23_3 : ms3.data.regs.X23 = ctx.sEntry.regs.X23 := by
    rw [hms3]; dsimp only; change UInt64.ofBitVec (BitVec.ofInt 64 z4) = _
    rw [hbv4]; exact UInt64.ofBitVec_toBitVec _
  have hx30_3 : ms3.data.regs.X30 = ctx.ra.toUInt64 := by
    rw [hms3]; dsimp only; change UInt64.ofBitVec (BitVec.ofInt 64 z5) = _
    rw [hbv5]; change UInt64.ofBitVec ctx.sEntry.regs.X30.toBitVec = _
    rw [UInt64.ofBitVec_toBitVec, hctx.ra_eq]
  have hsp3 : ms3.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms3]; exact hsp2
  have hhi3 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms3]; exact callee_hi_setXReg (callee_hi_setXReg hhi2 (by simp)) (by simp)
  have hdmem3 : ms3.data.dmem = ms.data.dmem := by rw [hms3]; exact hdmem2
  clear hms3
  -- Step 3: ADD SP, SP, #48
  refine ev_step1_bind (step_addImm hctx hg3 hpc3) fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (4 * (baseIdx + 4)) := by rw [hms4]
  have hx0_4 : ms4.data.regs.X0 = UInt64.ofBitVec rcBv := by rw [hms4]; exact hx0_3
  have hx19_4 : ms4.data.regs.X19 = ctx.sEntry.regs.X19 := by rw [hms4]; exact hx19_3
  have hx20_4 : ms4.data.regs.X20 = ctx.sEntry.regs.X20 := by rw [hms4]; exact hx20_3
  have hx21_4 : ms4.data.regs.X21 = ctx.sEntry.regs.X21 := by rw [hms4]; exact hx21_3
  have hx22_4 : ms4.data.regs.X22 = ctx.sEntry.regs.X22 := by rw [hms4]; exact hx22_3
  have hx23_4 : ms4.data.regs.X23 = ctx.sEntry.regs.X23 := by rw [hms4]; exact hx23_3
  have hx30_4 : ms4.data.regs.X30 = ctx.ra.toUInt64 := by rw [hms4]; exact hx30_3
  have hsp4 : ms4.data.regs.SP = ctx.sEntry.regs.SP := by
    rw [hms4]
    change UInt64.ofBitVec (ms3.data.regs.SP.toBitVec + BitVec.ofNat 64 jitStackBound) = _
    rw [hsp3, UInt64.toBitVec_ofBitVec]
    dsimp only [spLow]
    rw [BitVec.sub_add_cancel]
  have hhi4 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms4.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms4]; intro r hr
    have hspEq : (ms3.data.regs.setRegOrSp64 .SP
        (ms3.data.regs.getRegOrSp64 .SP + BitVec.ofNat 64 jitStackBound)).getXReg r =
        ms3.data.regs.getXReg r := by
      cases r <;> rfl
    rw [hspEq]; exact hhi3 r hr
  have hdmem4 : ms4.data.dmem = ms.data.dmem := by rw [hms4]; exact hdmem3
  clear hms4
  -- Step 4: RET (jumps to X30 = ctx.ra)
  refine ev_step1 (step_ret hctx hg4 hpc4) (.done _ ?_)
  have hpcRa : Int64.ofInt ms4.data.regs.X30.toBitVec.signed = ctx.ra := by
    rw [hx30_4]
    exact int64_ofInt_signed ctx.ra
  have hcal : arm64BenchAbi.calleeSavedOk ctx.sEntry ms4.data := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hx19_4
    · exact hx20_4
    · exact hx21_4
    · exact hx22_4
    · exact hx23_4
    · exact hhi4 .X24 (by simp)
    · exact hhi4 .X25 (by simp)
    · exact hhi4 .X26 (by simp)
    · exact hhi4 .X27 (by simp)
    · exact hhi4 .X28 (by simp)
    · exact hhi4 .X29 (by simp)
  have hmem4 : JitMemInv ctx mem fw ms4.data.dmem := by rw [hdmem4]; exact hmem
  have hretGpr : (ms4.data.regs.getXReg .X0).toBitVec = rcBv := by
    change ms4.data.regs.X0.toBitVec = _; rw [hx0_4, UInt64.toBitVec_ofBitVec]
  refine ⟨hpcRa, hcal, hsp4, ⟨#[memToBytes mem, Int.toBytes 8 statusBv.toInt],
    jitMemInv_arenaReadsOuts hctx hmemLen hfw0 hmem4, ?_⟩,
    jitMemInv_return_split hR hmem4⟩
  dsimp only [arm64Machine, arm64BenchAbi]
  rw [hretGpr]
  exact hq

/-- Simulate the `L_ok` epilogue (`28..33`): writes `status = 0`, restores `X19..X23`, `X30`, and
`SP`, and executes `RET` to `ctx.ra`, establishing `ReturnPost` with `JitExecRel`. -/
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
      (ReturnPost arm64Machine ctx.sEntry ctx.ra jitStackBound R0
        [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen), (1, 8)]
        (JitExecRel ctx.m ctx.inBs scrLen fuel)) ms := by
  obtain ⟨fw, hfwLen, hmem⟩ := hok.fw_ex
  have hfw0Lt : 0 < fw.length := by
    rw [hfwLen]; unfold jitFrameBufWords; dsimp only [jitFrameHdrWords, jitFrameWords]; omega
  obtain ⟨⟨z0, hz0⟩, hmem1⟩ := jitMemInv_store_frame (idx := 0) 0#64 hmem hfw0Lt
  have hg28 : (lowerMod ctx.m)[28]? = some (iStr64 .XZR (.reg .X21) 0) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg29 : (lowerMod ctx.m)[29]? = some (iLdp64 .X19 .X20 .SP 0) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg30 : (lowerMod ctx.m)[30]? = some (iLdp64 .X21 .X22 .SP 16) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg31 : (lowerMod ctx.m)[31]? = some (iLdp64 .X23 .X30 .SP 32) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg32 : (lowerMod ctx.m)[32]? = some (iAddImm .SP .SP jitStackBound) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg33 : (lowerMod ctx.m)[33]? = some iRet := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have haddr0 : (ms.data.regs.getXReg .X21).toBitVec + BitVec.ofNat 64 0 =
      ctx.frameBase + BitVec.ofNat 64 (8 * 0) := by
    change ms.data.regs.X21.toBitVec + 0#64 = _
    rw [hok.x21, UInt64.toBitVec_ofBitVec]
  refine ev_step1_bind (step_str64_reg hctx hg28 hok.pc_eq (by rw [haddr0]; exact hz0))
    fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * 29) := by rw [hms1]
  have hx0_1 : ms1.data.regs.X0 = UInt64.ofBitVec (BitVec.ofNat 64 rc) := by
    rw [hms1]; dsimp only; rw [hok.x0_eq, u64_ofNat_eq_ofBitVec]
  have hsp1 : ms1.data.regs.SP =
      UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
    rw [hms1]; exact hok.sp
  have hhi1 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by rw [hms1]; exact hok.callee_hi
  have hmem1' : JitMemInv ctx mem (fw.set 0 0#64) ms1.data.dmem := by
    rw [hms1]; dsimp only; rw [haddr0]; exact hmem1
  clear hms1
  refine sim_restore_and_ret hctx (baseIdx := 29) (rcBv := BitVec.ofNat 64 rc) (statusBv := 0#64)
    hg29 hg30 hg31 hg32 hg33 hR hpc1 hx0_1 hsp1 hhi1 hok.mem_len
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

/-- Simulate the `L_trap` epilogue (`34..41`): writes `status = 1`, sets `X0 = 0`, restores
`X19..X23`, `X30`, and `SP`, and executes `RET` to `ctx.ra`, establishing `ReturnPost` with
`JitExecRel` for `.stuck`. -/
theorem sim_trap_epilogue {ctx : JitCtx} (hctx : JitCtxOk ctx)
    {scr0 scr1 : List UInt8} {R0 : Mem 64 → Prop} {inRest : List (BitVec 64 × List UInt8)}
    {scrLen fuel : Nat} {ms : MachineState}
    (hR : ctx.frameR = (arenaMem inRest ⋆ R0))
    (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen)
    (hrun : runSafeMod0 ctx.m (encodeBytesU8 ctx.inBs) scrLen fuel = .stuck)
    (htrap : JitAtTrap ctx ms) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (ReturnPost arm64Machine ctx.sEntry ctx.ra jitStackBound R0
        [(ctx.arenaBase, scr0), (ctx.frameBase, scr1)] #[(0, ctx.arenaLen), (1, 8)]
        (JitExecRel ctx.m ctx.inBs scrLen fuel)) ms := by
  obtain ⟨mem, fw, hmemLen, hfwLen, hmem⟩ := htrap.mem_ex
  have hfw0Lt : 0 < fw.length := by
    rw [hfwLen]; unfold jitFrameBufWords; dsimp only [jitFrameHdrWords, jitFrameWords]; omega
  have hg34 : (lowerMod ctx.m)[34]? = some (iMovz .X9 1 .LSL0) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg35 : (lowerMod ctx.m)[35]? = some (iStr64 (.reg .X9) (.reg .X21) 0) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg36 : (lowerMod ctx.m)[36]? = some (iMovz .X0 0 .LSL0) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg37 : (lowerMod ctx.m)[37]? = some (iLdp64 .X19 .X20 .SP 0) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg38 : (lowerMod ctx.m)[38]? = some (iLdp64 .X21 .X22 .SP 16) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg39 : (lowerMod ctx.m)[39]? = some (iLdp64 .X23 .X30 .SP 32) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg40 : (lowerMod ctx.m)[40]? = some (iAddImm .SP .SP jitStackBound) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg41 : (lowerMod ctx.m)[41]? = some iRet := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  -- Step 34: MOVZ X9, #1
  refine ev_step1_bind (step_movz hctx hg34 htrap.pc_eq) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * 35) := by rw [hms1]
  have hx9_1 : ms1.data.regs.X9 = UInt64.ofBitVec 1#64 := by rw [hms1]; rfl
  have hx21_1 : ms1.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms1]; exact htrap.x21
  have hsp1 : ms1.data.regs.SP =
      UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
    rw [hms1]; exact htrap.sp
  have hhi1 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms1]; exact callee_hi_setXReg htrap.callee_hi (by simp)
  have hmem1 : JitMemInv ctx mem fw ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  -- Step 35: STR X9, [X21, #0]
  obtain ⟨⟨z0, hz0⟩, hmem2⟩ := jitMemInv_store_frame (idx := 0) 1#64 hmem1 hfw0Lt
  have haddr0 : (ms1.data.regs.getXReg .X21).toBitVec + BitVec.ofNat 64 0 =
      ctx.frameBase + BitVec.ofNat 64 (8 * 0) := by
    change ms1.data.regs.X21.toBitVec + 0#64 = _
    rw [hx21_1, UInt64.toBitVec_ofBitVec]
  refine ev_step1_bind (step_str64_reg hctx hg35 hpc1 (by rw [haddr0]; exact hz0))
    fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * 36) := by rw [hms2]
  have hsp2 : ms2.data.regs.SP =
      UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
    rw [hms2]; exact hsp1
  have hhi2 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by rw [hms2]; exact hhi1
  have hmem2' : JitMemInv ctx mem (fw.set 0 1#64) ms2.data.dmem := by
    have hv9 : ms1.data.regs.getRegOrZr64 (.reg .X9) = 1#64 := by
      change ms1.data.regs.X9.toBitVec = _; rw [hx9_1, UInt64.toBitVec_ofBitVec]
    rw [hms2]; dsimp only; rw [haddr0, hv9]; exact hmem2
  clear hms2
  -- Step 36: MOVZ X0, #0
  refine ev_step1_bind (step_movz hctx hg36 hpc2) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * 37) := by rw [hms3]
  have hx0_3 : ms3.data.regs.X0 = UInt64.ofBitVec 0#64 := by rw [hms3]; rfl
  have hsp3 : ms3.data.regs.SP =
      UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
    rw [hms3]; exact hsp2
  have hhi3 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms3]; exact callee_hi_setXReg hhi2 (by simp)
  have hmem3 : JitMemInv ctx mem (fw.set 0 1#64) ms3.data.dmem := by rw [hms3]; exact hmem2'
  clear hms3
  refine sim_restore_and_ret hctx (baseIdx := 37) (rcBv := 0#64) (statusBv := 1#64)
    hg37 hg38 hg39 hg40 hg41 hR hpc3 hx0_3 hsp3 hhi3 hmemLen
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

/-! ## 3. Entry Stub Input-Copy Loop (`12..18`) & Full Entry Prologue (`0..27` + `fn0`) -/

private def JitCopyMemInv (ctx : JitCtx) (buf : List UInt8) (fw : List (BitVec 64))
    (dmem : Mem 64) : Prop :=
  (Eq (ctx.inBs.At ctx.inPtr) ⋆
    Eq (buf.At ctx.arenaBase) ⋆
    array64 ctx.frameBase fw ⋆
    array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
      (savedStackWords ctx.sEntry) ⋆
    ctx.frameR) dmem

private theorem sim_copy_input {ctx : JitCtx} (hctx : JitCtxOk ctx) {fw : List (BitVec 64)}
    {scrLen : Nat} (harenaEq : ctx.arenaLen = ctx.inBs.length + ctx.m.outLen + scrLen) :
    ∀ (rem idx : Nat) (buf : List UInt8) (ms : MachineState),
      idx + rem = ctx.inBs.length →
      buf.length = ctx.arenaLen →
      (∀ j < idx, buf[j]? = ctx.inBs[j]?) →
      (∀ j, idx ≤ j → j < ctx.arenaLen → buf[j]? = some 0) →
      ms.pc = ctx.baseAddr + Int64.ofNat (4 * 12) →
      ms.data.regs.X1 = UInt64.ofNat ctx.inBs.length →
      ms.data.regs.X5 = UInt64.ofNat ctx.m.outLen →
      ms.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 idx) →
      ms.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 idx) →
      ms.data.regs.X11 = UInt64.ofNat rem →
      ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
      ms.data.regs.X20 = UInt64.ofNat ctx.arenaLen →
      ms.data.regs.X21 = UInt64.ofBitVec ctx.frameBase →
      ms.data.regs.X22 = UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) →
      ms.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth →
      ms.data.regs.SP =
        UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) →
      (∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
        ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
      JitCopyMemInv ctx buf fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' =>
          ms'.pc = ctx.baseAddr + Int64.ofNat (4 * 19) ∧
          ms'.data.regs.X1 = UInt64.ofNat ctx.inBs.length ∧
          ms'.data.regs.X5 = UInt64.ofNat ctx.m.outLen ∧
          ms'.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase ∧
          ms'.data.regs.X20 = UInt64.ofNat ctx.arenaLen ∧
          ms'.data.regs.X21 = UInt64.ofBitVec ctx.frameBase ∧
          ms'.data.regs.X22 = UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) ∧
          ms'.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth ∧
          ms'.data.regs.SP =
            UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) ∧
          (∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
            ms'.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) ∧
          JitCopyMemInv ctx (ctx.inBs ++ List.replicate (ctx.m.outLen + scrLen) 0) fw
            ms'.data.dmem) ms := by
  intro rem
  induction rem with
  | zero =>
    intro idx buf ms hsum hbufLen hpre hzero hpc hx1 hx5 _ _ hx11 hx19 hx20 hx21 hx22 hx23 hsp
      hhi hmem
    have hg12 : (lowerMod ctx.m)[12]? = some (iCbz .X11 (relBytes 28)) := by
      rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
    have hstep := step_cbz hctx hg12 hpc (toIdx := 19) (by omega)
    have hz : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = true := by
      change (ms.data.regs.X11.toBitVec == 0#64) = true; rw [hx11]; rfl
    rw [hz] at hstep; simp only [↓reduceIte] at hstep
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
    exact ev_step1 hstep (.done _ ⟨rfl, hx1, hx5, hx19, hx20, hx21, hx22, hx23, hsp, hhi, hmem⟩)
  | succ rem' ih =>
    intro idx buf ms hsum hbufLen hpre hzero hpc hx1 hx5 hx9 hx10 hx11 hx19 hx20 hx21 hx22 hx23 hsp
      hhi hmem
    have hg12 : (lowerMod ctx.m)[12]? = some (iCbz .X11 (relBytes 28)) := by
      rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
    have hg13 : (lowerMod ctx.m)[13]? = some (iLdrb .X12 (.reg .X9) 0) := by
      rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
    have hg14 : (lowerMod ctx.m)[14]? = some (iStrb .X12 (.reg .X10) 0) := by
      rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
    have hg15 : (lowerMod ctx.m)[15]? = some (iAddImm (.reg .X9) (.reg .X9) 1) := by
      rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
    have hg16 : (lowerMod ctx.m)[16]? = some (iAddImm (.reg .X10) (.reg .X10) 1) := by
      rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
    have hg17 : (lowerMod ctx.m)[17]? = some (iSubImm (.reg .X11) (.reg .X11) 1) := by
      rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
    have hg18 : (lowerMod ctx.m)[18]? = some (iB (relBytes (-24))) := by
      rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
    have hinLt : idx < ctx.inBs.length := by omega
    have hbufIdxLt : idx < buf.length := by omega
    have hremLt : rem' + 1 < 2 ^ 64 := by
      have hi := hctx.in_le; dsimp only [maxBufLen] at hi; omega
    -- Step 12: CBZ X11, +28 (not taken)
    have hstep12 := step_cbz hctx hg12 hpc (toIdx := 19) (by omega)
    have hnz : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = false := by
      change (ms.data.regs.X11.toBitVec == 0#64) = false
      rw [hx11, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at this
      change rem' + 1 = 0 at this; omega
    rw [hnz] at hstep12; simp only [Bool.false_eq_true, ↓reduceIte] at hstep12
    refine ev_step1 hstep12 ?_
    -- Step 13: LDRB X12, [X9, #0]
    let b := ctx.inBs[idx]'hinLt
    have hsliceIn : (ctx.inBs.drop idx).take 1 = [b] := by
      rw [List.drop_eq_getElem_cons hinLt]; rfl
    have hinSz : ctx.inBs.length ≤ 2 ^ 64 := by
      have hi := hctx.in_le; dsimp only [maxBufLen] at hi; omega
    have hldIn : Mem.loadInt ms.data.dmem (ctx.inPtr + BitVec.ofNat 64 idx) 1 =
        some (Int.ofBytes [b]) := by
      have h1 : (Eq (ctx.inBs.At ctx.inPtr) ⋆
          (Eq (buf.At ctx.arenaBase) ⋆ array64 ctx.frameBase fw ⋆
            array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
              (savedStackWords ctx.sEntry) ⋆ ctx.frameR)) ms.data.dmem := by
        unfold JitCopyMemInv at hmem; sep_ac hmem
      have hl := mem_loadInt_bytes_slice (addr := idx) (w := 1) hinSz (by omega) h1
      rwa [hsliceIn] at hl
    have hx9Addr : (ms.data.regs.getXReg .X9).toBitVec + BitVec.ofNat 64 0 =
        ctx.inPtr + BitVec.ofNat 64 idx := by
      change ms.data.regs.X9.toBitVec + 0#64 = _
      rw [hx9, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
    refine ev_step1_bind
      (step_ldrb_reg hctx hg13 (ms := { data := ms.data, pc := _ }) rfl
        (by rw [hx9Addr]; exact hldIn)) fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * 14) := by rw [hms1]
    have hx12_1 : ms1.data.regs.X12 = UInt64.ofBitVec (b.toBitVec.zeroExtend 64) := by
      rw [hms1]; dsimp only
      apply congrArg UInt64.ofBitVec
      have hbv8 : BitVec.ofInt 8 (Int.ofBytes [b]) = b.toBitVec := by
        apply BitVec.eq_of_toNat_eq
        simp only [Int.ofBytes_cons, BitVec.toNat_ofInt]
        have hlt : b.toNat < 256 := b.toFin.isLt
        change ((0 * 256 + (b.toNat : Int)) % 256).toNat = b.toNat
        omega
      rw [hbv8]
    have hx1_1 : ms1.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by rw [hms1]; exact hx1
    have hx5_1 : ms1.data.regs.X5 = UInt64.ofNat ctx.m.outLen := by rw [hms1]; exact hx5
    have hx9_1 : ms1.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 idx) := by
      rw [hms1]; exact hx9
    have hx10_1 : ms1.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 idx) := by
      rw [hms1]; exact hx10
    have hx11_1 : ms1.data.regs.X11 = UInt64.ofNat (rem' + 1) := by rw [hms1]; exact hx11
    have hx19_1 : ms1.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms1]; exact hx19
    have hx20_1 : ms1.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms1]; exact hx20
    have hx21_1 : ms1.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms1]; exact hx21
    have hx22_1 : ms1.data.regs.X22 =
        UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) := by
      rw [hms1]; exact hx22
    have hx23_1 : ms1.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth := by rw [hms1]; exact hx23
    have hsp1 : ms1.data.regs.SP =
        UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
      rw [hms1]; exact hsp
    have hhi1 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
        ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms1]; exact callee_hi_setXReg hhi (by simp)
    have hmem1 : JitCopyMemInv ctx buf fw ms1.data.dmem := by rw [hms1]; exact hmem
    clear hms1
    -- Step 14: STRB X12, [X10, #0]
    have hbufSz : buf.length ≤ 2 ^ 64 := by
      have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
    have hbufSep : (Eq (buf.At ctx.arenaBase) ⋆
        (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
          array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
            (savedStackWords ctx.sEntry) ⋆ ctx.frameR)) ms1.data.dmem := by
      unfold JitCopyMemInv at hmem1; sep_ac hmem1
    have htake8 : (((b.toBitVec.zeroExtend 64).take 32).take 8) = b.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.take, BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      have hlt : b.toNat < 256 := b.toFin.isLt
      change ((b.toNat % 2 ^ 64) >>> 0 % 2 ^ 32) >>> 0 % 2 ^ 8 = b.toNat
      simp only [Nat.shiftRight_zero]; omega
    obtain ⟨hldBuf, hstBuf⟩ :=
      mem_storeInt_bytes_slice (addr := idx) (w := 1) b.toBitVec.toInt hbufSz (by omega) hbufSep
    rw [memToBytes_set_u8 buf idx b hbufIdxLt] at hstBuf
    have hx10Addr : (ms1.data.regs.getXReg .X10).toBitVec + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 idx := by
      change ms1.data.regs.X10.toBitVec + 0#64 = _
      rw [hx10_1, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
    refine ev_step1_bind (step_strb_reg hctx hg14 hpc1 (by rw [hx10Addr]; exact hldBuf))
      fun ms2 hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * 15) := by rw [hms2]
    have hregs2 : ms2.data.regs = ms1.data.regs := by rw [hms2]
    have hmem2 : JitCopyMemInv ctx (buf.set idx b) fw ms2.data.dmem := by
      have hv12 : (((ms1.data.regs.getXReg .X12).toBitVec.take 32).take 8) = b.toBitVec := by
        change ((ms1.data.regs.X12.toBitVec.take 32).take 8) = _
        rw [hx12_1, UInt64.toBitVec_ofBitVec, htake8]
      rw [hms2]; dsimp only; rw [hx10Addr, hv12]
      unfold JitCopyMemInv; sep_ac hstBuf
    clear hms2
    -- Step 15: ADD X9, X9, #1
    refine ev_step1_bind (step_addImm hctx hg15 hpc2) fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * 16) := by rw [hms3]
    have hx1_3 : ms3.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx1_1
    have hx5_3 : ms3.data.regs.X5 = UInt64.ofNat ctx.m.outLen := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx5_1
    have hx9_3 : ms3.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms3]; dsimp only; rw [hregs2]
      change UInt64.ofBitVec (ms1.data.regs.X9.toBitVec + BitVec.ofNat 64 1) = _
      rw [hx9_1, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hx10_3 : ms3.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 idx) := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx10_1
    have hx11_3 : ms3.data.regs.X11 = UInt64.ofNat (rem' + 1) := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx11_1
    have hx19_3 : ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx19_1
    have hx20_3 : ms3.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx20_1
    have hx21_3 : ms3.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx21_1
    have hx22_3 : ms3.data.regs.X22 =
        UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx22_1
    have hx23_3 : ms3.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hx23_1
    have hsp3 : ms3.data.regs.SP =
        UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
      rw [hms3]; dsimp only; rw [hregs2]; exact hsp1
    have hhi3 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
        ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms3]; dsimp only; rw [hregs2]; exact callee_hi_setXReg hhi1 (by simp)
    have hmem3 : JitCopyMemInv ctx (buf.set idx b) fw ms3.data.dmem := by rw [hms3]; exact hmem2
    clear hms3
    -- Step 16: ADD X10, X10, #1
    refine ev_step1_bind (step_addImm hctx hg16 hpc3) fun ms4 hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (4 * 17) := by rw [hms4]
    have hx1_4 : ms4.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by rw [hms4]; exact hx1_3
    have hx5_4 : ms4.data.regs.X5 = UInt64.ofNat ctx.m.outLen := by rw [hms4]; exact hx5_3
    have hx9_4 : ms4.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms4]; exact hx9_3
    have hx10_4 :
        ms4.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms4]
      change UInt64.ofBitVec (ms3.data.regs.X10.toBitVec + BitVec.ofNat 64 1) = _
      rw [hx10_3, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hx11_4 : ms4.data.regs.X11 = UInt64.ofNat (rem' + 1) := by rw [hms4]; exact hx11_3
    have hx19_4 : ms4.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms4]; exact hx19_3
    have hx20_4 : ms4.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms4]; exact hx20_3
    have hx21_4 : ms4.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms4]; exact hx21_3
    have hx22_4 : ms4.data.regs.X22 =
        UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) := by
      rw [hms4]; exact hx22_3
    have hx23_4 : ms4.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth := by rw [hms4]; exact hx23_3
    have hsp4 : ms4.data.regs.SP =
        UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
      rw [hms4]; exact hsp3
    have hhi4 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
        ms4.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms4]; exact callee_hi_setXReg hhi3 (by simp)
    have hmem4 : JitCopyMemInv ctx (buf.set idx b) fw ms4.data.dmem := by rw [hms4]; exact hmem3
    clear hms4
    -- Step 17: SUB X11, X11, #1
    refine ev_step1_bind (step_subImm hctx hg17 hpc4) fun ms5 hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (4 * 18) := by rw [hms5]
    have hx1_5 : ms5.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by rw [hms5]; exact hx1_4
    have hx5_5 : ms5.data.regs.X5 = UInt64.ofNat ctx.m.outLen := by rw [hms5]; exact hx5_4
    have hx9_5 : ms5.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms5]; exact hx9_4
    have hx10_5 :
        ms5.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 (idx + 1)) := by
      rw [hms5]; exact hx10_4
    have hx11_5 : ms5.data.regs.X11 = UInt64.ofNat rem' := by
      rw [hms5]; change UInt64.ofBitVec (ms4.data.regs.X11.toBitVec - BitVec.ofNat 64 1) = _
      rw [hx11_4]
      apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat']
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hrem'Lt : rem' < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hremLt, Nat.mod_eq_of_lt hrem'Lt]
      omega
    have hx19_5 : ms5.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms5]; exact hx19_4
    have hx20_5 : ms5.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms5]; exact hx20_4
    have hx21_5 : ms5.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms5]; exact hx21_4
    have hx22_5 : ms5.data.regs.X22 =
        UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) := by
      rw [hms5]; exact hx22_4
    have hx23_5 : ms5.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth := by rw [hms5]; exact hx23_4
    have hsp5 : ms5.data.regs.SP =
        UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
      rw [hms5]; exact hsp4
    have hhi5 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
        ms5.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms5]; exact callee_hi_setXReg hhi4 (by simp)
    have hmem5 : JitCopyMemInv ctx (buf.set idx b) fw ms5.data.dmem := by rw [hms5]; exact hmem4
    clear hms5
    -- Step 18: B -24 (back to 12)
    refine ev_step1 (step_b_relBytes hctx hg18 hpc5 (toIdx := 12) (by omega)) ?_
    refine ih (idx + 1) (buf.set idx b)
      { data := ms5.data, pc := ctx.baseAddr + Int64.ofNat (4 * 12) }
      (by omega) (by rw [List.length_set]; exact hbufLen) ?_ ?_ rfl
      hx1_5 hx5_5 hx9_5 hx10_5 hx11_5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hsp5 hhi5 hmem5
    · intro j hj
      by_cases hjeq : j = idx
      · subst hjeq
        rw [List.getElem?_set_self hbufIdxLt, List.getElem?_eq_getElem hinLt]
      · rw [List.getElem?_set_ne (by omega)]; exact hpre j (by omega)
    · intro j hj1 hj2
      rw [List.getElem?_set_ne (by omega)]; exact hzero j (by omega) hj2

private theorem list_set6_eq {α : Type _} (ws : List α) (hlen : ws.length = 6)
    (a0 a1 a2 a3 a4 a5 : α) :
    (((((ws.set 0 a0).set 1 a1).set 2 a2).set 3 a3).set 4 a4).set 5 a5 =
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

private theorem sim_entry_prologue {ctx : JitCtx} (hctx : JitCtxOk ctx)
    {sw0 : List (BitVec 64)} {fw0 : List (BitVec 64)}
    (hswLen : sw0.length = 6)
    (hx0 : ctx.sEntry.regs.X0 = UInt64.ofBitVec ctx.inPtr)
    (hx1 : ctx.sEntry.regs.X1 = UInt64.ofNat ctx.inBs.length)
    (hx2 : ctx.sEntry.regs.X2 = UInt64.ofBitVec ctx.arenaBase)
    (hx3 : ctx.sEntry.regs.X3 = UInt64.ofNat ctx.arenaLen)
    (hx4 : ctx.sEntry.regs.X4 = UInt64.ofBitVec ctx.frameBase)
    (hx5 : ctx.sEntry.regs.X5 = UInt64.ofNat ctx.m.outLen)
    (hmem0 : (Eq (ctx.inBs.At ctx.inPtr) ⋆
      Eq ((List.replicate ctx.arenaLen (0 : UInt8)).At ctx.arenaBase) ⋆
      array64 ctx.frameBase fw0 ⋆
      array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) sw0 ⋆
      ctx.frameR) ctx.sEntry.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (fun ms' =>
        ms'.pc = ctx.baseAddr + Int64.ofNat (4 * 12) ∧
        ms'.data.regs.X1 = UInt64.ofNat ctx.inBs.length ∧
        ms'.data.regs.X5 = UInt64.ofNat ctx.m.outLen ∧
        ms'.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 0) ∧
        ms'.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 0) ∧
        ms'.data.regs.X11 = UInt64.ofNat ctx.inBs.length ∧
        ms'.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase ∧
        ms'.data.regs.X20 = UInt64.ofNat ctx.arenaLen ∧
        ms'.data.regs.X21 = UInt64.ofBitVec ctx.frameBase ∧
        ms'.data.regs.X22 = UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) ∧
        ms'.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth ∧
        ms'.data.regs.SP =
          UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) ∧
        (∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
          ms'.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) ∧
        JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms'.data.dmem)
      ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
  let spLow := ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound
  let P_rest : Mem 64 → Prop :=
    Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((List.replicate ctx.arenaLen (0 : UInt8)).At ctx.arenaBase) ⋆
    array64 ctx.frameBase fw0 ⋆ ctx.frameR
  have hg0 : (lowerMod ctx.m)[0]? = some (iSubImm .SP .SP jitStackBound) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg1 : (lowerMod ctx.m)[1]? = some (iStp64 .X19 .X20 .SP 0) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg2 : (lowerMod ctx.m)[2]? = some (iStp64 .X21 .X22 .SP 16) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg3 : (lowerMod ctx.m)[3]? = some (iStp64 .X23 .X30 .SP 32) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg4 : (lowerMod ctx.m)[4]? = some (iMovReg .X19 .X2) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg5 : (lowerMod ctx.m)[5]? = some (iMovReg .X20 .X3) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg6 : (lowerMod ctx.m)[6]? = some (iMovReg .X21 .X4) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg7 : (lowerMod ctx.m)[7]? = some (iAddImm (.reg .X22) (.reg .X4) jitFrameHdrBytes) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg8 : (lowerMod ctx.m)[8]? = some (iMovz .X23 (ctx.m.maxDepth % 65536) .LSL0) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg9 : (lowerMod ctx.m)[9]? = some (iMovReg .X9 .X0) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg10 : (lowerMod ctx.m)[10]? = some (iMovReg .X10 .X19) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg11 : (lowerMod ctx.m)[11]? = some (iMovReg .X11 .X1) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  -- Step 0: SUB SP, SP, #48
  refine ev_step1_bind
    (step_subImm hctx hg0 (ms := ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩) rfl)
    fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * 1) := by rw [hms1]
  have hsp1 : ms1.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms1]; rfl
  have hspAl1 : ms1.data.regs.SP.toNat % 16 = 0 := by rw [hsp1]; exact sp_sub48_align hctx
  have hspBv1 : ms1.data.regs.SP.toBitVec = spLow := by rw [hsp1, UInt64.toBitVec_ofBitVec]
  have hregs1X : ∀ r : XReg, ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    intro r; rw [hms1]; cases r <;> rfl
  have hmem1 : (array64 spLow sw0 ⋆ P_rest) ms1.data.dmem := by
    rw [hms1]; dsimp only [P_rest, spLow]; sep_ac hmem0
  clear hms1
  -- Step 1: STP X19, X20, [SP, #0]
  obtain ⟨⟨z0, hz0⟩, hst0⟩ :=
    mem_storeInt_array64 ctx.sEntry.regs.X19.toBitVec (i := 0) (by omega) hmem1
  obtain ⟨⟨z1, hz1⟩, hst1⟩ :=
    mem_storeInt_array64 ctx.sEntry.regs.X20.toBitVec (i := 1) (by rw [List.length_set]; omega) hst0
  have hz1' : Mem.loadInt
      (Mem.storeInt ms1.data.dmem (ms1.data.regs.SP.toBitVec + BitVec.ofNat 64 0) 8
        (ms1.data.regs.getXReg .X19).toBitVec.toInt)
      (ms1.data.regs.SP.toBitVec + BitVec.ofNat 64 0 + 8#64) 8 = some z1 := by
    rw [hspBv1, hregs1X .X19]
    change Mem.loadInt (Mem.storeInt ms1.data.dmem (spLow + 0#64) 8
      ctx.sEntry.regs.X19.toBitVec.toInt) (spLow + 0#64 + 8#64) 8 = some z1
    simpa [BitVec.add_zero] using hz1
  refine ev_step1_bind
    (step_stp64_sp hctx hg1 hpc1 hspAl1 (by rw [hspBv1]; exact hz0) hz1') fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * 2) := by rw [hms2]
  have hregs2 : ms2.data.regs = ms1.data.regs := by rw [hms2]
  have hmem2 : (array64 spLow
      ((sw0.set 0 ctx.sEntry.regs.X19.toBitVec).set 1 ctx.sEntry.regs.X20.toBitVec) ⋆ P_rest)
      ms2.data.dmem := by
    rw [hms2]; dsimp only
    rw [hspBv1, hregs1X .X19, hregs1X .X20]
    change (array64 spLow _ ⋆ P_rest)
      (Mem.storeInt (Mem.storeInt ms1.data.dmem (spLow + 0#64) 8 ctx.sEntry.regs.X19.toBitVec.toInt)
        (spLow + 0#64 + 8#64) 8 ctx.sEntry.regs.X20.toBitVec.toInt)
    simpa [BitVec.add_zero] using hst1
  clear hms2
  -- Step 2: STP X21, X22, [SP, #16]
  let sw1 := (sw0.set 0 ctx.sEntry.regs.X19.toBitVec).set 1 ctx.sEntry.regs.X20.toBitVec
  obtain ⟨⟨z2, hz2⟩, hst2⟩ :=
    mem_storeInt_array64 ctx.sEntry.regs.X21.toBitVec (i := 2) (by simp [hswLen]) hmem2
  obtain ⟨⟨z3, hz3⟩, hst3⟩ :=
    mem_storeInt_array64 ctx.sEntry.regs.X22.toBitVec (i := 3) (by simp [hswLen]) hst2
  have hz3' : Mem.loadInt
      (Mem.storeInt ms2.data.dmem (ms2.data.regs.SP.toBitVec + BitVec.ofNat 64 16) 8
        (ms2.data.regs.getXReg .X21).toBitVec.toInt)
      (ms2.data.regs.SP.toBitVec + BitVec.ofNat 64 16 + 8#64) 8 = some z3 := by
    rw [hregs2, hspBv1, hregs1X .X21, BitVec.add_assoc]; exact hz3
  refine ev_step1_bind
    (step_stp64_sp hctx hg2 hpc2 (by rw [hregs2]; exact hspAl1)
      (by rw [hregs2, hspBv1]; exact hz2) hz3') fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * 3) := by rw [hms3]
  have hregs3 : ms3.data.regs = ms1.data.regs := by rw [hms3]; exact hregs2
  have hmem3 : (array64 spLow
      ((sw1.set 2 ctx.sEntry.regs.X21.toBitVec).set 3 ctx.sEntry.regs.X22.toBitVec) ⋆ P_rest)
      ms3.data.dmem := by
    rw [hms3]; dsimp only
    rw [hregs2, hspBv1, hregs1X .X21, hregs1X .X22, BitVec.add_assoc]; exact hst3
  clear hms3
  -- Step 3: STP X23, X30, [SP, #32]
  let sw2 := (sw1.set 2 ctx.sEntry.regs.X21.toBitVec).set 3 ctx.sEntry.regs.X22.toBitVec
  obtain ⟨⟨z4, hz4⟩, hst4⟩ :=
    mem_storeInt_array64 ctx.sEntry.regs.X23.toBitVec (i := 4) (by simp [sw1, hswLen]) hmem3
  obtain ⟨⟨z5, hz5⟩, hst5⟩ :=
    mem_storeInt_array64 ctx.sEntry.regs.X30.toBitVec (i := 5) (by simp [sw1, hswLen]) hst4
  have hz5' : Mem.loadInt
      (Mem.storeInt ms3.data.dmem (ms3.data.regs.SP.toBitVec + BitVec.ofNat 64 32) 8
        (ms3.data.regs.getXReg .X23).toBitVec.toInt)
      (ms3.data.regs.SP.toBitVec + BitVec.ofNat 64 32 + 8#64) 8 = some z5 := by
    rw [hregs3, hspBv1, hregs1X .X23, BitVec.add_assoc]; exact hz5
  refine ev_step1_bind
    (step_stp64_sp hctx hg3 hpc3 (by rw [hregs3]; exact hspAl1)
      (by rw [hregs3, hspBv1]; exact hz4) hz5') fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (4 * 4) := by rw [hms4]
  have hregs4 : ms4.data.regs = ms1.data.regs := by rw [hms4]; exact hregs3
  have hmem4 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms4.data.dmem := by
    rw [hms4]; dsimp only
    rw [hregs3, hspBv1, hregs1X .X23, hregs1X .X30, BitVec.add_assoc]
    have hswEq : (sw2.set 4 ctx.sEntry.regs.X23.toBitVec).set 5 ctx.sEntry.regs.X30.toBitVec =
        savedStackWords ctx.sEntry :=
      list_set6_eq sw0 hswLen _ _ _ _ _ _
    rw [hswEq] at hst5
    unfold JitCopyMemInv; dsimp only [P_rest, spLow] at hst5 ⊢; sep_ac hst5
  clear hms4
  -- Step 4: MOV X19, X2
  refine ev_step1_bind (step_movReg hctx hg4 hpc4) fun ms5 hms5 => ?_
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (4 * 5) := by rw [hms5]
  have hx0_5 : ms5.data.regs.X0 = UInt64.ofBitVec ctx.inPtr := by
    rw [hms5]; dsimp only; rw [hregs4]; exact (hregs1X .X0).trans hx0
  have hx1_5 : ms5.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by
    rw [hms5]; dsimp only; rw [hregs4]; exact (hregs1X .X1).trans hx1
  have hx3_5 : ms5.data.regs.X3 = UInt64.ofNat ctx.arenaLen := by
    rw [hms5]; dsimp only; rw [hregs4]; exact (hregs1X .X3).trans hx3
  have hx4_5 : ms5.data.regs.X4 = UInt64.ofBitVec ctx.frameBase := by
    rw [hms5]; dsimp only; rw [hregs4]; exact (hregs1X .X4).trans hx4
  have hx5_5 : ms5.data.regs.X5 = UInt64.ofNat ctx.m.outLen := by
    rw [hms5]; dsimp only; rw [hregs4]; exact (hregs1X .X5).trans hx5
  have hx19_5 : ms5.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
    rw [hms5]; dsimp only; rw [hregs4]
    change UInt64.ofBitVec (ms1.data.regs.getXReg .X2).toBitVec = _
    rw [hregs1X .X2]; change UInt64.ofBitVec ctx.sEntry.regs.X2.toBitVec = _
    rw [hx2, UInt64.toBitVec_ofBitVec]
  have hsp5 : ms5.data.regs.SP = UInt64.ofBitVec spLow := by
    rw [hms5]; dsimp only; rw [hregs4]; exact hsp1
  have hhi5 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms5.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms5]; dsimp only; rw [hregs4]
    exact callee_hi_setXReg (fun r _ => hregs1X r) (by simp)
  have hmem5 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms5.data.dmem := by
    rw [hms5]; exact hmem4
  clear hms5
  -- Step 5: MOV X20, X3
  refine ev_step1_bind (step_movReg hctx hg5 hpc5) fun ms6 hms6 => ?_
  have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat (4 * 6) := by rw [hms6]
  have hx0_6 : ms6.data.regs.X0 = UInt64.ofBitVec ctx.inPtr := by rw [hms6]; exact hx0_5
  have hx1_6 : ms6.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by rw [hms6]; exact hx1_5
  have hx4_6 : ms6.data.regs.X4 = UInt64.ofBitVec ctx.frameBase := by rw [hms6]; exact hx4_5
  have hx5_6 : ms6.data.regs.X5 = UInt64.ofNat ctx.m.outLen := by rw [hms6]; exact hx5_5
  have hx19_6 : ms6.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms6]; exact hx19_5
  have hx20_6 : ms6.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by
    rw [hms6]; change UInt64.ofBitVec ms5.data.regs.X3.toBitVec = _
    rw [hx3_5, UInt64.ofBitVec_toBitVec]
  have hsp6 : ms6.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms6]; exact hsp5
  have hhi6 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms6.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms6]; exact callee_hi_setXReg hhi5 (by simp)
  have hmem6 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms6.data.dmem := by
    rw [hms6]; exact hmem5
  clear hms6
  -- Step 6: MOV X21, X4
  refine ev_step1_bind (step_movReg hctx hg6 hpc6) fun ms7 hms7 => ?_
  have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat (4 * 7) := by rw [hms7]
  have hx0_7 : ms7.data.regs.X0 = UInt64.ofBitVec ctx.inPtr := by rw [hms7]; exact hx0_6
  have hx1_7 : ms7.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by rw [hms7]; exact hx1_6
  have hx4_7 : ms7.data.regs.X4 = UInt64.ofBitVec ctx.frameBase := by rw [hms7]; exact hx4_6
  have hx5_7 : ms7.data.regs.X5 = UInt64.ofNat ctx.m.outLen := by rw [hms7]; exact hx5_6
  have hx19_7 : ms7.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms7]; exact hx19_6
  have hx20_7 : ms7.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms7]; exact hx20_6
  have hx21_7 : ms7.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by
    rw [hms7]; change UInt64.ofBitVec ms6.data.regs.X4.toBitVec = _
    rw [hx4_6, UInt64.toBitVec_ofBitVec]
  have hsp7 : ms7.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms7]; exact hsp6
  have hhi7 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms7.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms7]; exact callee_hi_setXReg hhi6 (by simp)
  have hmem7 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms7.data.dmem := by
    rw [hms7]; exact hmem6
  clear hms7
  -- Step 7: ADD X22, X4, #16
  refine ev_step1_bind (step_addImm hctx hg7 hpc7) fun ms8 hms8 => ?_
  have hpc8 : ms8.pc = ctx.baseAddr + Int64.ofNat (4 * 8) := by rw [hms8]
  have hx0_8 : ms8.data.regs.X0 = UInt64.ofBitVec ctx.inPtr := by rw [hms8]; exact hx0_7
  have hx1_8 : ms8.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by rw [hms8]; exact hx1_7
  have hx5_8 : ms8.data.regs.X5 = UInt64.ofNat ctx.m.outLen := by rw [hms8]; exact hx5_7
  have hx19_8 : ms8.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms8]; exact hx19_7
  have hx20_8 : ms8.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms8]; exact hx20_7
  have hx21_8 : ms8.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms8]; exact hx21_7
  have hx22_8 : ms8.data.regs.X22 =
      UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) := by
    rw [hms8]
    change UInt64.ofBitVec (ms7.data.regs.X4.toBitVec + BitVec.ofNat 64 jitFrameHdrBytes) = _
    rw [hx4_7, UInt64.toBitVec_ofBitVec]
  have hsp8 : ms8.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms8]; exact hsp7
  have hhi8 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms8.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms8]; exact callee_hi_setXReg hhi7 (by simp)
  have hmem8 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms8.data.dmem := by
    rw [hms8]; exact hmem7
  clear hms8
  -- Step 8: MOVZ X23, #(m.maxDepth % 65536)
  refine ev_step1_bind (step_movz hctx hg8 hpc8) fun ms9 hms9 => ?_
  have hpc9 : ms9.pc = ctx.baseAddr + Int64.ofNat (4 * 9) := by rw [hms9]
  have hx0_9 : ms9.data.regs.X0 = UInt64.ofBitVec ctx.inPtr := by rw [hms9]; exact hx0_8
  have hx1_9 : ms9.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by rw [hms9]; exact hx1_8
  have hx5_9 : ms9.data.regs.X5 = UInt64.ofNat ctx.m.outLen := by rw [hms9]; exact hx5_8
  have hx19_9 : ms9.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms9]; exact hx19_8
  have hx20_9 : ms9.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms9]; exact hx20_8
  have hx21_9 : ms9.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms9]; exact hx21_8
  have hx22_9 : ms9.data.regs.X22 =
      UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) := by
    rw [hms9]; exact hx22_8
  have hx23_9 : ms9.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth := by
    rw [hms9]; dsimp only [MovShift.toNat]
    change UInt64.ofBitVec
      ((BitVec.ofInt 64 (Int64.ofNat (ctx.m.maxDepth % 65536)).toInt &&& 0xFFFF#64) <<< 0) = _
    have hmd := (jitModuleOk_header hctx.mod_ok).2.1
    dsimp only [maxAllowedDepth] at hmd
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', BitVec.shiftLeft_zero,
      Nat.mod_eq_of_lt (by omega : ctx.m.maxDepth < 65536), bv64_ofInt_ofNat_small]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have h1 : ctx.m.maxDepth % 2 ^ 64 = ctx.m.maxDepth := Nat.mod_eq_of_lt (by omega)
    have h2 : (0xFFFF : Nat) % 2 ^ 64 = 2 ^ 16 - 1 := by decide
    rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hsp9 : ms9.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms9]; exact hsp8
  have hhi9 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms9.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms9]; exact callee_hi_setXReg hhi8 (by simp)
  have hmem9 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms9.data.dmem := by
    rw [hms9]; exact hmem8
  clear hms9
  -- Step 9: MOV X9, X0
  refine ev_step1_bind (step_movReg hctx hg9 hpc9) fun ms10 hms10 => ?_
  have hpc10 : ms10.pc = ctx.baseAddr + Int64.ofNat (4 * 10) := by rw [hms10]
  have hx1_10 : ms10.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by rw [hms10]; exact hx1_9
  have hx5_10 : ms10.data.regs.X5 = UInt64.ofNat ctx.m.outLen := by rw [hms10]; exact hx5_9
  have hx9_10 : ms10.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 0) := by
    rw [hms10]; change UInt64.ofBitVec ms9.data.regs.X0.toBitVec = _
    rw [hx0_9, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
  have hx19_10 : ms10.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms10]; exact hx19_9
  have hx20_10 : ms10.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms10]; exact hx20_9
  have hx21_10 : ms10.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms10]; exact hx21_9
  have hx22_10 : ms10.data.regs.X22 =
      UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) := by
    rw [hms10]; exact hx22_9
  have hx23_10 : ms10.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth := by rw [hms10]; exact hx23_9
  have hsp10 : ms10.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms10]; exact hsp9
  have hhi10 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms10.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms10]; exact callee_hi_setXReg hhi9 (by simp)
  have hmem10 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms10.data.dmem := by
    rw [hms10]; exact hmem9
  clear hms10
  -- Step 10: MOV X10, X19
  refine ev_step1_bind (step_movReg hctx hg10 hpc10) fun ms11 hms11 => ?_
  have hpc11 : ms11.pc = ctx.baseAddr + Int64.ofNat (4 * 11) := by rw [hms11]
  have hx1_11 : ms11.data.regs.X1 = UInt64.ofNat ctx.inBs.length := by rw [hms11]; exact hx1_10
  have hx5_11 : ms11.data.regs.X5 = UInt64.ofNat ctx.m.outLen := by rw [hms11]; exact hx5_10
  have hx9_11 : ms11.data.regs.X9 = UInt64.ofBitVec (ctx.inPtr + BitVec.ofNat 64 0) := by
    rw [hms11]; exact hx9_10
  have hx10_11 : ms11.data.regs.X10 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 0) := by
    rw [hms11]; change UInt64.ofBitVec ms10.data.regs.X19.toBitVec = _
    rw [hx19_10, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
  have hx19_11 : ms11.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms11]; exact hx19_10
  have hx20_11 : ms11.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms11]; exact hx20_10
  have hx21_11 : ms11.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms11]; exact hx21_10
  have hx22_11 : ms11.data.regs.X22 =
      UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) := by
    rw [hms11]; exact hx22_10
  have hx23_11 : ms11.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth := by rw [hms11]; exact hx23_10
  have hsp11 : ms11.data.regs.SP = UInt64.ofBitVec spLow := by rw [hms11]; exact hsp10
  have hhi11 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms11.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms11]; exact callee_hi_setXReg hhi10 (by simp)
  have hmem11 : JitCopyMemInv ctx (List.replicate ctx.arenaLen 0) fw0 ms11.data.dmem := by
    rw [hms11]; exact hmem10
  clear hms11
  -- Step 11: MOV X11, X1
  refine ev_step1_bind (step_movReg hctx hg11 hpc11) fun ms12 hms12 => .done _ ?_
  have hx11_12 : ms12.data.regs.X11 = UInt64.ofNat ctx.inBs.length := by
    rw [hms12]; change UInt64.ofBitVec ms11.data.regs.X1.toBitVec = _
    rw [hx1_11, UInt64.ofBitVec_toBitVec]
  exact ⟨by rw [hms12], by rw [hms12]; exact hx1_11, by rw [hms12]; exact hx5_11,
    by rw [hms12]; exact hx9_11, by rw [hms12]; exact hx10_11, hx11_12,
    by rw [hms12]; exact hx19_11, by rw [hms12]; exact hx20_11, by rw [hms12]; exact hx21_11,
    by rw [hms12]; exact hx22_11, by rw [hms12]; exact hx23_11, by rw [hms12]; exact hsp11,
    by rw [hms12]; exact callee_hi_setXReg hhi11 (by simp), by rw [hms12]; exact hmem11⟩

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
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * 19))
    (hx1 : ms.data.regs.X1 = UInt64.ofNat ctx.inBs.length)
    (hx5 : ms.data.regs.X5 = UInt64.ofNat ctx.m.outLen)
    (hx19 : ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase)
    (hx20 : ms.data.regs.X20 = UInt64.ofNat ctx.arenaLen)
    (hx21 : ms.data.regs.X21 = UInt64.ofBitVec ctx.frameBase)
    (hx22 : ms.data.regs.X22 = UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes))
    (hx23 : ms.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth)
    (hsp : ms.data.regs.SP =
      UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound))
    (hhi : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r)
    (hmem : JitMemInv ctx st0.mem fw0 ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (JitStateInv ctx st0) ms := by
  have hg19 : (lowerMod ctx.m)[19]? = some (iStr64 .XZR (.reg .X22) 0) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg20 : (lowerMod ctx.m)[20]? = some (iStr64 (.reg .X1) (.reg .X22) 8) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg21 : (lowerMod ctx.m)[21]? = some (iStr64 (.reg .X1) (.reg .X22) 16) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg22 : (lowerMod ctx.m)[22]? = some (iStr64 (.reg .X5) (.reg .X22) 24) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg23 : (lowerMod ctx.m)[23]? = some (iAddReg .X9 .X1 .X5) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg24 : (lowerMod ctx.m)[24]? = some (iStr64 (.reg .X9) (.reg .X22) 32) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg25 : (lowerMod ctx.m)[25]? = some (iSubReg .X10 .X20 .X9) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg26 : (lowerMod ctx.m)[26]? = some (iStr64 (.reg .X10) (.reg .X22) 40) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hg27 : (lowerMod ctx.m)[27]? = some (iBl (relBytes 60)) := by
    rw [lowerMod_entry_getElem? ctx.m (by decide)]; rfl
  have hslotLt : ∀ r < 6, 2 + r < fw0.length := by
    intro r hr; rw [hfwLen]; unfold jitFrameBufWords; dsimp only [jitFrameHdrWords, jitFrameWords]
    omega
  have hx22Slot : ∀ r, (ms.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 (8 * r) =
      ctx.frameBase + BitVec.ofNat 64 (8 * (2 + r)) := by
    intro r; change ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (8 * r) = _
    rw [hx22, UInt64.toBitVec_ofBitVec]
    simpa [jitFrameHdrWords, jitFrameWords, jitFrameHdrBytes, jitFrameBytes] using
      frameSlot_addr ctx.frameBase 0 r
  -- Step 19: STR XZR, [X22, #0]
  obtain ⟨⟨z0, hz0⟩, hmem1⟩ := jitMemInv_store_frame (idx := 2) 0#64 hmem (hslotLt 0 (by decide))
  refine ev_step1_bind (step_str64_reg hctx hg19 hpc (by rw [hx22Slot 0]; exact hz0))
    fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * 20) := by rw [hms1]
  have hregs1 : ms1.data.regs = ms.data.regs := by rw [hms1]
  have hmem1' : JitMemInv ctx st0.mem (fw0.set 2 0#64) ms1.data.dmem := by
    rw [hms1]; dsimp only; rw [hx22Slot 0]; exact hmem1
  clear hms1
  -- Step 20: STR X1, [X22, #8]
  let fw1 := fw0.set 2 0#64
  obtain ⟨⟨z1, hz1⟩, hmem2⟩ := jitMemInv_store_frame (idx := 3)
    (BitVec.ofNat 64 ctx.inBs.length) hmem1' (by simp; exact hslotLt 1 (by decide))
  refine ev_step1_bind
    (step_str64_reg hctx hg20 hpc1 (by rw [hregs1, hx22Slot 1]; exact hz1)) fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * 21) := by rw [hms2]
  have hregs2 : ms2.data.regs = ms.data.regs := by rw [hms2]; exact hregs1
  have hmem2' : JitMemInv ctx st0.mem (fw1.set 3 (BitVec.ofNat 64 ctx.inBs.length))
      ms2.data.dmem := by
    have hv1 : ms1.data.regs.getRegOrZr64 (.reg .X1) = BitVec.ofNat 64 ctx.inBs.length := by
      rw [hregs1]; change ms.data.regs.X1.toBitVec = _; rw [hx1, UInt64.toBitVec_ofNat']
    rw [hms2]; dsimp only; rw [hregs1, hx22Slot 1, ← hregs1, hv1]; exact hmem2
  clear hms2
  -- Step 21: STR X1, [X22, #16]
  let fw2 := fw1.set 3 (BitVec.ofNat 64 ctx.inBs.length)
  obtain ⟨⟨z2, hz2⟩, hmem3⟩ := jitMemInv_store_frame (idx := 4)
    (BitVec.ofNat 64 ctx.inBs.length) hmem2' (by simp [fw1]; exact hslotLt 2 (by decide))
  refine ev_step1_bind
    (step_str64_reg hctx hg21 hpc2 (by rw [hregs2, hx22Slot 2]; exact hz2)) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * 22) := by rw [hms3]
  have hregs3 : ms3.data.regs = ms.data.regs := by rw [hms3]; exact hregs2
  have hmem3' : JitMemInv ctx st0.mem (fw2.set 4 (BitVec.ofNat 64 ctx.inBs.length))
      ms3.data.dmem := by
    have hv1 : ms2.data.regs.getRegOrZr64 (.reg .X1) = BitVec.ofNat 64 ctx.inBs.length := by
      rw [hregs2]; change ms.data.regs.X1.toBitVec = _; rw [hx1, UInt64.toBitVec_ofNat']
    rw [hms3]; dsimp only; rw [hregs2, hx22Slot 2, ← hregs2, hv1]; exact hmem3
  clear hms3
  -- Step 22: STR X5, [X22, #24]
  let fw3 := fw2.set 4 (BitVec.ofNat 64 ctx.inBs.length)
  obtain ⟨⟨z3, hz3⟩, hmem4⟩ := jitMemInv_store_frame (idx := 5)
    (BitVec.ofNat 64 ctx.m.outLen) hmem3' (by simp [fw2, fw1]; exact hslotLt 3 (by decide))
  refine ev_step1_bind
    (step_str64_reg hctx hg22 hpc3 (by rw [hregs3, hx22Slot 3]; exact hz3)) fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (4 * 23) := by rw [hms4]
  have hregs4 : ms4.data.regs = ms.data.regs := by rw [hms4]; exact hregs3
  have hmem4' : JitMemInv ctx st0.mem (fw3.set 5 (BitVec.ofNat 64 ctx.m.outLen))
      ms4.data.dmem := by
    have hv5 : ms3.data.regs.getRegOrZr64 (.reg .X5) = BitVec.ofNat 64 ctx.m.outLen := by
      rw [hregs3]; change ms.data.regs.X5.toBitVec = _; rw [hx5, UInt64.toBitVec_ofNat']
    rw [hms4]; dsimp only; rw [hregs3, hx22Slot 3, ← hregs3, hv5]; exact hmem4
  clear hms4
  -- Step 23: ADD X9, X1, X5
  let fw4 := fw3.set 5 (BitVec.ofNat 64 ctx.m.outLen)
  refine ev_step1_bind (step_addReg hctx hg23 hpc4) fun ms5 hms5 => ?_
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (4 * 24) := by rw [hms5]
  have hx9_5 : ms5.data.regs.X9 =
      UInt64.ofBitVec (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen)) := by
    rw [hms5]; dsimp only; rw [hregs4]
    change UInt64.ofBitVec (ms.data.regs.X1.toBitVec + ms.data.regs.X5.toBitVec) = _
    rw [hx1, hx5, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat', BitVec.ofNat_add]
  have hx19_5 : ms5.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
    rw [hms5]; dsimp only; rw [hregs4]; exact hx19
  have hx20_5 : ms5.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by
    rw [hms5]; dsimp only; rw [hregs4]; exact hx20
  have hx21_5 : ms5.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by
    rw [hms5]; dsimp only; rw [hregs4]; exact hx21
  have hx22_5 : ms5.data.regs.X22 =
      UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) := by
    rw [hms5]; dsimp only; rw [hregs4]; exact hx22
  have hx23_5 : ms5.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth := by
    rw [hms5]; dsimp only; rw [hregs4]; exact hx23
  have hsp5 : ms5.data.regs.SP =
      UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
    rw [hms5]; dsimp only; rw [hregs4]; exact hsp
  have hhi5 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms5.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms5]; dsimp only; rw [hregs4]; exact callee_hi_setXReg hhi (by simp)
  have hmem5 : JitMemInv ctx st0.mem fw4 ms5.data.dmem := by rw [hms5]; exact hmem4'
  clear hms5
  -- Step 24: STR X9, [X22, #32]
  obtain ⟨⟨z4, hz4⟩, hmem6⟩ := jitMemInv_store_frame (idx := 6)
    (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen)) hmem5
    (by simp [fw4, fw3, fw2, fw1]; exact hslotLt 4 (by decide))
  have hx22Slot5 : ∀ r, (ms5.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 (8 * r) =
      ctx.frameBase + BitVec.ofNat 64 (8 * (2 + r)) := by
    intro r; change ms5.data.regs.X22.toBitVec + BitVec.ofNat 64 (8 * r) = _
    rw [hx22_5, UInt64.toBitVec_ofBitVec]
    simpa [jitFrameHdrWords, jitFrameWords, jitFrameHdrBytes, jitFrameBytes] using
      frameSlot_addr ctx.frameBase 0 r
  refine ev_step1_bind
    (step_str64_reg hctx hg24 hpc5 (by rw [hx22Slot5 4]; exact hz4)) fun ms6 hms6 => ?_
  have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat (4 * 25) := by rw [hms6]
  have hregs6 : ms6.data.regs = ms5.data.regs := by rw [hms6]
  have hmem6' : JitMemInv ctx st0.mem
      (fw4.set 6 (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen))) ms6.data.dmem := by
    have hv9 : ms5.data.regs.getRegOrZr64 (.reg .X9) =
        BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen) := by
      change ms5.data.regs.X9.toBitVec = _; rw [hx9_5, UInt64.toBitVec_ofBitVec]
    rw [hms6]; dsimp only; rw [hx22Slot5 4, hv9]; exact hmem6
  clear hms6
  -- Step 25: SUB X10, X20, X9
  let fw5 := fw4.set 6 (BitVec.ofNat 64 (ctx.inBs.length + ctx.m.outLen))
  refine ev_step1_bind (step_subReg hctx hg25 hpc6) fun ms7 hms7 => ?_
  have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat (4 * 26) := by rw [hms7]
  have hx10_7 : ms7.data.regs.X10 = UInt64.ofBitVec (BitVec.ofNat 64 scrLen) := by
    rw [hms7]; dsimp only; rw [hregs6]
    change UInt64.ofBitVec (ms5.data.regs.X20.toBitVec - ms5.data.regs.X9.toBitVec) = _
    rw [hx20_5, hx9_5, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofBitVec]
    apply congrArg UInt64.ofBitVec
    rw [harenaEq, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have hx19_7 : ms7.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
    rw [hms7]; dsimp only; rw [hregs6]; exact hx19_5
  have hx20_7 : ms7.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by
    rw [hms7]; dsimp only; rw [hregs6]; exact hx20_5
  have hx21_7 : ms7.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by
    rw [hms7]; dsimp only; rw [hregs6]; exact hx21_5
  have hx22_7 : ms7.data.regs.X22 =
      UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) := by
    rw [hms7]; dsimp only; rw [hregs6]; exact hx22_5
  have hx23_7 : ms7.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth := by
    rw [hms7]; dsimp only; rw [hregs6]; exact hx23_5
  have hsp7 : ms7.data.regs.SP =
      UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
    rw [hms7]; dsimp only; rw [hregs6]; exact hsp5
  have hhi7 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms7.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms7]; dsimp only; rw [hregs6]; exact callee_hi_setXReg hhi5 (by simp)
  have hmem7 : JitMemInv ctx st0.mem fw5 ms7.data.dmem := by rw [hms7]; exact hmem6'
  clear hms7
  -- Step 26: STR X10, [X22, #40]
  obtain ⟨⟨z5, hz5⟩, hmem8⟩ := jitMemInv_store_frame (idx := 7)
    (BitVec.ofNat 64 scrLen) hmem7
    (by simp [fw5, fw4, fw3, fw2, fw1]; exact hslotLt 5 (by decide))
  have hx22Slot7 : (ms7.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 40 =
      ctx.frameBase + BitVec.ofNat 64 (8 * 7) := by
    change ms7.data.regs.X22.toBitVec + BitVec.ofNat 64 (8 * 5) = _
    rw [hx22_7, UInt64.toBitVec_ofBitVec]
    simpa [jitFrameHdrWords, jitFrameWords, jitFrameHdrBytes, jitFrameBytes] using
      frameSlot_addr ctx.frameBase 0 5
  refine ev_step1_bind
    (step_str64_reg hctx hg26 hpc7 (by rw [hx22Slot7]; exact hz5)) fun ms8 hms8 => ?_
  have hpc8 : ms8.pc = ctx.baseAddr + Int64.ofNat (4 * 27) := by rw [hms8]
  have hregs8 : ms8.data.regs = ms7.data.regs := by rw [hms8]
  let fw6 := fw5.set 7 (BitVec.ofNat 64 scrLen)
  have hmem8' : JitMemInv ctx st0.mem fw6 ms8.data.dmem := by
    have hv10 : ms7.data.regs.getRegOrZr64 (.reg .X10) = BitVec.ofNat 64 scrLen := by
      change ms7.data.regs.X10.toBitVec = _; rw [hx10_7, UInt64.toBitVec_ofBitVec]
    rw [hms8]; dsimp only; rw [hx22Slot7, hv10]; exact hmem8
  clear hms8
  -- Step 27: BL +60 (to fnStartIdx m 0 = 42, X30 := baseAddr + 4 * jitOkIdx)
  have hfn0Start : fnStartIdx ctx.m 0 = jitEntryStubLen := by
    unfold fnStartIdx; rw [hfs]; rfl
  refine ev_step1_bind
    (step_bl_relBytes hctx hg27 hpc8 (toIdx := fnStartIdx ctx.m 0)
      (by rw [hfn0Start]; decide)) fun ms9 hms9 => ?_
  have hfn0Get : getFn? ctx.m.fns st0.fnIdx = some fn0 := by rw [hfn0Idx, hfs]; rfl
  have ⟨_, _, fn0', rest', hfs', hna0, hnr0⟩ := jitModuleOk_header hctx.mod_ok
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
    rw [hna0] at hr
    rw [hfr0, hregs0]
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
  have hpc9 : ms9.pc = ctx.baseAddr + Int64.ofNat (4 * fnStartIdx ctx.m st0.fnIdx) := by
    rw [hms9, hfn0Idx]
  have hx30_9 : ms9.data.regs.X30 =
      UInt64.ofBitVec (ctx.baseAddr + Int64.ofNat (4 * jitOkIdx)).toBitVec := by
    rw [hms9]; rfl
  have hx19_9 : ms9.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
    rw [hms9]; dsimp only; rw [hregs8]; exact hx19_7
  have hx20_9 : ms9.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by
    rw [hms9]; dsimp only; rw [hregs8]; exact hx20_7
  have hx21_9 : ms9.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by
    rw [hms9]; dsimp only; rw [hregs8]; exact hx21_7
  have hx22_9 : ms9.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st0.frames.length)) := by
    rw [hms9]; dsimp only; rw [hregs8, hfr0]
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact hx22_7
  have hx23_9 : ms9.data.regs.X23 = UInt64.ofNat st0.remDepth := by
    rw [hms9]; dsimp only; rw [hregs8, hdep0]; exact hx23_7
  have hsp9 : ms9.data.regs.SP =
      UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
    rw [hms9]; dsimp only; rw [hregs8]; exact hsp7
  have hhi9 : ∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
      ms9.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms9]; dsimp only; rw [hregs8]; exact callee_hi_setXReg hhi7 (by simp)
  have hmem9 : JitMemInv ctx st0.mem fw6 ms9.data.dmem := by rw [hms9]; exact hmem8'
  have hcs0 : CallStackRel ctx.m ctx.baseAddr fw6 st0.frames st0.frames.length
      (ctx.baseAddr + Int64.ofNat (4 * jitOkIdx)).toBitVec := by
    rw [hfr0]; exact .nil
  exact sim_fnPrologue hctx (initState_guardInv hctx.mod_ok hinit) hfn0Get hpc0 hregsTake hmemLen0
    (by rw [hfr0, hdep0]; simp) hfw6Len hargs hcs0 hpc9 hx30_9 hx19_9 hx20_9 hx21_9 hx22_9 hx23_9
    hsp9 hhi9 hmem9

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

/-- **Main Milestone 2 Option J-A Theorem (`<= std3`, zero `ImageCheck`, zero QBE IR):**
For any `LQB0` module `p : FlatMod0` compiled cleanly via `jitCompileMod p = .ok img`, executing
the raw emitted AArch64 machine bytes under host-free `Arm64.Native.byteSem` refines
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
    dsimp only [jitMaxInstrs] at h2; omega
  have h0lt : 0 < img.text.size := by
    have h1 := hcode.2.2.1
    have hpos : 0 < (lowerMod m).length := by
      rw [lowerMod_length]; unfold totalArmInstrs; dsimp only [jitEntryStubLen]; omega
    omega
  refine ⟨⟨hcode.1, ⟨0, hcode.2.1, h0lt⟩, jitAbi_scratchWellFormed _ _ _ _⟩, ?_, ?_⟩
  · intro ins hdom
    simp only [jitFuelDom, jitDomBase, Bool.and_eq_true] at hdom
    exact NativeAbi.wellFormed_of_guardDom hdom.1.1.1.1
  · refine ⟨hsz63, jitStackBound, by decide, by decide, ?_, ?_⟩
    · intro ins hdom
      simp only [jitFuelDom, jitDomBase, Bool.and_eq_true] at hdom
      exact conformingCall_of_dom arm64Machine hsz63 ⟨0, hcode.2.1, h0lt⟩ (Nat.le_refl _)
        hdom.1.1.1.1
    · intro baseAddr halign hfit off hoff _ ins hdom inBufs scrBufs s ra R0 hconf
      have hoff0 : off = 0 := Option.some.inj (hoff.symm.trans hcode.2.1)
      subst hoff0
      simp only [jitFuelDom, jitDomBase, Bool.and_eq_true, decide_eq_true_eq] at hdom
      obtain ⟨⟨⟨⟨harenaDom, hinLenEq⟩, hinLe⟩, harenaLe⟩, hnofMatch⟩ := hdom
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
              base_align := halign
              base_fit := hfit
              sp_align := hconf.stack_pre.2
              ra_eq := hconf.stack_pre.1
              arena_le := by dsimp only [ctx]; omega
              in_le := by dsimp only [ctx]; omega
              in_out_le := by dsimp only [ctx]; omega
              arena_nowrap := hnoWrapArena
              frame_nowrap := hnoWrapFrame }
          have hargs := hconf.args_in
          have ha0 : s.regs.X0 = UInt64.ofBitVec inPtr := by
            have h := hargs 0 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            dsimp only [arm64BenchAbi, armArgAt, Reg64s.getXReg, jitAbi, NativeAbi.ofArgs,
              evalNativeArg, List.getD] at h
            simpa using congrArg UInt64.ofBitVec h
          have ha1 : s.regs.X1 = UInt64.ofNat inBs.length := by
            have h := hargs 1 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            dsimp only [arm64BenchAbi, armArgAt, Reg64s.getXReg, jitAbi, NativeAbi.ofArgs,
              evalNativeArg, List.getD] at h
            simpa [u64_ofNat_eq_ofBitVec] using congrArg UInt64.ofBitVec h
          have ha2 : s.regs.X2 = UInt64.ofBitVec arenaBase := by
            have h := hargs 2 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            dsimp only [arm64BenchAbi, armArgAt, Reg64s.getXReg, jitAbi, NativeAbi.ofArgs,
              evalNativeArg, List.getD] at h
            simpa using congrArg UInt64.ofBitVec h
          have ha3 : s.regs.X3 = UInt64.ofNat ctx.arenaLen := by
            have h := hargs 3 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            dsimp only [arm64BenchAbi, armArgAt, Reg64s.getXReg, jitAbi, NativeAbi.ofArgs,
              evalNativeArg, List.getD] at h
            simpa [hscr0Eq, u64_ofNat_eq_ofBitVec, ctx] using congrArg UInt64.ofBitVec h
          have ha4 : s.regs.X4 = UInt64.ofBitVec frameBase := by
            have h := hargs 4 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            dsimp only [arm64BenchAbi, armArgAt, Reg64s.getXReg, jitAbi, NativeAbi.ofArgs,
              evalNativeArg, List.getD] at h
            simpa using congrArg UInt64.ofBitVec h
          have ha5 : s.regs.X5 = UInt64.ofNat m.outLen := by
            have h := hargs 5 (by simp [jitAbi, NativeAbi.ofArgs]) (by decide)
            dsimp only [arm64BenchAbi, armArgAt, Reg64s.getXReg, jitAbi, NativeAbi.ofArgs,
              evalNativeArg, List.getD] at h
            simpa [m] using congrArg UInt64.ofBitVec h
          -- Unpack initial conforming-call memory into `sw0` and `fw0`
          have hmemSep := hconf.mem_sep
          dsimp only [arm64Machine, arm64BenchAbi, arenaMem] at hmemSep
          rw [sep_emp] at hmemSep
          have hspRegSep :
              (region (s.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) jitStackBound ⋆
                (Eq (inBs.At inPtr) ⋆ Eq (scr0.At arenaBase) ⋆ Eq (scr1.At frameBase) ⋆
                  (arenaMem inRest ⋆ R0))) s.dmem := by
            sep_ac hmemSep
          obtain ⟨mStk, mRest, hu, hd, hmStk, hmRest⟩ := sep_iff.mp hspRegSep
          obtain ⟨sw0, hswLen, hswArr⟩ := region_48_to_array64 _ hmStk
          have hmemArr : (array64 (s.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) sw0 ⋆
              (Eq (inBs.At inPtr) ⋆ Eq (scr0.At arenaBase) ⋆ Eq (scr1.At frameBase) ⋆
                (arenaMem inRest ⋆ R0))) s.dmem :=
            sep_iff.mpr ⟨mStk, mRest, hu, hd, hswArr, hmRest⟩
          have hfwBytesLt : 8 * jitFrameBufWords m.maxDepth ≤ 2 ^ 64 := by
            have hmd := (jitModuleOk_header hm).2.1
            unfold jitFrameBufWords
            dsimp only [jitFrameHdrWords, jitFrameWords, maxAllowedDepth] at hmd ⊢
            omega
          have hscr1Arr : Eq (scr1.At frameBase) =
              array64 frameBase (List.replicate (jitFrameBufWords m.maxDepth) 0#64) := by
            rw [hscr1Eq]; exact replicate_zero_eq_array64 frameBase _ hfwBytesLt
          rw [hscr0Eq, hscr1Arr] at hmemArr
          have hmem0 : (Eq (ctx.inBs.At ctx.inPtr) ⋆
              Eq ((List.replicate ctx.arenaLen (0 : UInt8)).At ctx.arenaBase) ⋆
              array64 ctx.frameBase (List.replicate (jitFrameBufWords ctx.m.maxDepth) 0#64) ⋆
              array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) sw0 ⋆
              ctx.frameR) ctx.sEntry.dmem := by
            dsimp only [ctx]; sep_ac hmemArr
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
            intro h
            rw [hins0] at hnofMatch
            rw [h] at hnofMatch
            cases hnofMatch
          have hnofSteps : runStepsUnchecked ctx.m fuel st0 ≠ .outOfFuel := by
            intro h
            apply hnofSafe
            rw [← hrunEq]
            unfold runUnchecked
            rw [hinit]; dsimp only; rw [h]
          -- Phase 1: entry prologue (0..11)
          have hevPro := sim_entry_prologue hctx hswLen ha0 ha1 ha2 ha3 ha4 ha5 hmem0
          -- Phase 2: input copy loop (12..18)
          have hevCopy : Eventually (byteStep1 ctx.img ctx.baseAddr)
              (fun ms' =>
                ms'.pc = ctx.baseAddr + Int64.ofNat (4 * 19) ∧
                ms'.data.regs.X1 = UInt64.ofNat ctx.inBs.length ∧
                ms'.data.regs.X5 = UInt64.ofNat ctx.m.outLen ∧
                ms'.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase ∧
                ms'.data.regs.X20 = UInt64.ofNat ctx.arenaLen ∧
                ms'.data.regs.X21 = UInt64.ofBitVec ctx.frameBase ∧
                ms'.data.regs.X22 =
                  UInt64.ofBitVec (ctx.frameBase + BitVec.ofNat 64 jitFrameHdrBytes) ∧
                ms'.data.regs.X23 = UInt64.ofNat ctx.m.maxDepth ∧
                ms'.data.regs.SP =
                  UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) ∧
                (∀ r ∈ [XReg.X24, .X25, .X26, .X27, .X28, .X29],
                  ms'.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) ∧
                JitMemInv ctx st0.mem (List.replicate (jitFrameBufWords ctx.m.maxDepth) 0#64)
                  ms'.data.dmem)
              ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
            refine ev_trans hevPro fun ms12 h12 => ?_
            obtain ⟨hpc12, hx1, hx5, hx9, hx10, hx11, hx19, hx20, hx21, hx22, hx23, hsp12,
              hhi12, hcm⟩ := h12
            have hevLoop := sim_copy_input hctx harenaEq ctx.inBs.length 0
              (List.replicate ctx.arenaLen 0) ms12 (by omega) (List.length_replicate)
              (fun j hj => by omega)
              (fun j _ hj => by rw [List.getElem?_replicate]; simp [hj])
              hpc12 hx1 hx5 hx9 hx10 hx11 hx19 hx20 hx21 hx22 hx23 hsp12 hhi12 hcm
            refine eventually_weaken _ _ _ _ (fun ms19 h19 => ?_) hevLoop
            obtain ⟨hpc19, hx1', hx5', hx19', hx20', hx21', hx22', hx23', hsp19, hhi19, hcm19⟩ :=
              h19
            refine ⟨hpc19, hx1', hx5', hx19', hx20', hx21', hx22', hx23', hsp19, hhi19, ?_⟩
            unfold JitMemInv
            rw [hmemBytes0]
            exact hcm19
          -- Phase 3: ABI init (19..27) + fn0 prologue -> JitStateInv ctx st0
          have hevInit : Eventually (byteStep1 ctx.img ctx.baseAddr) (JitStateInv ctx st0)
              ⟨ctx.sEntry, ctx.baseAddr + Int64.ofNat 0⟩ := by
            refine ev_trans hevCopy fun ms19 h19 => ?_
            obtain ⟨hpc19, hx1', hx5', hx19', hx20', hx21', hx22', hx23', hsp19, hhi19, hjm19⟩ :=
              h19
            exact sim_init_abi_and_call hctx harenaEq hfs hinit hfn0Idx hpc0 hfr0 hdep0 hregs0
              (by rw [hmemLen0, ← harenaEq]) (List.length_replicate) hpc19 hx1' hx5' hx19' hx20'
              hx21' hx22' hx23' hsp19 hhi19 hjm19
          -- Phase 4: runStepsUnchecked + epilogue (L_ok or L_trap)
          have hevFinal : Eventually (byteStep1 ctx.img ctx.baseAddr)
              (ReturnPost arm64Machine ctx.sEntry ctx.ra jitStackBound R0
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

/-- Operational soundness corollary: every conforming AArch64 `byteSem` run of `jitCompileMod p` on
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
AArch64 `byteSem` run satisfying `JitExecRel (sfiWrap p) inBs scrLen fuel obs`. -/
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

/-- Direct `evalFuelFree` refinement for AArch64 `byteSem`: whenever `runSafeMod0 p ... fuel = .ok`
and `jitCompileMod p = .ok img`, every conforming AArch64 `byteSem` run returns `status = 0` and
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

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
