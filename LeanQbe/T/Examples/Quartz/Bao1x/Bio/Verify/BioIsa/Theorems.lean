/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.System
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm

/-!
# `BioMachine` Meta-Theorems, Device Frame Conditions, and Errata Witnesses (`BioIsa.Theorems`)

Establishes the core architectural guarantees of `BioMachine` (`<= std3`, zero `sorry`,
zero `native_decide`, zero `bv_decide`):
1. **Determinism:** `stepCore_deterministic`, `stepSystem_deterministic`.
2. **`x0 = 0` invariant:** `bioRegs_x0_always_zero`, `readBioReg_x0_always_zero`,
   `stepCore_preserves_x0_zero`.
3. **Trap & blocking invariants:** `stepCore_trapped_idempotent`,
   `stepCore_blocked_no_state_change`, `stepCore_blockedWriteback_frame`.
4. **Device-register frame conditions (`x16..x31`):** exact masked-pin preservation for
   `x21..x25`, mask isolation for `x26..x27`, event bit-23:0 isolation for `x28..x29`,
   read-only no-ops for `x30..x31`, and single-FIFO framing for `x16..x19`.
5. **BDMA filter & host imem exclusion:** `routeAddr_filtered_mem_gutter`,
   `routeAddr_filtered_peri_gutter`, `routeAddr_disableFilterPeri_irrelevant`,
   `filterRangeMatches_maxPage_false`, `routeAddr_unmapped_decerr`,
   `hostWriteImem_ignored_when_enabled`, `hostReadImem_none_when_enabled`.
6. **Quantum timing:** `stepSystem_coreStep_blocks_waitQuantum`,
   `stepSystem_quantumTick_increments_epoch`, `stepSystem_quantumTick_releases_waitQuantum`.
7. **RTL errata & fix witnesses:** E1a (`LUI` phantom `x21`), E2 (`c.slli a0, 20`),
   E3 (`addi a0, x16, 16` clobber), E7 (`x30` non-blocking when `eventMask = 0`),
   E8 (9-word FIFO capacity & `RESTART` clears FIFO), E9.2b (`add a0, x16, x30`),
   and `snapOut` continuity.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

open Kraken.RISCV

/-! ## 1. Determinism & `x0 = 0` Invariants -/

/-- Relational wrapper around `stepCore` for stating relational determinism cleanly. -/
@[expose] def StepCoreRel (cid : CoreId) (env : BioCoreEnv)
    (s : BioCoreState × BioSharedState) (s' : BioCoreState × BioSharedState × StepStatus) : Prop :=
  stepCore cid s.1 s.2 env = s'

/-- Single-core step is deterministic given `(cid, core, shared, env)`. -/
theorem stepCore_deterministic {cid : CoreId} {env : BioCoreEnv}
    {s : BioCoreState × BioSharedState} {r₁ r₂ : BioCoreState × BioSharedState × StepStatus}
    (h₁ : StepCoreRel cid env s r₁) (h₂ : StepCoreRel cid env s r₂) : r₁ = r₂ :=
  h₁.symm.trans h₂

/-- System-level step is deterministic given `(sys, ev)`. -/
theorem stepSystem_deterministic (sys : BioSystem) (ev : BioEvent)
    {r₁ r₂ : BioSystem × Option StepStatus}
    (h₁ : stepSystem sys ev = r₁) (h₂ : stepSystem sys ev = r₂) : r₁ = r₂ :=
  h₁.symm.trans h₂

/-- `x0` is structurally always `0#32` in `BioRegs`. -/
theorem bioRegs_x0_always_zero (regs : BioRegs) : regs.get .x0 = 0#32 := rfl

/-- Reading `x0` through `readBioReg` always returns `0#32`. -/
theorem readBioReg_x0_always_zero (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) :
    readBioReg cid core shared env .x0 = 0#32 := rfl

/-- `x0` remains `0#32` after every `stepCore` transition. -/
theorem stepCore_preserves_x0_zero (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) :
    (stepCore cid core shared env).1.regs.get .x0 = 0#32 := rfl

/-! ## 2. Trapped & Blocking State-Preservation Theorems -/

/-- Once a core has trapped (`core.trapped = true`), `stepCore` makes zero state change and
returns `.blocked .trapped`. -/
theorem stepCore_trapped_idempotent (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (ht : core.trapped = true) :
    stepCore cid core shared env = (core, shared, .blocked .trapped) := by
  unfold stepCore; simp [ht]

/-- **Blocked Core Zero-State-Change Theorem (`stepCore_blocked_no_state_change`):**
Whenever `stepCore` returns `.blocked reason`, BOTH `core` and `shared` are completely
unchanged (`core' = core ∧ shared' = shared`). -/
theorem stepCore_blocked_no_state_change (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {reason : BlockReason}
    (hblk : (stepCore cid core shared env).2.2 = .blocked reason) :
    (stepCore cid core shared env).1 = core ∧
    (stepCore cid core shared env).2.1 = shared := by
  unfold stepCore at hblk ⊢
  cases ht : core.trapped <;> rw [ht] at hblk
  · simp only [Bool.false_eq_true, ↓reduceIte] at hblk ⊢
    cases hpw : core.pendingWb with
    | some wb =>
      rw [hpw] at hblk; dsimp only at hblk ⊢
      cases hcw : checkWriteBlock shared env wb.rd with
      | some r => exact ⟨rfl, rfl⟩
      | none => rw [hcw] at hblk; cases hblk
    | none =>
      rw [hpw] at hblk; dsimp only at hblk ⊢
      cases hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
                             (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) with
      | none => rw [hdec] at hblk; cases hblk
      | some d =>
        rw [hdec] at hblk; dsimp only at hblk ⊢
        cases hrb : checkReadBlock core shared env d with
        | some r => exact ⟨rfl, rfl⟩
        | none =>
          rw [hrb] at hblk; dsimp only at hblk ⊢
          cases hdp : execBioDatapath cid (popMaskedFifos shared (bioFifoRdMask d))
              (buildKrakenEvalRegs cid core shared env d) (core.pc &&& ~~~1#32) d with
          | none => rw [hdp] at hblk; cases hblk
          | some res =>
            rw [hdp] at hblk; rcases res with ⟨nextPc, wbVal?, sharedAfterMem⟩
            dsimp only at hblk ⊢
            cases hrd : d.rd with
            | none => rw [hrd] at hblk; cases hblk
            | some rd =>
              rw [hrd] at hblk
              cases hwb : wbVal? with
              | none => rw [hwb] at hblk; cases hblk
              | some wdata =>
                rw [hwb] at hblk; dsimp only at hblk ⊢
                cases hcw : checkWriteBlock sharedAfterMem env rd with
                | none => rw [hcw] at hblk; cases hblk
                | some r =>
                  rw [hcw] at hblk; dsimp only at hblk ⊢
                  cases hvol : hasSideEffectOrVolatileRead d <;> rw [hvol] at hblk
                  · exact ⟨rfl, rfl⟩
                  · simp only [↓reduceIte] at hblk; cases hblk
  · exact ⟨rfl, rfl⟩

private theorem execBioDatapath_preserves_nonMem (cid : CoreId) (shared : BioSharedState)
    (evalRegs : RegFile 32) (pc32 : BitVec 32) (d : DecodedBioInstr)
    {nextPc : BitVec 32} {wbVal? : Option (BitVec 32)} {sh' : BioSharedState}
    (h : execBioDatapath cid shared evalRegs pc32 d = some (nextPc, wbVal?, sh')) :
    sh'.fifos = shared.fifos ∧ sh'.gpio = shared.gpio ∧
    sh'.eventBits = shared.eventBits ∧ sh'.fifoEvents = shared.fifoEvents ∧
    sh'.filter = shared.filter ∧ sh'.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → sh'.imems.get c' = shared.imems.get c') := by
  have hwrM : ∀ (sh : BioSharedState) (a w : BitVec 32) (strb : BitVec 4),
      let sh1 := bioWriteMasked cid sh a w strb
      sh1.fifos = sh.fifos ∧ sh1.gpio = sh.gpio ∧ sh1.eventBits = sh.eventBits ∧
      sh1.fifoEvents = sh.fifoEvents ∧ sh1.filter = sh.filter ∧ sh1.irqCfg = sh.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → sh1.imems.get c' = sh.imems.get c') := by
    intro sh a w strb
    unfold bioWriteMasked
    cases routeAddr sh.filter a with
    | localRam widx =>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun c' hne => Vec4.get_set_of_ne _ hne.symm _⟩
    | bdmaPeri _ _ | bdmaMem _ _ | bdmaUnmapped =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have heff : ∀ (sh : BioSharedState) (eff : Kraken.RISCV.Effects 32)
      (st' : Kraken.RISCV.MachineState 32) (sh1 : BioSharedState),
      evalBioEffects cid sh eff = some (st', sh1) →
      sh1.fifos = sh.fifos ∧ sh1.gpio = sh.gpio ∧ sh1.eventBits = sh.eventBits ∧
      sh1.fifoEvents = sh.fifoEvents ∧ sh1.filter = sh.filter ∧ sh1.irqCfg = sh.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → sh1.imems.get c' = sh.imems.get c') := by
    intro sh eff
    induction eff generalizing sh with
    | done _ =>
      intro _ _ h; simp only [evalBioEffects, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      intro st' sh1 h; exact ih () sh st' sh1 h
    | nonmem_load _ _ _ _ ih =>
      intro st' sh1 h; exact ih _ _ sh st' sh1 h
    | nonmem_store _ addr bs _ ih =>
      intro st' sh1 h
      have hmid := ih _ _ st' sh1 h
      have hstep :
          let sh0 := if bs.length == 1 then bioWriteByte cid sh addr (BitVec.ofBytes 8 bs)
            else if bs.length == 2 then bioWriteHalf cid sh addr (BitVec.ofBytes 16 bs)
            else bioWriteWord32 cid sh addr (BitVec.ofBytes 32 bs)
          sh0.fifos = sh.fifos ∧ sh0.gpio = sh.gpio ∧ sh0.eventBits = sh.eventBits ∧
          sh0.fifoEvents = sh.fifoEvents ∧ sh0.filter = sh.filter ∧ sh0.irqCfg = sh.irqCfg ∧
          (∀ c' : CoreId, c' ≠ cid → sh0.imems.get c' = sh.imems.get c') := by
        split
        · exact hwrM sh addr _ _
        · split
          · exact hwrM sh addr _ _
          · exact hwrM sh addr _ _
      exact ⟨hmid.1.trans hstep.1, hmid.2.1.trans hstep.2.1, hmid.2.2.1.trans hstep.2.2.1,
        hmid.2.2.2.1.trans hstep.2.2.2.1, hmid.2.2.2.2.1.trans hstep.2.2.2.2.1,
        hmid.2.2.2.2.2.1.trans hstep.2.2.2.2.2.1,
        fun c' hne => (hmid.2.2.2.2.2.2 c' hne).trans (hstep.2.2.2.2.2.2 c' hne)⟩
    | gp_unaligned _ _ | unimplemented _ | divide_error | unaligned_sp _
    | nonmem_rmw _ _ _ _ _ _ | undefined _ =>
      intro _ _ h; simp [evalBioEffects] at h
  unfold execBioDatapath execBioDatapathOp at h; dsimp only at h
  cases he : evalBioEffects cid shared _ with
  | some p =>
    rw [he] at h; rcases p with ⟨st', sh1⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl⟩
    exact heff shared _ st' sh1 he
  | none =>
    rw [he] at h
    unfold execMisalignedFallback at h; dsimp only at h
    cases hop : d.instr.op with
    | LH _ _ | LHU _ _ | LW _ _ =>
      rw [hop] at h; dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | SH _ _ | SW _ _ =>
      rw [hop] at h; dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩
      exact hwrM shared _ _ _
    | _ => rw [hop] at h; dsimp only at h; cases h

/-- **Writeback-Phase Blocked Frame Theorem (`stepCore_blockedWriteback_frame`):**
Whenever `stepCore` returns `.blockedWriteback reason`, ONLY the read-phase FIFO pop(s)
and `core.pendingWb` change; `pc`, `regs`, `gpioMask`, `eventMask`, `trapped`, `gpio`,
`eventBits`, `fifoEvents`, `filter`, `irqCfg`, and other cores' `imems` are unchanged! -/
theorem stepCore_blockedWriteback_frame (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) {reason : BlockReason}
    (hbw : (stepCore cid core shared env).2.2 = .blockedWriteback reason) :
    let res := stepCore cid core shared env
    res.1.pc = core.pc ∧ res.1.regs = core.regs ∧
    res.1.gpioMask = core.gpioMask ∧ res.1.eventMask = core.eventMask ∧
    res.1.trapped = core.trapped ∧ res.1.pendingWb.isSome = true ∧
    res.2.1.gpio = shared.gpio ∧ res.2.1.eventBits = shared.eventBits ∧
    res.2.1.fifoEvents = shared.fifoEvents ∧ res.2.1.filter = shared.filter ∧
    res.2.1.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → res.2.1.imems.get c' = shared.imems.get c') := by
  dsimp only
  unfold stepCore at hbw ⊢
  cases ht : core.trapped <;> rw [ht] at hbw
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbw ⊢
    cases hpw : core.pendingWb with
    | some wb =>
      rw [hpw] at hbw; dsimp only at hbw
      cases hcw : checkWriteBlock shared env wb.rd <;> rw [hcw] at hbw <;> cases hbw
    | none =>
      rw [hpw] at hbw; dsimp only at hbw ⊢
      cases hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
                             (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) with
      | none => rw [hdec] at hbw; cases hbw
      | some d =>
        rw [hdec] at hbw; dsimp only at hbw ⊢
        cases hrb : checkReadBlock core shared env d with
        | some r => rw [hrb] at hbw; cases hbw
        | none =>
          rw [hrb] at hbw; dsimp only at hbw ⊢
          cases hdp : execBioDatapath cid (popMaskedFifos shared (bioFifoRdMask d))
              (buildKrakenEvalRegs cid core shared env d) (core.pc &&& ~~~1#32) d with
          | none => rw [hdp] at hbw; cases hbw
          | some res =>
            rw [hdp] at hbw; rcases res with ⟨nextPc, wbVal?, sharedAfterMem⟩
            dsimp only at hbw ⊢
            cases hrd : d.rd with
            | none => rw [hrd] at hbw; cases hbw
            | some rd =>
              rw [hrd] at hbw
              cases hwb : wbVal? with
              | none => rw [hwb] at hbw; cases hbw
              | some wdata =>
                rw [hwb] at hbw; dsimp only at hbw ⊢
                cases hcw : checkWriteBlock sharedAfterMem env rd with
                | none => rw [hcw] at hbw; cases hbw
                | some r =>
                  rw [hcw] at hbw; dsimp only at hbw ⊢
                  cases hvol : hasSideEffectOrVolatileRead d <;> rw [hvol] at hbw
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hbw; cases hbw
                  · rw [ite_eq_left rfl]
                    have hfr := execBioDatapath_preserves_nonMem cid _ _ _ d hdp
                    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
                      hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1,
                      hfr.2.2.2.2.2.2⟩
  · simp only [↓reduceIte] at hbw; cases hbw

/-! ## 3. Device-Register Frame Conditions (`x16..x31`) -/

/-- Writing FIFO `x16..x19` modifies ONLY that FIFO, preserving the other 3 FIFOs,
`gpio`, `eventBits`, `imems`, `extMem`, `filter`, and all core state. -/
theorem applyDeviceWrite_fifo_frame (core : BioCoreState) (shared : BioSharedState)
    (fid : FifoId) (wdata : BitVec 32) :
    let rd : Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    let (c', sh') := applyDeviceWrite core shared rd wdata
    c' = core ∧
    sh'.fifos.get fid = (shared.fifos.get fid).push wdata ∧
    (∀ f' : FifoId, f' ≠ fid → sh'.fifos.get f' = shared.fifos.get f') ∧
    sh'.gpio = shared.gpio ∧ sh'.eventBits = shared.eventBits ∧
    sh'.imems = shared.imems ∧ sh'.extMem = shared.extMem ∧ sh'.filter = shared.filter := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    refine ⟨rfl, Vec4.get_set_same _ 0 _, fun f' hne => Vec4.get_set_of_ne _ hne.symm _,
      rfl, rfl, rfl, rfl, rfl⟩
  | 1, _ =>
    refine ⟨rfl, Vec4.get_set_same _ 1 _, fun f' hne => Vec4.get_set_of_ne _ hne.symm _,
      rfl, rfl, rfl, rfl, rfl⟩
  | 2, _ =>
    refine ⟨rfl, Vec4.get_set_same _ 2 _, fun f' hne => Vec4.get_set_of_ne _ hne.symm _,
      rfl, rfl, rfl, rfl, rfl⟩
  | 3, _ =>
    refine ⟨rfl, Vec4.get_set_same _ 3 _, fun f' hne => Vec4.get_set_of_ne _ hne.symm _,
      rfl, rfl, rfl, rfl, rfl⟩
  | _ + 4, hn => omega

/-- Writing `x20` (quantum) leaves `(core, shared)` unchanged. -/
theorem applyDeviceWrite_x20_noop (core : BioCoreState) (shared : BioSharedState)
    (wdata : BitVec 32) :
    applyDeviceWrite core shared .x20 wdata = (core, shared) := rfl

private theorem gpio_withOut_fields (g : GpioState) (v : BitVec 32) :
    (g.withOut v).out = v ∧ (g.withOut v).dir = g.dir := by
  unfold GpioState.withOut; cases g.snapOut <;> exact ⟨rfl, rfl⟩

private theorem gpio_withDir_fields (g : GpioState) (v : BitVec 32) :
    (g.withDir v).dir = v ∧ (g.withDir v).out = g.out := by
  unfold GpioState.withDir; cases g.snapOut <;> exact ⟨rfl, rfl⟩

/-- Writing `x21` (GPIO masked overwrite) modifies ONLY `gpio.out` bits enabled in
`core.gpioMask`, leaving unmasked pins, `gpio.dir`, `fifos`, `eventBits`, `imems`, `extMem`,
and `core` unchanged. -/
theorem applyDeviceWrite_x21_frame (core : BioCoreState) (shared : BioSharedState)
    (wdata : BitVec 32) :
    let (c', sh') := applyDeviceWrite core shared .x21 wdata
    c' = core ∧
    sh'.gpio.out = (shared.gpio.out &&& ~~~core.gpioMask) ||| (wdata &&& core.gpioMask) ∧
    (sh'.gpio.out &&& ~~~core.gpioMask = shared.gpio.out &&& ~~~core.gpioMask) ∧
    sh'.gpio.dir = shared.gpio.dir ∧ sh'.fifos = shared.fifos ∧
    sh'.eventBits = shared.eventBits ∧ sh'.imems = shared.imems ∧
    sh'.extMem = shared.extMem := by
  dsimp only [applyDeviceWrite]
  have hwo := gpio_withOut_fields shared.gpio
    ((shared.gpio.out &&& ~~~core.gpioMask) ||| (wdata &&& core.gpioMask))
  refine ⟨rfl, hwo.1, ?_, hwo.2, rfl, rfl, rfl, rfl⟩
  rw [hwo.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases core.gpioMask.getLsbD i <;> cases shared.gpio.out.getLsbD i <;>
    cases wdata.getLsbD i <;> rfl

/-- Writing `x22` (GPIO masked set) changes ONLY `gpio.out` bits enabled in `core.gpioMask`
(setting bits where `gpioMask[i] = 1 ∧ wdata[i] = 1`), leaving all unmasked pins, `dir`,
`fifos`, `eventBits`, `imems`, `extMem`, and `core` unchanged. -/
theorem applyDeviceWrite_x22_frame (core : BioCoreState) (shared : BioSharedState)
    (wdata : BitVec 32) :
    let (c', sh') := applyDeviceWrite core shared .x22 wdata
    c' = core ∧
    sh'.gpio.out = shared.gpio.out ||| (core.gpioMask &&& wdata) ∧
    (sh'.gpio.out &&& ~~~core.gpioMask = shared.gpio.out &&& ~~~core.gpioMask) ∧
    sh'.gpio.dir = shared.gpio.dir ∧ sh'.fifos = shared.fifos ∧
    sh'.eventBits = shared.eventBits ∧ sh'.imems = shared.imems ∧
    sh'.extMem = shared.extMem := by
  dsimp only [applyDeviceWrite]
  have hwo := gpio_withOut_fields shared.gpio (shared.gpio.out ||| (core.gpioMask &&& wdata))
  refine ⟨rfl, hwo.1, ?_, hwo.2, rfl, rfl, rfl, rfl⟩
  rw [hwo.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases core.gpioMask.getLsbD i <;> cases shared.gpio.out.getLsbD i <;>
    cases wdata.getLsbD i <;> rfl

/-- Writing `x23` (GPIO masked clear-on-0) clears ONLY `gpio.out` bits where
`core.gpioMask[i] = 1 ∧ wdata[i] = 0`, leaving all unmasked pins, `dir`, `fifos`,
`eventBits`, `imems`, `extMem`, and `core` unchanged. -/
theorem applyDeviceWrite_x23_frame (core : BioCoreState) (shared : BioSharedState)
    (wdata : BitVec 32) :
    let (c', sh') := applyDeviceWrite core shared .x23 wdata
    c' = core ∧
    sh'.gpio.out = shared.gpio.out &&& ~~~(core.gpioMask &&& ~~~wdata) ∧
    (sh'.gpio.out &&& ~~~core.gpioMask = shared.gpio.out &&& ~~~core.gpioMask) ∧
    sh'.gpio.dir = shared.gpio.dir ∧ sh'.fifos = shared.fifos ∧
    sh'.eventBits = shared.eventBits ∧ sh'.imems = shared.imems ∧
    sh'.extMem = shared.extMem := by
  dsimp only [applyDeviceWrite]
  have hwo := gpio_withOut_fields shared.gpio (shared.gpio.out &&& ~~~(core.gpioMask &&& ~~~wdata))
  refine ⟨rfl, hwo.1, ?_, hwo.2, rfl, rfl, rfl, rfl⟩
  rw [hwo.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases core.gpioMask.getLsbD i <;> cases shared.gpio.out.getLsbD i <;>
    cases wdata.getLsbD i <;> rfl

/-- Writing `x24` (GPIO direction set = output) sets ONLY `gpio.dir` bits enabled in
`core.gpioMask`, leaving unmasked direction bits, `gpio.out`, and all other state unchanged. -/
theorem applyDeviceWrite_x24_frame (core : BioCoreState) (shared : BioSharedState)
    (wdata : BitVec 32) :
    let (c', sh') := applyDeviceWrite core shared .x24 wdata
    c' = core ∧
    sh'.gpio.dir = shared.gpio.dir ||| (core.gpioMask &&& wdata) ∧
    (sh'.gpio.dir &&& ~~~core.gpioMask = shared.gpio.dir &&& ~~~core.gpioMask) ∧
    sh'.gpio.out = shared.gpio.out ∧ sh'.fifos = shared.fifos ∧
    sh'.eventBits = shared.eventBits := by
  dsimp only [applyDeviceWrite]
  have hwd := gpio_withDir_fields shared.gpio (shared.gpio.dir ||| (core.gpioMask &&& wdata))
  refine ⟨rfl, hwd.1, ?_, hwd.2, rfl, rfl⟩
  rw [hwd.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases core.gpioMask.getLsbD i <;> cases shared.gpio.dir.getLsbD i <;>
    cases wdata.getLsbD i <;> rfl

/-- Writing `x25` (GPIO direction clear-on-1 = input) clears ONLY `gpio.dir` bits where
`core.gpioMask[i] = 1 ∧ wdata[i] = 1`, leaving unmasked direction bits and `gpio.out` unchanged. -/
theorem applyDeviceWrite_x25_frame (core : BioCoreState) (shared : BioSharedState)
    (wdata : BitVec 32) :
    let (c', sh') := applyDeviceWrite core shared .x25 wdata
    c' = core ∧
    sh'.gpio.dir = shared.gpio.dir &&& ~~~(core.gpioMask &&& wdata) ∧
    (sh'.gpio.dir &&& ~~~core.gpioMask = shared.gpio.dir &&& ~~~core.gpioMask) ∧
    sh'.gpio.out = shared.gpio.out ∧ sh'.fifos = shared.fifos ∧
    sh'.eventBits = shared.eventBits := by
  dsimp only [applyDeviceWrite]
  have hwd := gpio_withDir_fields shared.gpio (shared.gpio.dir &&& ~~~(core.gpioMask &&& wdata))
  refine ⟨rfl, hwd.1, ?_, hwd.2, rfl, rfl⟩
  rw [hwd.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases core.gpioMask.getLsbD i <;> cases shared.gpio.dir.getLsbD i <;>
    cases wdata.getLsbD i <;> rfl

/-- Complete shared-state frame for GPIO device writes (`x21..x25`): leaves `fifos`, `eventBits`,
`fifoEvents`, `imems`, `extMem`, `filter`, and `irqCfg` completely unchanged. -/
theorem applyDeviceWrite_gpio_full_frame (core : BioCoreState) (shared : BioSharedState)
    (rd : Reg) (wdata : BitVec 32)
    (hgpio : rd = .x21 ∨ rd = .x22 ∨ rd = .x23 ∨ rd = .x24 ∨ rd = .x25) :
    let (c', sh') := applyDeviceWrite core shared rd wdata
    c' = core ∧ sh'.fifos = shared.fifos ∧ sh'.eventBits = shared.eventBits ∧
    sh'.fifoEvents = shared.fifoEvents ∧ sh'.imems = shared.imems ∧
    sh'.extMem = shared.extMem ∧ sh'.filter = shared.filter ∧ sh'.irqCfg = shared.irqCfg := by
  rcases hgpio with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Writing `x26` updates ONLY `core.gpioMask`. -/
theorem applyDeviceWrite_x26_frame (core : BioCoreState) (shared : BioSharedState)
    (wdata : BitVec 32) :
    applyDeviceWrite core shared .x26 wdata = ({ core with gpioMask := wdata }, shared) := rfl

/-- Writing `x27` updates ONLY `core.eventMask`. -/
theorem applyDeviceWrite_x27_frame (core : BioCoreState) (shared : BioSharedState)
    (wdata : BitVec 32) :
    applyDeviceWrite core shared .x27 wdata = ({ core with eventMask := wdata }, shared) := rfl

/-- Writing `x28` sets ONLY `shared.eventBits[23:0]` (upper bits `[31:24]` ignored). -/
theorem applyDeviceWrite_x28_frame (core : BioCoreState) (shared : BioSharedState)
    (wdata : BitVec 32) :
    applyDeviceWrite core shared .x28 wdata =
      (core, { shared with eventBits := shared.eventBits ||| wdata.extractLsb' 0 24 }) := rfl

/-- Writing `x29` clears ONLY `shared.eventBits[23:0]` (upper bits `[31:24]` ignored). -/
theorem applyDeviceWrite_x29_frame (core : BioCoreState) (shared : BioSharedState)
    (wdata : BitVec 32) :
    applyDeviceWrite core shared .x29 wdata =
      (core, { shared with eventBits := shared.eventBits &&& ~~~(wdata.extractLsb' 0 24) }) := rfl

/-- Writing read-only `x30` or `x31` is a complete no-op. -/
theorem applyDeviceWrite_x30_x31_noop (core : BioCoreState) (shared : BioSharedState)
    (wdata : BitVec 32) :
    applyDeviceWrite core shared .x30 wdata = (core, shared) ∧
    applyDeviceWrite core shared .x31 wdata = (core, shared) := ⟨rfl, rfl⟩

/-! ## 4. BDMA Address Filter Isolation & Host Imem Exclusion -/

/-- Host writes to core `cid`'s instruction memory are ignored while core `cid` is enabled
(`bio_bdma.sv:1738`). -/
theorem hostWriteImem_ignored_when_enabled (sys : BioSystem) (cid : CoreId)
    (wordAddr : BitVec 10) (data : BitVec 32) (hen : sys.coreEnabled.get cid = true) :
    applyHostAction sys (.writeImem cid wordAddr data) = sys := by
  simp [applyHostAction, hen]

/-- Host bulk loads to core `cid`'s instruction memory are ignored while core `cid` is enabled. -/
theorem hostLoadImem_ignored_when_enabled (sys : BioSystem) (cid : CoreId)
    (baseWord : BitVec 10) (words : List (BitVec 32)) (hen : sys.coreEnabled.get cid = true) :
    applyHostAction sys (.loadImem cid baseWord words) = sys := by
  simp [applyHostAction, hen]

/-- Host readback of core `cid`'s instruction memory is undefined (`none`) while enabled. -/
theorem hostReadImem_none_when_enabled (sys : BioSystem) (cid : CoreId)
    (wordAddr : BitVec 10) (hen : sys.coreEnabled.get cid = true) :
    hostReadImem sys cid wordAddr = none := by
  simp [hostReadImem, hen]

/-- Any address `< 0x1000` routes to core-private 4 KiB RAM at `addr[11:2]`. -/
theorem routeAddr_localRam_of_lt_0x1000 (cfg : FilterConfig) (addr : BitVec 32)
    (hlt : addr.toNat < 0x1000) :
    routeAddr cfg addr = .localRam (addr.extractLsb' 2 10) := by
  unfold routeAddr
  have hal : (addr &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlt2 : 12 ≤ 28 + i := by omega
    have hdiv : addr.toNat / 2 ^ (28 + i) = 0 := by
      apply Nat.div_eq_of_lt
      have : 2 ^ 12 ≤ 2 ^ (28 + i) := Nat.pow_le_pow_right (by omega) hlt2
      omega
    have hbit : addr.getLsbD (28 + i) = false := by
      simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hbit, Bool.false_and,
      Bool.and_false, BitVec.getLsbD_zero]
  have hidx : (addr &&& ~~~3#32).extractLsb' 2 10 = addr.extractLsb' 2 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlt32 : 2 + i < 32 := by omega
    have hdiv : 3 / 2 ^ (2 + i) = 0 := by
      apply Nat.div_eq_of_lt
      have hpow : 4 ≤ 2 ^ (2 + i) := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ 2 + i)
        omega
      omega
    have h3 : (3#32).getLsbD (2 + i) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        show 3 % 2 ^ 32 = 3 from rfl, hdiv]
      rfl
    have hmask : (~~~3#32).getLsbD (2 + i) = true := by
      simp only [BitVec.getLsbD_not, hlt32, decide_true, Bool.true_and, h3, Bool.not_false]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
      hmask, Bool.and_true]
  dsimp only
  rw [hal, hidx]; rfl

/-- **BDMA Memory-Filter Gutter Redirection (`routeAddr_filtered_mem_gutter`, E11):**
Any address in the AXI memory aperture `[0x6000_0000, 0x8000_0000)` that is not permitted
by `filterAllows` redirects to `cfg.memGutter` (never accessing the requested address). -/
theorem routeAddr_filtered_mem_gutter (cfg : FilterConfig) (addr : BitVec 32)
    (htop : (addr &&& ~~~3#32).extractLsb' 29 3 = 0b011#3)
    (hdeny : filterAllows cfg (addr &&& ~~~3#32) = false) :
    routeAddr cfg addr = .bdmaMem cfg.memGutter true := by
  have hne0 : ((addr &&& ~~~3#32).extractLsb' 28 4 == 0#4) = false := by
    apply beq_false_of_ne; intro heq
    have hb := congrArg (fun x => x.getLsbD 1) heq
    have hb2 := congrArg (fun x => x.getLsbD 0) htop
    simp at hb hb2
    rw [hb] at hb2; cases hb2
  unfold routeAddr; dsimp only
  rw [hne0, htop, hdeny]
  rfl

/-- **BDMA Peripheral-Filter Gutter Redirection (`routeAddr_filtered_peri_gutter`, E11):**
Any address in the AHB peripheral aperture `[0x4000_0000, 0x6000_0000)` that is not permitted
by `filterAllows` redirects to `cfg.periGutter`. -/
theorem routeAddr_filtered_peri_gutter (cfg : FilterConfig) (addr : BitVec 32)
    (htop : (addr &&& ~~~3#32).extractLsb' 29 3 = 0b010#3)
    (hdeny : filterAllows cfg (addr &&& ~~~3#32) = false) :
    routeAddr cfg addr = .bdmaPeri cfg.periGutter true := by
  have hne0 : ((addr &&& ~~~3#32).extractLsb' 28 4 == 0#4) = false := by
    apply beq_false_of_ne; intro heq
    have hb := congrArg (fun x => x.getLsbD 2) heq
    have hb2 := congrArg (fun x => x.getLsbD 1) htop
    simp at hb hb2
    rw [hb] at hb2; cases hb2
  unfold routeAddr; dsimp only
  rw [hne0, htop, hdeny]
  rfl

/-- **Erratum E11 (`bio_bdma.sv:1478`):** `SFR_CONFIG.DISABLE_FILTER_PERI` has ZERO effect
on address routing or filtering in silicon (`peri_filter` is wired to `disableFilterMem`). -/
theorem routeAddr_disableFilterPeri_irrelevant (cfg : FilterConfig) (b : Bool)
    (addr : BitVec 32) :
    routeAddr { cfg with disableFilterPeri := b } addr = routeAddr cfg addr := rfl

/-- **Erratum E11 (`bio_bdma.sv:2549-2551`):** Page `0xFFFFF` (`0xFFFF_F000..0xFFFF_FFFF`)
can never match any `FilterRange` due to 21-bit saturation at `0xFFFFF` with strict `<`. -/
theorem filterRangeMatches_maxPage_false (r : FilterRange) :
    filterRangeMatches r 0xFFFFF#20 = false := by
  unfold filterRangeMatches
  dsimp only
  split
  · simp [BitVec.ult]
  · rename_i hle
    let b := (r.base.zeroExtend 21 + r.length.zeroExtend 21).truncate 20
    have hlt : ¬((0xFFFFF#20).toNat < b.toNat) := by
      have hb := b.isLt
      simp only [BitVec.toNat_ofNat] at hb ⊢
      omega
    have hult : (0xFFFFF#20).ult b = false := decide_eq_false hlt
    simp [b, hult]

/-- Unmapped BDMA reads (`routeAddr = .bdmaUnmapped`) always return `0#32` (`DECERR`). -/
theorem bioReadWord32_unmapped_zero (cid : CoreId) (shared : BioSharedState) (addr : BitVec 32)
    (hu : routeAddr shared.filter addr = .bdmaUnmapped) :
    bioReadWord32 cid shared addr = 0#32 := by
  simp [bioReadWord32, hu]

/-- Unmapped BDMA writes (`routeAddr = .bdmaUnmapped`) are silently dropped (`DECERR`). -/
theorem bioWriteMasked_unmapped_noop (cid : CoreId) (shared : BioSharedState) (addr : BitVec 32)
    (wdata : BitVec 32) (wstrb : BitVec 4)
    (hu : routeAddr shared.filter addr = .bdmaUnmapped) :
    bioWriteMasked cid shared addr wdata wstrb = shared := by
  simp [bioWriteMasked, hu]

/-- **Unmapped BDMA `DECERR` Theorem (`routeAddr_unmapped_decerr`, E11):**
Any address outside local RAM (`addr[31:28] ≠ 0`) and outside both crossbar windows
(`[0x4000_0000, 0x8000_0000)`, i.e. `addr[31:29] ∉ {0b010, 0b011}`) routes to `.bdmaUnmapped`,
returning `0#32` on reads and silently dropping writes. -/
theorem routeAddr_unmapped_decerr (cid : CoreId) (shared : BioSharedState) (addr : BitVec 32)
    (wdata : BitVec 32) (wstrb : BitVec 4)
    (hnotLoc : (addr &&& ~~~3#32).extractLsb' 28 4 ≠ 0#4)
    (hnotPeri : (addr &&& ~~~3#32).extractLsb' 29 3 ≠ 0b010#3)
    (hnotMem : (addr &&& ~~~3#32).extractLsb' 29 3 ≠ 0b011#3) :
    routeAddr shared.filter addr = .bdmaUnmapped ∧
    bioReadWord32 cid shared addr = 0#32 ∧
    bioWriteMasked cid shared addr wdata wstrb = shared := by
  have hu : routeAddr shared.filter addr = .bdmaUnmapped := by
    unfold routeAddr; dsimp only
    rw [beq_false_of_ne hnotLoc, beq_false_of_ne hnotPeri, beq_false_of_ne hnotMem]
    rfl
  exact ⟨hu, bioReadWord32_unmapped_zero cid shared addr hu,
    bioWriteMasked_unmapped_noop cid shared addr wdata wstrb hu⟩

/-! ## 5. Quantum Timing Theorems ("One Quantum Per `x20` Access") -/

/-- A `BioEvent.coreStep` (non-quantum step) can NEVER advance past `mv x20, x0`
(`wait_quantum()`): it blocks with `.quantum` and leaves the entire `BioSystem` unchanged. -/
theorem stepSystem_coreStep_blocks_waitQuantum (sys : BioSystem) (cid : CoreId)
    (clkCount : BitVec 30) {d : DecodedBioInstr}
    (hen : sys.coreEnabled.get cid = true)
    (hnt : (sys.cores.get cid).trapped = false)
    (hnp : (sys.cores.get cid).pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sys.shared ((sys.cores.get cid).pc &&& ~~~1#32))
                      (bioFetchWord32 cid sys.shared ((sys.cores.get cid).pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI .x20 .x0 (.int64 0)) :
    stepSystem sys (.coreStep cid clkCount) = (sys, some (.blocked .quantum)) := by
  have hstep : stepCore cid (sys.cores.get cid) sys.shared
      { quantum := false, clkCount := clkCount } =
      (sys.cores.get cid, sys.shared, .blocked .quantum) := by
    rw [stepCore_eq_clean_of_wellFormed cid _ _ _ hnt hnp hdec hwf, hop]
    exact stepCoreCleanOp_waitQuantum_block cid _ _ _ d.size rfl
  unfold stepSystem
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep]
  cases sys with
  | mk cores ce qe sh =>
    dsimp only at *
    have hset : cores.set cid (cores.get cid) = cores := by
      rcases cid with ⟨n, hn⟩; cases cores
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      | _ + 4, hn => omega
    simp [hset]

/-- Every `BioEvent.quantumTick mask` increments `quantumEpoch cid` by exactly 1 whenever
`mask[cid] = 1`, and leaves `quantumEpoch cid` unchanged whenever `mask[cid] = 0`. -/
theorem stepSystem_quantumTick_epoch (sys : BioSystem) (mask : BitVec 4)
    (clkCounts : Vec4 (BitVec 30)) (cid : CoreId) :
    (stepSystem sys (.quantumTick mask clkCounts)).1.quantumEpoch.get cid =
      sys.quantumEpoch.get cid + if mask.getLsbD cid.val then 1 else 0 := by
  have hrel : ∀ (s : BioSystem) (j : CoreId),
      (releaseQuantumCore s mask clkCounts j).quantumEpoch.get cid =
        if j = cid then s.quantumEpoch.get cid + if mask.getLsbD j.val then 1 else 0
        else s.quantumEpoch.get cid := by
    intro s j
    unfold releaseQuantumCore
    cases hm : mask.getLsbD j.val
    · simp only [Bool.not_false, ↓reduceIte]
      split <;> rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hji : j = cid
      · subst hji
        cases he : s.coreEnabled.get j
        · simp [Vec4.get_set_same]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split <;> simp [Vec4.get_set_same]
      · cases he : s.coreEnabled.get j
        · simp [hji, Vec4.get_set_of_ne _ hji]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split <;> simp [Vec4.get_set_of_ne _ hji]
  unfold stepSystem; dsimp only
  rw [hrel, hrel, hrel, hrel]
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp
  | _ + 4, hn => omega

/-- Alias matching module header: `quantumTick` increments `quantumEpoch cid` by 1 when
`mask[cid] = 1`. -/
theorem stepSystem_quantumTick_increments_epoch (sys : BioSystem) (mask : BitVec 4)
    (clkCounts : Vec4 (BitVec 30)) (cid : CoreId)
    (hbit : mask.getLsbD cid.val = true) :
    (stepSystem sys (.quantumTick mask clkCounts)).1.quantumEpoch.get cid =
      sys.quantumEpoch.get cid + 1 := by
  rw [stepSystem_quantumTick_epoch, hbit]; rfl

/-- Single-core `quantumTick` (`mask = 1#4 <<< cid.val`) updates only core `cid` (after latching
snapped GPIO), leaving the other three cores untouched. -/
theorem stepSystem_quantumTick_single (sys : BioSystem) (cid : CoreId)
    (clkCounts : Vec4 (BitVec 30)) :
    let mask : BitVec 4 := 1#4 <<< cid.val
    let sys0 : BioSystem := { sys with shared :=
      { sys.shared with gpio := updateGpioSnap sys.shared.gpio mask } }
    stepSystem sys (.quantumTick mask clkCounts) =
      (releaseQuantumCore sys0 mask clkCounts cid, none) := by
  dsimp only [stepSystem]
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    have h1 : ((1#4 <<< 0 : BitVec 4).getLsbD 1) = false := rfl
    have h2 : ((1#4 <<< 0 : BitVec 4).getLsbD 2) = false := rfl
    have h3 : ((1#4 <<< 0 : BitVec 4).getLsbD 3) = false := rfl
    simp only [releaseQuantumCore, h1, h2, h3, Bool.not_false, ↓reduceIte]
  | 1, _ =>
    have h0 : ((1#4 <<< 1 : BitVec 4).getLsbD 0) = false := rfl
    have h2 : ((1#4 <<< 1 : BitVec 4).getLsbD 2) = false := rfl
    have h3 : ((1#4 <<< 1 : BitVec 4).getLsbD 3) = false := rfl
    simp only [releaseQuantumCore, h0, h2, h3, Bool.not_false, ↓reduceIte]
  | 2, _ =>
    have h0 : ((1#4 <<< 2 : BitVec 4).getLsbD 0) = false := rfl
    have h1 : ((1#4 <<< 2 : BitVec 4).getLsbD 1) = false := rfl
    have h3 : ((1#4 <<< 2 : BitVec 4).getLsbD 3) = false := rfl
    simp only [releaseQuantumCore, h0, h1, h3, Bool.not_false, ↓reduceIte]
  | 3, _ =>
    have h0 : ((1#4 <<< 3 : BitVec 4).getLsbD 0) = false := rfl
    have h1 : ((1#4 <<< 3 : BitVec 4).getLsbD 1) = false := rfl
    have h2 : ((1#4 <<< 3 : BitVec 4).getLsbD 2) = false := rfl
    simp only [releaseQuantumCore, h0, h1, h2, Bool.not_false, ↓reduceIte]
  | _ + 4, hn => omega

/-- **Quantum Release Theorem (`stepSystem_quantumTick_releases_waitQuantum`):**
A single-core `BioEvent.quantumTick (1#4 <<< cid.val)` releases an enabled core `cid` parked on
`mv x20, x0` (`wait_quantum()`), advancing `pc` by `d.size` and incrementing `quantumEpoch cid`. -/
theorem stepSystem_quantumTick_releases_waitQuantum (sys : BioSystem) (cid : CoreId)
    (clkCounts : Vec4 (BitVec 30)) {d : DecodedBioInstr}
    (hen : sys.coreEnabled.get cid = true)
    (hnt : (sys.cores.get cid).trapped = false)
    (hnp : (sys.cores.get cid).pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sys.shared ((sys.cores.get cid).pc &&& ~~~1#32))
                      (bioFetchWord32 cid sys.shared ((sys.cores.get cid).pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI .x20 .x0 (.int64 0)) :
    let mask : BitVec 4 := 1#4 <<< cid.val
    let sys' := (stepSystem sys (.quantumTick mask clkCounts)).1
    (sys'.cores.get cid).pc =
      (((sys.cores.get cid).pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 ∧
    sys'.quantumEpoch.get cid = sys.quantumEpoch.get cid + 1 := by
  have hbit : ((1#4 <<< cid.val : BitVec 4).getLsbD cid.val) = true := by
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp
    | _ + 4, hn => omega
  have hsing := stepSystem_quantumTick_single sys cid clkCounts
  dsimp only
  rw [hsing]; dsimp only
  let sh0 : BioSharedState :=
    { sys.shared with gpio := updateGpioSnap sys.shared.gpio (1#4 <<< cid.val) }
  have hdec0 : bioDecode (bioFetchHalf cid sh0 ((sys.cores.get cid).pc &&& ~~~1#32))
      (bioFetchWord32 cid sh0 ((sys.cores.get cid).pc &&& ~~~1#32)) = some d := hdec
  have hstep0 : stepCore cid (sys.cores.get cid) sh0 { quantum := false, clkCount := 0#30 } =
      (sys.cores.get cid, sh0, .blocked .quantum) := by
    rw [stepCore_eq_clean_of_wellFormed cid _ _ _ hnt hnp hdec0 hwf, hop]
    exact stepCoreCleanOp_waitQuantum_block cid _ _ _ d.size rfl
  have hwait : isWaitingQuantum cid (sys.cores.get cid) sh0 = true := by
    unfold isWaitingQuantum; rw [hstep0]
  have hstep1 : stepCore cid (sys.cores.get cid) sh0
      { quantum := true, clkCount := clkCounts.get cid } =
      ({ sys.cores.get cid with
          pc := (((sys.cores.get cid).pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
       sh0, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid _ _ _ hnt hnp hdec0 hwf, hop]
    exact stepCoreCleanOp_waitQuantum_release cid _ _ _ d.size rfl
  dsimp only [sh0] at hwait hstep1
  unfold releaseQuantumCore
  simp only [hbit, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hen, hwait, hstep1,
    Vec4.get_set_same, and_self]

/-! ## 6. Architectural & RTL Errata Kernel Witnesses (`rfl` / `decide`) -/

/-- **E8 Witness:** `BioFifo` buffers exactly 9 words (`writable = true` for `0..8`,
`writable = false` at `9`, 10th push dropped). -/
theorem fifo_capacity_nine_witness :
    let f0 : BioFifo := {}
    let f9 := (List.range 9).foldl (fun f i => f.push (BitVec.ofNat 32 i)) f0
    f9.level = 9#4 ∧ f9.writable = false ∧ f9.push 0xDEAD#32 = f9 :=
  ⟨rfl, rfl, rfl⟩

/-- **E8 Witness:** `HostAction.setCoreCtrl` with `restart[k] = 1` resets both core `k`
(`pc = 0, x2 = 0xFFF, gpioMask = 0xFFFF_FFFF, eventMask = 0`) AND clears FIFO `k`. -/
theorem restart_clears_fifo_witness :
    let s1 := applyHostAction BioSystem.init (.pushFifo 0 0xCAFE#32)
    let s2 := applyHostAction s1 (.setCoreCtrl 0b0001#4 0b0001#4)
    (s2.shared.fifos.get 0).readable = false ∧
    (s2.cores.get 0).pc = 0#32 ∧
    (s2.cores.get 0).regs.X2 = bioStackAddr ∧
    (s2.cores.get 0).gpioMask = bioGpioMaskReset :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **E7 Witness:** `x23` clears bits on `0` (`clear-on-0`), whereas `x25` clears direction
bits on `1` (`clear-on-1`). -/
theorem x23_clear_on_zero_vs_x25_clear_on_one :
    let c : BioCoreState := { gpioMask := 0x0000_00FF#32 }
    let sh : BioSharedState := { gpio := { out := 0x0000_00FF#32, dir := 0x0000_00FF#32 } }
    let (_, shOut) := applyDeviceWrite c sh .x23 0x0000_00F0#32
    let (_, shDir) := applyDeviceWrite c sh .x25 0x0000_000F#32
    shOut.gpio.out = 0x0000_00F0#32 ∧ shDir.gpio.dir = 0x0000_00F0#32 :=
  ⟨rfl, rfl⟩

/-- **E7 Witness:** Reading `x30` with `eventMask = 0` is non-blocking even when
`aggregatedEvents = 0`, returning `0#32` immediately. -/
theorem x30_nonblocking_when_eventMask_zero :
    let c : BioCoreState := { eventMask := 0#32 }
    let sh : BioSharedState := {}
    let (c', _, st) := stepCoreCleanOp 0 c sh {} (.ADDI .a0 .x30 (.int64 0)) 4
    st = .stepped ∧ c'.regs.X10 = 0#32 ∧ c'.pc = 4#32 :=
  ⟨rfl, rfl, rfl⟩

/-- **E1a Fix Witness:** `LUI x20, 0x000a8` (whose phantom `word[19:15] = 21` = GPIO pins)
is errata-free (`bioWellFormedInstr = true`) and does NOT spuriously latch `PendingWb`, so
`isWaitingQuantum` returns `true` cleanly. -/
theorem erratum_E1a_lui_phantom_x21_no_pendingWb :
    let w : BitVec 32 := encU 0x000A8#20 (Reg.toBitVec5 .x20) opLui
    match bioDecode (w.extractLsb' 0 16) w with
    | some d =>
      d.raddr1 = .x21 ∧ bioWellFormedInstr d = true ∧ hasSideEffectOrVolatileRead d = false
    | none => False :=
  ⟨rfl, rfl, rfl⟩

/-- **E2 Witness:** Compressed `c.slli a0, 20` triggers `bioQuantaRd = true` (missed by
`bio-sim/sw/bio_errata_check.py`) and is rejected by `bioRefinableInstr`. -/
theorem erratum_E2_compressed_slli20_witness :
    let hw := cSlli .a0 20#5
    match bioDecode hw (0#16 ++ hw) with
    | some d =>
      bioQuantaRd d = true ∧ bioRefinableInstr d = false ∧ bioWellFormedInstr d = false
    | none => False :=
  ⟨rfl, rfl, rfl⟩

/-- **E3 Witness:** `addi a0, x16, 16` has `raddr1 = raddr2 = x16` with `ren2 = false`, so
`bioFifoRdMask = 0#4` (suppressing the FIFO pop and turning it into a non-blocking peek!). -/
theorem erratum_E3_clobber_witness :
    let w : BitVec 32 := encI 16#12 (Reg.toBitVec5 .x16) 0#3 (Reg.toBitVec5 .a0) opImm
    match bioDecode (w.extractLsb' 0 16) w with
    | some d =>
      bioFifoRdMask d = 0#4 ∧ bioRefinableInstr d = true ∧ bioWellFormedInstr d = false
    | none => False :=
  ⟨rfl, rfl, rfl⟩

/-- **E9.2b Witness:** `add a0, x16, x30` combines a FIFO read with an `x30` event wait and
is rejected by Tier-1 `bioRefinableInstr` (because `select_rd` is ungated by `~stall[j]`). -/
theorem erratum_E9_2b_fifo_and_event_rejected :
    let w : BitVec 32 := encR 0#7 (Reg.toBitVec5 .x30) (Reg.toBitVec5 .x16) 0#3
      (Reg.toBitVec5 .a0) opReg
    match bioDecode (w.extractLsb' 0 16) w with
    | some d => bioRefinableInstr d = false ∧ bioWellFormedInstr d = false
    | none => False :=
  ⟨rfl, rfl⟩

/-- **P1 Snap-Continuity Witness:** Enabling `snapOut` via `HostAction.configGpio` preserves
the current `gpio.out` on `padOut` instead of reverting to stale `0`. -/
theorem gpio_snapOut_enable_preserves_padOut :
    let (_, sh1) := applyDeviceWrite ({} : BioCoreState) ({} : BioSharedState) .x22 0x0000_0005#32
    let s1 : BioSystem := { BioSystem.init with shared := sh1 }
    let s2 := applyHostAction s1 (.configGpio 0#32 0#32 0#32 true 0 false 0)
    s2.shared.gpio.padOut = 0x0000_0005#32 :=
  rfl

/-- **P1-7 Fix (`isWaitingQuantum_of_blockedWriteback_quantum`):**
Any core whose non-quantum `stepCore` returns `.blockedWriteback .quantum` (for a volatile or
side-effecting read targeting `rd = .x20`, such as `mv x20, x16` or `lw x20, 0(a0)`) satisfies
`isWaitingQuantum = true`. -/
theorem isWaitingQuantum_of_blockedWriteback_quantum (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState)
    (hbw : (stepCore cid core shared { quantum := false }).2.2 = .blockedWriteback .quantum) :
    isWaitingQuantum cid core shared = true := by
  unfold isWaitingQuantum; rw [hbw]

/-- **P1-7 Universal Release (`releaseQuantumCore_blockedWb_quantum`):**
When an enabled core `cid` has `mask[cid] = 1` and its non-quantum step returns
`.blockedWriteback .quantum`, `releaseQuantumCore` steps `cid` with `quantum = true` and
advances `quantumEpoch` (never silently dropping the quantum tick). -/
theorem releaseQuantumCore_blockedWb_quantum (sys : BioSystem)
    (mask : BitVec 4) (clkCounts : Vec4 (BitVec 30)) (cid : CoreId)
    (hm : mask.getLsbD cid.val = true)
    (hen : sys.coreEnabled.get cid = true)
    (hbw : (stepCore cid (sys.cores.get cid) sys.shared { quantum := false }).2.2 =
      .blockedWriteback .quantum) :
    let res := stepCore cid (sys.cores.get cid) sys.shared
      { quantum := true, clkCount := clkCounts.get cid }
    let sys' := releaseQuantumCore sys mask clkCounts cid
    sys'.cores.get cid = res.1 ∧ sys'.shared = res.2.1 ∧
    sys'.quantumEpoch.get cid = sys.quantumEpoch.get cid + 1 := by
  unfold releaseQuantumCore
  simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hen,
    isWaitingQuantum_of_blockedWriteback_quantum cid _ _ hbw, Vec4.get_set_same]
  exact ⟨trivial, trivial, trivial⟩

/-- **P2-10 (`BioFifo.clear` `storage_dat1` retention):**
Pushing `v` into an empty FIFO and then clearing it retains `v` in `lastRead` (`peek = v`),
matching `regfifo.v:91-97,122` once `v` falls through to output register `storage_dat1`. -/
theorem fifo_push_empty_clear_retains_lastRead (v lr : BitVec 32) :
    let f := (({ entries := [], lastRead := lr } : BioFifo).push v).clear
    f.entries = [] ∧ f.readable = false ∧ f.lastRead = v ∧ f.peek = v :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **P2-11 / E5 Witness:** `mul a0, x30, a1` reads blocking event register `x30` across the
4-cycle `ld_rs1` multiply window and is rejected by Tier-1 `bioRefinableInstr`. -/
theorem erratum_E5_mul_x30_rejected :
    let w : BitVec 32 := encR 1#7 (Reg.toBitVec5 .a1) (Reg.toBitVec5 .x30) 0#3
      (Reg.toBitVec5 .a0) opReg
    match bioDecode (w.extractLsb' 0 16) w with
    | some d => bioRefinableInstr d = false ∧ bioWellFormedInstr d = false
    | none => False :=
  ⟨rfl, rfl⟩

/-! ## 7. Axiom Hygiene Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.releaseQuantumCore_blockedWb_quantum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms releaseQuantumCore_blockedWb_quantum

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.stepCore_deterministic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepCore_deterministic

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.stepCore_blocked_no_state_change'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepCore_blocked_no_state_change

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.stepCore_blockedWriteback_frame'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepCore_blockedWriteback_frame

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.stepCore_eq_clean_of_wellFormed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepCore_eq_clean_of_wellFormed

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.applyDeviceWrite_x22_frame'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms applyDeviceWrite_x22_frame

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.routeAddr_filtered_mem_gutter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms routeAddr_filtered_mem_gutter

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.filterRangeMatches_maxPage_false'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms filterRangeMatches_maxPage_false

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.stepSystem_coreStep_blocks_waitQuantum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepSystem_coreStep_blocks_waitQuantum

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
