/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.AmbaBus
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.DaricOssBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesPath1

/-!
# Universal (`∀`) Open-Source BIO-Sim Bus Refinement Against Unmodified `AmbaBus.lean` (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesAmbaBus`)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero
CEC/AIG/SAT/solver imports), proving genuine **universal (`∀`, `Impl ⊆ Spec`)** refinement
against **UNMODIFIED `AmbaBus.lean`** (`AmbaBusState`, `AmbaBusStep`, `AmbaBusTauSteps`,
`CanCommit`, `CommitOpSem`, `LoadBioSem`, `Bao1xBusAssumptions`) and **`FiveCoreSpec.lean`**
(`SyncMmioEventsToBus`, `FiveCoreSteps`):

1. **Path 1 (`4,892`-FF `qOssPxbar2x15Full` + `9 × 2,842`-FF `qBioChannel`):**
   - `ossBioBus_path1_write_refines_ambaBus` (`∀ w pxInputs insPre insPost ...`): for EVERY wait
     count `w : Nat`, EVERY `A3 SoleBioHost` `pxbar` schedule (arbitrary responses on all 14 other
     ports), EVERY idle `qBioChannel` (`cmd.read ∈ {0, 1}`), and EVERY legal asynchronous two-clock
     schedule `(insPre, insPost)` (`BioChanCleanWriteSched`), proves 1:1 routing, zero crosstalk,
     exact single `p_clk`-edge APB write ACCESS `(1#1, off, data)`, zero early `BVALID` (discharging
     M7 under `DbusAxi.haltWhen` + `adapter0`), simulating `AmbaBusStep.store` + `commitOp`.
   - `ossBioBus_path1_read_refines_ambaBus` (`∀ w pxInputs insPre insPost ...`): universal dual for
     aligned 32-bit reads across all 7 valid `BioReadKind` arms, simulating `AmbaBusStep.load`.
   - `ossBioBus_path1_trace_refines_ambaBus` (`∀` multi-transaction `OssBioBusPath1HwTrace`): lifts
     EVERY sequence of legal Path 1 hardware transactions (each with its own arbitrary `w_k`,
     arbitrary non-target responses, arbitrary `PaddedPrefix` clock ratio) into `AmbaBusOpTrace` on
     unmodified `AmbaBus.lean`, discharging `Bao1xBusAssumptions.daricFabricFaithful` (`A2`) while
     transparently citing M1–M9 (`allOssBusQuirks`).
2. **Path 2 (`91`-FF `qOssAhbToAhbSync` + `56`-FF `qOssAhbToApbBioMux`):**
   - `daricOssBridge_path2_write_refines_ambaBus` & `daricOssBridge_path2_read_refines_ambaBus`
     (`∀`): universally simulates `AmbaBusStep.{store,commitOp,load}` across all 9 BIO ports
     (`apbper[4..12]`, arbitrary other 15 APB slave responses, zero M1–M6 quirks), discharging `A2`.
3. **Synthesized Gate-Level Netlist Transfer Seam (`∀`):**
   - `OssBusNetlistStepEquiv`, `ossBusNetlist_path1_refines_ambaBus`,
     `ossBusNetlist_path2_refines_ambaBus`: transfers universal Path 1 & Path 2 `AmbaBus`
     refinement directly onto arbitrary verified gate-level netlist steppers (`4,892`-FF `pxbar`,
     `2,607`-FF Yosys-projected or `2,842`-FF `oss_bio_chan`, `56`-FF `oss_ahb_to_apb_bio_mux`,
     `91`-FF `oss_ahb_to_ahb_sync`).
4. **Zero-Hypothesis Constructive Non-Vacuity Witness (`ossBus_refines_ambaBus_nonvacuous`):**
   - Constructively instantiates BOTH Path 1 and Path 2 netlist transfer seams and the universal
     Path 1 multi-op trace across concrete BIO transactions (`SFR_CTRL`, `IMEM0[0]`,
     `SFR_EVENT_STATUS`, `SFR_RXF0`) exercising BOTH `w = 0` AND `w > 0` (`w = 2, 3, 5`) AND
     multi-ratio padded `(sys_clk, p_clk)` schedules.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel

public section

/-! ## 1. Unmodified `AmbaBus.lean` Single-Op & `FiveCoreSpec` Simulation Lemmas -/

/-- Exact BIO APB slave readback specification matching all 7 valid `BioReadKind` arms of
unmodified `AmbaBus.LoadBioSem` (`.sfrCtrl`, `.cfginfo`, `.eventStatus`, `.flevel`, `.rxf fid`
posting `.fifoPop`, `.imem cid word` refreshing `imemLatch`, `.zeroReg`, plus `.invalid`). -/
@[expose] def BioApbReadSpec (b : AmbaBusState) (bio : BioSystem) (addr prdata : BitVec 32)
    (b' : AmbaBusState) : Prop :=
  match decodeBioRead addr with
  | .sfrCtrl => prdata = b.pclkCtrlEn.zeroExtend 32 ∧ b' = b
  | .cfginfo => prdata = SfrBank.cfginfoConstBv ∧ b' = b
  | .eventStatus => prdata = b.pclkSnap.eventStatus ∧ b' = b
  | .flevel => prdata = b.pclkSnap.flevel.zeroExtend 32 ∧ b' = b
  | .rxf fid =>
      b' = { b with wq := b.wq ++ [(b.next, .fifoPop fid)], next := b.next + 1 } ∧
      ((bio.shared.fifos.get fid).readable = true ∧ !hasPendingPop b.wq fid →
        prdata = b.pclkSnap.fdout fid)
  | .imem cid word =>
      if bio.coreEnabled.get cid = false then
        let fresh := (bio.shared.imems.get cid).readWord word
        (prdata = fresh ∨ prdata = b.imemLatch) ∧ b' = { b with imemLatch := fresh }
      else
        ∃ l', b' = { b with imemLatch := l' }
  | .zeroReg => prdata = 0#32 ∧ b' = b
  | .invalid => b' = b

/-- Bus state immediately after `AmbaBusStep.store` posts `bw` and updates `pclkCtrlEn`. -/
@[expose] def postWriteBusState (b : AmbaBusState) (bw : BusWrite) : AmbaBusState :=
  { b with wq := b.wq ++ [(b.next, .write bw)], next := b.next + 1,
           pclkCtrlEn := nextPclkCtrlEn b.pclkCtrlEn bw }

/-- Deterministic canonical commit effect satisfying `AmbaBus.CommitOpSem` for any aligned
full-strobe BIO write (total constructive witness proving zero vacuity across all arms). -/
@[expose] def canonicalCommitWrite (b : AmbaBusState) (bio : BioSystem) (w : BusWrite) :
    BioSystem × BitVec 32 × BitVec 4 :=
  if b.cfgTainted = true then
    (bio, b.imemLatch, b.restartActive)
  else if w.addr &&& 3#32 = 0#32 ∧ w.strb = 0xF#4 then
    match decodeBioWriteAddr w.addr w.data with
    | some (.setCoreCtrl en rst) =>
      if b.restartActive = 0#4 ∧ (rst &&& ~~~en) = 0#4 then
        (applyHostAction bio (.setCoreCtrl en 0#4), b.imemLatch, rst)
      else (bio, b.imemLatch, b.restartActive)
    | some (.pushFifo fid v) =>
      if b.restartActive.getLsbD fid.val = false ∧
          (bio.shared.fifos.get fid).writable = true ∧
          b.wq.countP (isWriteToFifoId fid) ≤ 1 then
        (applyHostAction bio (.pushFifo fid v), b.imemLatch, b.restartActive)
      else (bio, b.imemLatch, b.restartActive)
    | some (.writeImem cid word d) =>
      if b.wq.countP (isWriteToImemPort cid) ≤ 1 then
        (applyHostAction bio (.writeImem cid word d), b.imemLatch, b.restartActive)
      else (bio, b.imemLatch, b.restartActive)
    | some (.clearFifos mask) =>
      if b.restartActive = 0#4 then
        (applyHostAction bio (.clearFifos mask), b.imemLatch, b.restartActive)
      else (bio, b.imemLatch, b.restartActive)
    | some (.setEvents mask) =>
      (applyHostAction bio (.setEvents mask), b.imemLatch, b.restartActive)
    | some (.clearEvents mask) =>
      (applyHostAction bio (.clearEvents mask), b.imemLatch, b.restartActive)
    | _ => (bio, b.imemLatch, b.restartActive)
  else (bio, b.imemLatch, b.restartActive)

private theorem eraseIdx_append_singleton {α : Type} (l : List α) (x : α) :
    (l ++ [x]).eraseIdx l.length = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp only [List.cons_append, List.length_cons, List.eraseIdx_cons_succ, ih]

theorem canonicalCommitWrite_sem (b : AmbaBusState) (bio : BioSystem) (w : BusWrite) :
    let r := canonicalCommitWrite b bio w
    CommitOpSem b bio (.write w) r.1 r.2.1 r.2.2 := by
  unfold canonicalCommitWrite CommitOpSem
  by_cases hT : b.cfgTainted = true
  · simp [hT]
  · simp only [hT]
    by_cases hAl : w.addr &&& 3#32 = 0#32 ∧ w.strb = 0xF#4
    · simp only [hAl, and_self, ↓reduceIte]
      cases hD : decodeBioWriteAddr w.addr w.data with
      | none => trivial
      | some act =>
        cases act with
        | setCoreCtrl en rst =>
          by_cases hc : b.restartActive = 0#4 ∧ (rst &&& ~~~en) = 0#4 <;> simp [hc]
        | pushFifo fid v =>
          by_cases h1 : b.restartActive.getLsbD fid.val = false <;>
            by_cases h2 : (bio.shared.fifos.get fid).writable = true <;>
            by_cases h3 : b.wq.countP (isWriteToFifoId fid) ≤ 1 <;> simp_all
        | writeImem cid word d =>
          by_cases h1 : b.wq.countP (isWriteToImemPort cid) ≤ 1 <;> simp [h1]
        | clearFifos mask =>
          by_cases hc : b.restartActive = 0#4 <;> simp [hc]
        | setEvents mask => simp
        | clearEvents mask => simp
        | _ => trivial
    · simp [hAl]

/-- **Unmodified `AmbaBus.lean` Store + Commit Simulation:**
Any aligned full-strobe BIO write `(addr, data)` without a conflicting older entry in `b.wq`
simulates `AmbaBusStep.store` followed immediately by `AmbaBusStep.commitOp` (`CanCommit`
satisfied, `b2.wq = b.wq`, `b2.pclkCtrlEn = nextPclkCtrlEn b.pclkCtrlEn w`). -/
theorem ambaBus_store_commit_aligned (b : AmbaBusState) (bio : BioSystem)
    (addr data : BitVec 32) (hBio : IsBioM0Addr addr) (hAl : (addr &&& 3#32) = 0#32)
    (hNoPrior : ∀ e ∈ b.wq, !(e.2.sameKey (.write { addr := addr, data := data, strb := 0xF#4 })))
    (bio' : BioSystem) (imemLatch' : BitVec 32) (restartActive' : BitVec 4)
    (hSem :
      let w : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
      CommitOpSem (postWriteBusState b w) bio (.write w) bio' imemLatch' restartActive') :
    let w : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
    let b1 := postWriteBusState b w
    let b2 : AmbaBusState :=
      { b1 with wq := b.wq, imemLatch := imemLatch', restartActive := restartActive',
                cfgTainted := b1.cfgTainted || !isModeledBusOp (.write w) }
    AmbaBusStep (b, bio) (.store w) (b1, bio) ∧
    AmbaBusStep (b1, bio) .tau (b2, bio') ∧
    AmbaBusTauSteps (b1, bio) (b2, bio') := by
  intro w b1 b2
  have hNoTaint : storeTaintsCfg w = false := storeTaintsCfg_aligned_full hAl
  have hStore : AmbaBusStep (b, bio) (.store w) (b1, bio) := by
    have h := AmbaBusStep.store b bio w (nextPclkCtrlEn b.pclkCtrlEn w) hBio
      (Or.inr (nextPclkCtrlEn_rel b.pclkCtrlEn w))
    simpa [b1, postWriteBusState, hNoTaint] using h
  have hIdxLt : b.wq.length < b1.wq.length := by simp [b1, postWriteBusState]
  let idx : Fin b1.wq.length := ⟨b.wq.length, hIdxLt⟩
  have hEntry : (b1.wq[idx]).2 = .write w := by
    change ((b.wq ++ [(b.next, .write w)])[b.wq.length]'(by simp)).2 = .write w
    rw [List.getElem_append_right (Nat.le_refl _)]; simp
  have hCan : CanCommit b1.wq idx := by
    intro j hj
    have hjLt : j.val < b.wq.length := hj
    have hGetJ : b1.wq[j] = b.wq[j.val]'hjLt := by
      change (b.wq ++ [(b.next, .write w)])[j.val]'(by simp; omega) = _
      exact List.getElem_append_left hjLt
    rw [hEntry, hGetJ]
    exact hNoPrior _ (List.getElem_mem hjLt)
  have hSem' : CommitOpSem b1 bio (b1.wq[idx]).2 bio' imemLatch' restartActive' := by
    rw [hEntry]; exact hSem
  have hErase : b1.wq.eraseIdx idx.val = b.wq := eraseIdx_append_singleton b.wq _
  have hCommit : AmbaBusStep (b1, bio) .tau (b2, bio') := by
    have h := AmbaBusStep.commitOp b1 bio bio' idx imemLatch' restartActive' hCan hSem'
    rw [hErase, hEntry] at h
    exact h
  exact ⟨hStore, hCommit, .step hCommit (.refl _)⟩

/-- **Unmodified `AmbaBus.lean` Aligned Load Simulation (All 7 `BioReadKind` Arms):**
Any aligned 32-bit BIO read satisfying `BioApbReadSpec b bio addr prdata b'` simulates
`AmbaBusStep.load (b, bio) (.load addr 32 prdata true) (b', bio)`. -/
theorem ambaBus_load_of_bioApbReadSpec (b b' : AmbaBusState) (bio : BioSystem)
    (addr prdata : BitVec 32) (hBio : IsBioM0Addr addr) (hAl : (addr &&& 3#32) = 0#32)
    (hSpec : BioApbReadSpec b bio addr prdata b') :
    AmbaBusStep (b, bio) (.load addr 32 prdata true) (b', bio) := by
  refine AmbaBusStep.load b b' bio bio addr 32 prdata true hBio ?_
  unfold LoadBioSem; unfold BioApbReadSpec at hSpec
  by_cases hT : b.cfgTainted = true
  · simp only [hT, ↓reduceIte]
    cases hD : decodeBioRead addr with
    | sfrCtrl | cfginfo | eventStatus | flevel | zeroReg =>
      simp only [hD] at hSpec; rw [hSpec.2]; exact hT
    | rxf fid =>
      simp only [hD] at hSpec; rw [hSpec.1]; exact hT
    | imem cid word =>
      simp only [hD] at hSpec
      by_cases hDis : bio.coreEnabled.get cid = false
      · simp only [hDis, ↓reduceIte] at hSpec; rw [hSpec.2]; exact hT
      · simp only [hDis] at hSpec
        rcases hSpec with ⟨_, hb'⟩; rw [hb']; exact hT
    | invalid =>
      simp only [hD] at hSpec; rw [hSpec]; exact hT
  · simp only [hT, ↓reduceIte, hAl, and_self]
    cases hD : decodeBioRead addr <;> simp_all

/-- Every `BioApbReadSpec` read preserves write-queue drainedness (never adds a `.write` entry). -/
theorem bioApbReadSpec_preserves_noPendWr {b b' : AmbaBusState} {bio : BioSystem}
    {addr prdata : BitVec 32} (hSpec : BioApbReadSpec b bio addr prdata b')
    (hNoWr : ∀ e ∈ b.wq, ∀ w, e.2 ≠ .write w) :
    ∀ e ∈ b'.wq, ∀ w, e.2 ≠ .write w := by
  unfold BioApbReadSpec at hSpec
  cases hD : decodeBioRead addr with
  | sfrCtrl => simp only [hD] at hSpec; rw [hSpec.2]; exact hNoWr
  | cfginfo => simp only [hD] at hSpec; rw [hSpec.2]; exact hNoWr
  | eventStatus => simp only [hD] at hSpec; rw [hSpec.2]; exact hNoWr
  | flevel => simp only [hD] at hSpec; rw [hSpec.2]; exact hNoWr
  | rxf fid =>
    simp only [hD] at hSpec; rw [hSpec.1]; intro e he w
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with hOld | rfl
    · exact hNoWr e hOld w
    · intro hEq; cases hEq
  | imem cid word =>
    simp only [hD] at hSpec
    by_cases hDis : bio.coreEnabled.get cid = false
    · simp only [hDis, ↓reduceIte] at hSpec; rw [hSpec.2]; exact hNoWr
    · simp only [hDis] at hSpec
      rcases hSpec with ⟨_, hb'⟩; rw [hb']; exact hNoWr
  | zeroReg => simp only [hD] at hSpec; rw [hSpec.2]; exact hNoWr
  | invalid => simp only [hD] at hSpec; rw [hSpec]; exact hNoWr

/-- Totality of `BioApbReadSpec`: every `(b, bio, addr)` has a valid readback `(prdata, b')`. -/
theorem bioApbReadSpec_total (b : AmbaBusState) (bio : BioSystem) (addr : BitVec 32) :
    ∃ prdata b', BioApbReadSpec b bio addr prdata b' := by
  unfold BioApbReadSpec
  cases decodeBioRead addr with
  | sfrCtrl => exact ⟨b.pclkCtrlEn.zeroExtend 32, b, rfl, rfl⟩
  | cfginfo => exact ⟨SfrBank.cfginfoConstBv, b, rfl, rfl⟩
  | eventStatus => exact ⟨b.pclkSnap.eventStatus, b, rfl, rfl⟩
  | flevel => exact ⟨b.pclkSnap.flevel.zeroExtend 32, b, rfl, rfl⟩
  | rxf fid => exact ⟨b.pclkSnap.fdout fid,
      { b with wq := b.wq ++ [(b.next, .fifoPop fid)], next := b.next + 1 }, rfl, fun _ => rfl⟩
  | imem cid word =>
    by_cases hDis : bio.coreEnabled.get cid = false
    · refine ⟨(bio.shared.imems.get cid).readWord word,
        { b with imemLatch := (bio.shared.imems.get cid).readWord word }, ?_⟩
      simp [hDis]
    · refine ⟨0#32, { b with imemLatch := b.imemLatch }, ?_⟩
      simp only [hDis]; exact ⟨b.imemLatch, rfl⟩
  | zeroReg => exact ⟨0#32, b, rfl, rfl⟩
  | invalid => exact ⟨0#32, b, rfl⟩

/-- Lift any `AmbaBusStep.commitOp` directly into `FiveCoreSteps`. -/
theorem fiveCoreSteps_of_ambaBusCommit {env : MmioEnv 32} {vex : MmioState 32}
    {b1 b2 : AmbaBusState} {bio1 bio2 : BioSystem}
    (hTau : AmbaBusStep (b1, bio1) .tau (b2, bio2)) :
    FiveCoreSteps env (vex, b1, bio1) (vex, b2, bio2) :=
  fiveCoreSteps_of_busTauSteps (.step hTau (.refl _))

/-- Lift an aligned 32-bit `AmbaBusStep.store` into `FiveCoreSpec.SyncMmioEventsToBus`. -/
theorem fiveCoreSync_of_ambaBusStore {b b1 : AmbaBusState} {bio : BioSystem}
    {addr data : BitVec 32} (hBio : IsBioM0Addr addr) (hAl : (addr &&& 3#32) = 0#32)
    (hSt : AmbaBusStep (b, bio) (.store { addr := addr, data := data, strb := 0xF#4 }) (b1, bio)) :
    SyncMmioEventsToBus [.write addr data 32] (b, bio) (b1, bio) := by
  have hStrb : strbOfBits addr 32 = 0xF#4 := by simp [strbOfBits, hAl]
  exact .bioWrite hBio (hStrb ▸ hSt) (.nil _)

/-- Lift an aligned 32-bit `AmbaBusStep.load` into `FiveCoreSpec.SyncMmioEventsToBus`. -/
theorem fiveCoreSync_of_ambaBusLoad {b b1 : AmbaBusState} {bio : BioSystem}
    {addr prdata : BitVec 32} (hBio : IsBioM0Addr addr)
    (hLd : AmbaBusStep (b, bio) (.load addr 32 prdata true) (b1, bio)) :
    SyncMmioEventsToBus [.read addr prdata 32] (b, bio) (b1, bio) :=
  .bioRead hBio hLd (.nil _)

/-! ## 2. Universal (`∀`, `Impl ⊆ Spec`) Path 1 Refinement → Unmodified `AmbaBus` -/

private theorem align_bit0_of_word_aligned {addr : BitVec 32} (hAl : (addr &&& 3#32) = 0#32) :
    addr.extractLsb' 0 1 = 0#1 := by
  apply BitVec.eq_of_toNat_eq
  have h := congrArg BitVec.toNat hAl
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h ⊢
  have hMod : addr.toNat &&& 3 = addr.toNat % 4 := by
    rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [show (3 : Nat) % 2 ^ 32 = 3 from rfl, hMod] at h
  omega

/-- **Universal (`∀`) Path 1 Write Refinement Against Unmodified `AmbaBus.lean` (`Impl ⊆ Spec`):**
For EVERY aligned full-strobe BIO write `(addr, data)` to `decodeBioPort addr = some (port, off)`,
EVERY wait count `w : Nat`, EVERY `A3 SoleBioHost` `pxbar` schedule `pxInputs` (arbitrary responses
on all 14 other master ports), EVERY idle `qBioChannel` state `ch0` (`cmd.read ∈ {0, 1}`), EVERY
legal asynchronous two-clock schedule `(insPre, insPost)` (`BioChanCleanWriteSched`), and EVERY
valid `AmbaBusState` / `BioSystem` / `CommitOpSem` outcome:
1. `4,892`-FF `qOssPxbar2x15Full` routes 1:1 to `bioPortPxbar15Slot port`, zero crosstalk on all
   14 other slots, strict `BVALID` ordering (`s0.b.valid = 0` for `t < 7 + w`).
2. `2,842`-FF `qBioChannel (bioPortBase24 port)` emits **EXACTLY ONE** `p_clk`-edge APB write
   ACCESS `(1#1, off, data)`, zero early `BVALID` on `insPre`, `BVALID = 1, BRESP = 0` in `insPost`,
   zero spurious APB ACCESS in `insPost`, returning to `BioChanIdleInv`.
3. Simulates **`AmbaBusStep.store` + `AmbaBusStep.commitOp`** on **UNMODIFIED `AmbaBus.lean`**
   (`CanCommit` satisfied, `pclkCtrlEn` updated before `BVALID`, discharging M7) AND
   `SyncMmioEventsToBus [.write addr data 32]` on `FiveCoreSpec`. -/
theorem ossBioBus_path1_write_refines_ambaBus
    (px0 : Pxbar2x15State) (hPxIdle : Pxbar2x15IdleInv px0)
    (addr data : BitVec 32) (port : BioPort) (off : BitVec 12) (w : Nat)
    (hDec : decodeBioPort addr = some (port, off)) (hAl : (addr &&& 3#32) = 0#32)
    (pxInputs : Nat → Pxbar2x15In)
    (hPxSched : PxbarCleanWriteSched addr data 0xF#4 0#2 port w pxInputs)
    (ch0 : BioChanState) (hChIdle : BioChanIdleInv ch0)
    (insPre insPost : List BioChanIn)
    (hChSched : BioChanCleanWriteSched ch0.a2a.cmd.read addr data 0xF#4 insPre insPost)
    (b : AmbaBusState) (bio : BioSystem)
    (hNoPrior : ∀ e ∈ b.wq, !(e.2.sameKey (.write { addr := addr, data := data, strb := 0xF#4 })))
    (bio' : BioSystem) (imemLatch' : BitVec 32) (restartActive' : BitVec 4)
    (hSem :
      let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
      CommitOpSem (postWriteBusState b bw) bio (.write bw) bio' imemLatch' restartActive') :
    let k := bioPortPxbar15Slot port
    let pxOut (t : Nat) :=
      Pxbar2x15Out.ofQ (qOssPxbar2x15Full.outAt px0.toQ (fun i => (pxInputs i).toQ) t)
    let pxNext :=
      Pxbar2x15State.ofQ (qOssPxbar2x15Full.stateAt px0.toQ (fun i => (pxInputs i).toQ) (8 + w))
    let rPre  := runBioChan (bioPortBase24 port) ch0 insPre
    let rPost := runBioChan (bioPortBase24 port) rPre.1 insPost
    let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
    let b1 := postWriteBusState b bw
    let b2 : AmbaBusState :=
      { b1 with wq := b.wq, imemLatch := imemLatch', restartActive := restartActive',
                cfgTainted := b1.cfgTainted || !isModeledBusOp (.write bw) }
    -- 1. `4,892`-FF `pxbar` 1:1 routing, zero crosstalk, strict BVALID ordering & idle return
    ((pxOut 4).m.getD axilReqNPZero k.toNat).aw = { addr := addr, valid := 1#1 } ∧
    ((pxOut 5).m.getD axilReqNPZero k.toNat).w = { data := data, strb := 0xF#4, valid := 1#1 } ∧
    (∀ t, t ≤ 7 + w → ∀ j : Fin 15, j.val ≠ k.toNat →
      ((pxOut t).m.getD axilReqNPZero j.val).aw.valid = 0#1 ∧
      ((pxOut t).m.getD axilReqNPZero j.val).w.valid = 0#1 ∧
      ((pxOut t).m.getD axilReqNPZero j.val).bready = 0#1) ∧
    (∀ t, t < 7 + w → (pxOut t).s0.b.valid = 0#1) ∧
    (pxOut (7 + w)).s0.b = { resp := 0#2, valid := 1#1 } ∧
    Pxbar2x15IdleInv pxNext ∧
    -- 2. `2,842`-FF `qBioChannel` exact single APB ACCESS, zero early BVALID, return to idle
    apbPClkAccessEvents (insPre ++ insPost) (rPre.2 ++ rPost.2) = [(1#1, off, data)] ∧
    (∀ o ∈ rPre.2, o.s.b.valid = 0#1) ∧
    (∃ o ∈ rPost.2, o.s.b.valid = 1#1 ∧ o.s.b.resp = 0#2) ∧
    (∀ io ∈ insPost.zip rPost.2, isApbPClkAccess io = false) ∧
    BioChanIdleInv rPost.1 ∧
    -- 3. Unmodified `AmbaBus.lean` `store` + `commitOp` & `FiveCoreSpec` sync simulation
    AmbaBusStep (b, bio) (.store bw) (b1, bio) ∧
    AmbaBusStep (b1, bio) .tau (b2, bio') ∧
    SyncMmioEventsToBus [.write addr data 32] (b, bio) (b1, bio) := by
  have hBio : IsBioM0Addr addr := (decodeBioPort_isSome_iff addr).mp (by simp [hDec])
  have ⟨hRange, hOff⟩ := bioPort_ahb2ApbInRange addr port off hDec
  rcases hPxSched with ⟨hRst, hS1, hS0C0, hS0Idle, hRdQ, hMkAw, hMkW, hMkNoB, hMkB⟩
  have hPx := qOssPxbar2x15Full_bio_write_exact px0 hPxIdle addr data 0xF#4 0#2 port off w hDec
    pxInputs hRst hS1 hS0C0 hS0Idle hRdQ hMkAw hMkW hMkNoB hMkB
  have hCh := bioChannel_write_clean_apb (bioPortBase24 port) ch0 addr data 0xF#4 hChIdle hRange
    (align_bit0_of_word_aligned hAl) insPre insPost hChSched
  rw [hOff] at hCh
  have hBus := ambaBus_store_commit_aligned b bio addr data hBio hAl hNoPrior bio' imemLatch'
    restartActive' hSem
  exact ⟨hPx.2.2.1, hPx.2.2.2.1, hPx.2.2.2.2.2.2.1, hPx.2.2.2.2.2.2.2.1,
    hPx.2.2.2.2.2.2.2.2.2.1, hPx.2.2.2.2.2.2.2.2.2.2.2,
    hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2.1, hCh.2.2.2.2,
    hBus.1, hBus.2.1, fiveCoreSync_of_ambaBusStore hBio hAl hBus.1⟩

/-- **Universal (`∀`) Path 1 Read Refinement Against Unmodified `AmbaBus.lean` (`Impl ⊆ Spec`):**
For EVERY idle `4,892`-FF `qOssPxbar2x15Full` state `px0` (`Pxbar2x15IdleInv px0`), EVERY aligned
32-bit BIO read `addr` to `decodeBioPort addr = some (port, off)`, EVERY wait count `w : Nat`,
EVERY `A3 SoleBioHost` `pxbar` schedule `pxInputs`, EVERY idle `qBioChannel` state `ch0`, EVERY
legal asynchronous two-clock schedule `(insPre, insPost)` (`BioChanCleanReadSched`), and EVERY
`(b, b', bio, prdata)` satisfying `BioApbReadSpec`:
1. `4,892`-FF `qOssPxbar2x15Full` routes 1:1 to `bioPortPxbar15Slot port`, zero crosstalk on all
   14 other slots, strict `RVALID` ordering, returning `(prdata, OKAY)` on `p_axil` and returning
   to `Pxbar2x15IdleInv` at cycle `7 + w`.
2. `2,842`-FF `qBioChannel` emits **EXACTLY ONE** `p_clk`-edge APB read ACCESS `(0#1, off)`
   (despite M3), zero early `RVALID`, returns `(prdata, OKAY)` in `insPost`, returning to idle.
3. Simulates **`AmbaBusStep.load`** on **UNMODIFIED `AmbaBus.lean`** across all 7 valid
   `BioReadKind` arms AND `SyncMmioEventsToBus [.read addr prdata 32]` on `FiveCoreSpec`. -/
theorem ossBioBus_path1_read_refines_ambaBus
    (px0 : Pxbar2x15State) (hPxIdle : Pxbar2x15IdleInv px0)
    (addr prdata : BitVec 32) (port : BioPort) (off : BitVec 12) (w : Nat)
    (hDec : decodeBioPort addr = some (port, off)) (hAl : (addr &&& 3#32) = 0#32)
    (pxInputs : Nat → Pxbar2x15In)
    (hPxSched : PxbarCleanReadSched addr prdata 0#2 port w pxInputs)
    (ch0 : BioChanState) (hChIdle : BioChanIdleInv ch0)
    (insPre insPost : List BioChanIn)
    (hChSched : BioChanCleanReadSched ch0.a2a.cmd.read addr prdata insPre insPost)
    (b b' : AmbaBusState) (bio : BioSystem)
    (hReadSpec : BioApbReadSpec b bio addr prdata b') :
    let k := bioPortPxbar15Slot port
    let pxOut (t : Nat) :=
      Pxbar2x15Out.ofQ (qOssPxbar2x15Full.outAt px0.toQ (fun i => (pxInputs i).toQ) t)
    let pxNext :=
      Pxbar2x15State.ofQ (qOssPxbar2x15Full.stateAt px0.toQ (fun i => (pxInputs i).toQ) (7 + w))
    let rPre  := runBioChan (bioPortBase24 port) ch0 insPre
    let rPost := runBioChan (bioPortBase24 port) rPre.1 insPost
    -- 1. `4,892`-FF `pxbar` 1:1 routing, zero crosstalk, strict RVALID ordering & idle return
    ((pxOut 4).m.getD axilReqNPZero k.toNat).ar = { addr := addr, valid := 1#1 } ∧
    (∀ t, t ≤ 6 + w → ∀ j : Fin 15, j.val ≠ k.toNat →
      ((pxOut t).m.getD axilReqNPZero j.val).ar.valid = 0#1 ∧
      ((pxOut t).m.getD axilReqNPZero j.val).rready = 0#1) ∧
    (∀ t, t < 6 + w → (pxOut t).s0.r.valid = 0#1) ∧
    (pxOut (6 + w)).s0.r = { data := prdata, resp := 0#2, valid := 1#1 } ∧
    Pxbar2x15IdleInv pxNext ∧
    -- 2. `2,842`-FF `qBioChannel` exact single APB read ACCESS (despite M3), return to idle
    apbPClkAccessAddrEvents (insPre ++ insPost) (rPre.2 ++ rPost.2) = [(0#1, off)] ∧
    (∀ o ∈ rPre.2, o.s.r.valid = 0#1) ∧
    (∃ o ∈ rPost.2, o.s.r.valid = 1#1 ∧ o.s.r.data = prdata ∧ o.s.r.resp = 0#2) ∧
    (∀ io ∈ insPost.zip rPost.2, isApbPClkAccess io = false) ∧
    BioChanIdleInv rPost.1 ∧
    -- 3. Unmodified `AmbaBus.lean` `load` & `FiveCoreSpec` sync simulation
    AmbaBusStep (b, bio) (.load addr 32 prdata true) (b', bio) ∧
    SyncMmioEventsToBus [.read addr prdata 32] (b, bio) (b', bio) := by
  have hBio : IsBioM0Addr addr := (decodeBioPort_isSome_iff addr).mp (by simp [hDec])
  have ⟨hRange, hOff⟩ := bioPort_ahb2ApbInRange addr port off hDec
  rcases hPxSched with ⟨hRst, hS1, hS0C0, hS0Idle, hWrQ, hMkAr, hMkNoR, hMkR⟩
  have hPx := qOssPxbar2x15Full_bio_read_exact px0 hPxIdle addr prdata 0#2 port off w hDec
    pxInputs hRst hS1 hS0C0 hS0Idle hWrQ hMkAr hMkNoR hMkR
  have hCh := bioChannel_read_clean_apb (bioPortBase24 port) ch0 addr prdata hChIdle hRange
    (align_bit0_of_word_aligned hAl) insPre insPost hChSched
  rw [hOff] at hCh
  have hBus := ambaBus_load_of_bioApbReadSpec b b' bio addr prdata hBio hAl hReadSpec
  exact ⟨hPx.2.1, hPx.2.2.2.1, hPx.2.2.2.2.1, hPx.2.2.2.2.2.2.1, hPx.2.2.2.2.2.2.2.2,
    hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2.1, hCh.2.2.2.2,
    hBus, fiveCoreSync_of_ambaBusLoad hBio hBus⟩

/-- Single VexRiscv aligned 32-bit BIO bus operation for multi-transaction trace lifting. -/
inductive OssBioBusOp where
  | write (addr data : BitVec 32)
  | read  (addr : BitVec 32)
  deriving DecidableEq, Repr

/-- Alignment + BIO M0 aperture validity of an `OssBioBusOp`. -/
@[expose] def OssBioBusOp.Valid : OssBioBusOp → Prop
  | .write addr _ => IsBioM0Addr addr ∧ (addr &&& 3#32) = 0#32
  | .read  addr   => IsBioM0Addr addr ∧ (addr &&& 3#32) = 0#32

/-- Full Path 1 hardware state: `4,892`-FF `qOssPxbar2x15Full` + `9 × 2,842`-FF `qBioChannel`. -/
structure OssBioBusPath1State where
  pxbar    : Pxbar2x15State
  channels : BioPort → BioChanState

/-- Inductive quiescent idle invariant across Path 1 (`pxbar` idle at arbitrary 6-bit FIFO
wraparound pointers & round-robin arbiter masks + all 9 BIO channels idle). -/
@[expose] def OssBioBusPath1Idle (hw : OssBioBusPath1State) : Prop :=
  Pxbar2x15IdleInv hw.pxbar ∧ ∀ p : BioPort, BioChanIdleInv (hw.channels p)

/-- Concrete single-transaction Path 1 hardware execution step (carrying arbitrary wait count
`w : Nat`, arbitrary `A3` `pxInputs`, and arbitrary legal two-clock `(insPre, insPost)` schedule,
stepping `4,892`-FF `qOssPxbar2x15Full.stateAt` genuinely through `8 + w` / `7 + w` cycles and
updating ONLY the target BIO channel while all 8 other channels stay untouched). -/
inductive OssBioBusPath1HwStep :
    OssBioBusOp → OssBioBusPath1State × AmbaBusState × BioSystem →
    OssBioBusPath1State × AmbaBusState × BioSystem → Prop where
  | write {addr data : BitVec 32} {port : BioPort} {off : BitVec 12} {w : Nat}
      {pxInputs : Nat → Pxbar2x15In} {insPre insPost : List BioChanIn}
      {hw hw' : OssBioBusPath1State} {b : AmbaBusState} {bio bio' : BioSystem}
      {imemLatch' : BitVec 32} {restartActive' : BitVec 4}
      (hDec : decodeBioPort addr = some (port, off))
      (hAl : (addr &&& 3#32) = 0#32)
      (hPxSched : PxbarCleanWriteSched addr data 0xF#4 0#2 port w pxInputs)
      (hChSched : BioChanCleanWriteSched (hw.channels port).a2a.cmd.read addr data 0xF#4
        insPre insPost)
      (hSem :
        let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
        CommitOpSem (postWriteBusState b bw) bio (.write bw) bio' imemLatch' restartActive')
      (hHwPx : hw'.pxbar = Pxbar2x15State.ofQ
        (qOssPxbar2x15Full.stateAt hw.pxbar.toQ (fun i => (pxInputs i).toQ) (8 + w)))
      (hHwCh : hw'.channels port =
        (runBioChan (bioPortBase24 port)
          (runBioChan (bioPortBase24 port) (hw.channels port) insPre).1 insPost).1)
      (hHwOther : ∀ p : BioPort, p ≠ port → hw'.channels p = hw.channels p) :
      OssBioBusPath1HwStep (.write addr data) (hw, b, bio)
        (hw', { postWriteBusState b { addr := addr, data := data, strb := 0xF#4 } with
                  wq := b.wq, imemLatch := imemLatch', restartActive := restartActive',
                  cfgTainted := b.cfgTainted ||
                    !isModeledBusOp (.write { addr := addr, data := data, strb := 0xF#4 }) }, bio')
  | read {addr prdata : BitVec 32} {port : BioPort} {off : BitVec 12} {w : Nat}
      {pxInputs : Nat → Pxbar2x15In} {insPre insPost : List BioChanIn}
      {hw hw' : OssBioBusPath1State} {b b' : AmbaBusState} {bio : BioSystem}
      (hDec : decodeBioPort addr = some (port, off))
      (hAl : (addr &&& 3#32) = 0#32)
      (hPxSched : PxbarCleanReadSched addr prdata 0#2 port w pxInputs)
      (hChSched : BioChanCleanReadSched (hw.channels port).a2a.cmd.read addr prdata insPre insPost)
      (hReadSpec : BioApbReadSpec b bio addr prdata b')
      (hHwPx : hw'.pxbar = Pxbar2x15State.ofQ
        (qOssPxbar2x15Full.stateAt hw.pxbar.toQ (fun i => (pxInputs i).toQ) (7 + w)))
      (hHwCh : hw'.channels port =
        (runBioChan (bioPortBase24 port)
          (runBioChan (bioPortBase24 port) (hw.channels port) insPre).1 insPost).1)
      (hHwOther : ∀ p : BioPort, p ≠ port → hw'.channels p = hw.channels p) :
      OssBioBusPath1HwStep (.read addr) (hw, b, bio) (hw', b', bio)

/-- Multi-transaction concrete Path 1 hardware trace (arbitrary sequence of legal Path 1 writes &
reads, each with its own arbitrary wait count `w_k`, arbitrary non-target `pxbar` responses, and
arbitrary asynchronous `f_sys : f_p` `PaddedPrefix` channel schedule). -/
inductive OssBioBusPath1HwTrace :
    List OssBioBusOp → OssBioBusPath1State × AmbaBusState × BioSystem →
    OssBioBusPath1State × AmbaBusState × BioSystem → Prop where
  | nil (s : OssBioBusPath1State × AmbaBusState × BioSystem) : OssBioBusPath1HwTrace [] s s
  | cons {op : OssBioBusOp} {rest : List OssBioBusOp} {s0 s1 s2}
      (hStep : OssBioBusPath1HwStep op s0 s1)
      (hRest : OssBioBusPath1HwTrace rest s1 s2) :
      OssBioBusPath1HwTrace (op :: rest) s0 s2

/-- Target multi-transaction behavioral trace on **UNMODIFIED `AmbaBus.lean`** (`AmbaBusStep` +
`FiveCoreSpec.SyncMmioEventsToBus` + `FiveCoreSteps` commit). -/
inductive AmbaBusOpTrace :
    List OssBioBusOp → AmbaBusState × BioSystem → AmbaBusState × BioSystem → Prop where
  | nil (s : AmbaBusState × BioSystem) : AmbaBusOpTrace [] s s
  | write {addr data : BitVec 32} {rest : List OssBioBusOp}
      {b b1 b2 b3 : AmbaBusState} {bio bio2 bio3 : BioSystem}
      (hSt : AmbaBusStep (b, bio) (.store { addr := addr, data := data, strb := 0xF#4 }) (b1, bio))
      (hCm : AmbaBusStep (b1, bio) .tau (b2, bio2))
      (hSync : SyncMmioEventsToBus [.write addr data 32] (b, bio) (b1, bio))
      (hRest : AmbaBusOpTrace rest (b2, bio2) (b3, bio3)) :
      AmbaBusOpTrace (.write addr data :: rest) (b, bio) (b3, bio3)
  | read {addr prdata : BitVec 32} {rest : List OssBioBusOp}
      {b b1 b2 : AmbaBusState} {bio bio2 : BioSystem}
      (hLd : AmbaBusStep (b, bio) (.load addr 32 prdata true) (b1, bio))
      (hSync : SyncMmioEventsToBus [.read addr prdata 32] (b, bio) (b1, bio))
      (hRest : AmbaBusOpTrace rest (b1, bio) (b2, bio2)) :
      AmbaBusOpTrace (.read addr :: rest) (b, bio) (b2, bio2)

/-- **Universal (`∀`, `Impl ⊆ Spec`) Multi-Transaction Path 1 Trace Refinement
(`ossBioBus_path1_trace_refines_ambaBus`, `<= std3`):**
EVERY legal multi-transaction Path 1 hardware trace `OssBioBusPath1HwTrace` (ANY sequence `ops`,
ANY per-transaction wait counts `w_k : Nat`, ANY non-target `pxbar` responses, ANY asynchronous
`f_sys : f_p` `PaddedPrefix` schedules, ANY initial `OssBioBusPath1Idle hw0`, ANY write-drained
`b0`, ANY `bio0`) preserves `OssBioBusPath1Idle`, preserves write-drainedness (M7), and simulates
an exact **`AmbaBusOpTrace`** on **UNMODIFIED `AmbaBus.lean`**! -/
theorem ossBioBus_path1_trace_refines_ambaBus
    {ops : List OssBioBusOp} {hw0 hwN : OssBioBusPath1State}
    {b0 bN : AmbaBusState} {bio0 bioN : BioSystem}
    (hIdle0 : OssBioBusPath1Idle hw0)
    (hNoPendWr : ∀ e ∈ b0.wq, ∀ w, e.2 ≠ .write w)
    (hTrace : OssBioBusPath1HwTrace ops (hw0, b0, bio0) (hwN, bN, bioN)) :
    OssBioBusPath1Idle hwN ∧
    (∀ e ∈ bN.wq, ∀ w, e.2 ≠ .write w) ∧
    AmbaBusOpTrace ops (b0, bio0) (bN, bioN) := by
  generalize hS0 : (hw0, b0, bio0) = s0 at hTrace
  generalize hSN : (hwN, bN, bioN) = sN at hTrace
  induction hTrace generalizing hw0 b0 bio0 hwN bN bioN with
  | nil s =>
    subst hS0; cases hSN; exact ⟨hIdle0, hNoPendWr, .nil _⟩
  | cons hStep _ ih =>
    subst hS0
    cases hStep with
    | @write addr data port off w pxInputs insPre insPost _ hw1 _ _ bio1 imL1 rstA1
        hDec hAl hPxSch hChSch hSem hHwPx hHwCh hHwOther =>
      have hNoPrior : ∀ e ∈ b0.wq,
          !(e.2.sameKey (.write { addr := addr, data := data, strb := 0xF#4 })) := by
        intro e he; cases he2 : e.2 with
        | write w' => exact absurd he2 (hNoPendWr e he w')
        | fifoPop _ => rfl
      have hRef := ossBioBus_path1_write_refines_ambaBus hw0.pxbar hIdle0.1 addr data port off w
        hDec hAl pxInputs hPxSch (hw0.channels port) (hIdle0.2 port) insPre insPost hChSch b0 bio0
        hNoPrior bio1 imL1 rstA1 hSem
      have hIdle1 : OssBioBusPath1Idle hw1 :=
        ⟨by rw [hHwPx]; exact hRef.2.2.2.2.2.1, fun p => by
          by_cases hp : p = port
          · subst hp; rw [hHwCh]; exact hRef.2.2.2.2.2.2.2.2.2.2.1
          · rw [hHwOther p hp]; exact hIdle0.2 p⟩
      let b2 : AmbaBusState :=
        { postWriteBusState b0 { addr := addr, data := data, strb := 0xF#4 } with
            wq := b0.wq, imemLatch := imL1, restartActive := rstA1,
            cfgTainted := b0.cfgTainted ||
              !isModeledBusOp (.write { addr := addr, data := data, strb := 0xF#4 }) }
      rcases @ih hw1 hwN b2 bN bio1 bioN hIdle1 hNoPendWr rfl hSN with ⟨hIdleN, hNoWrN, hBusTr⟩
      exact ⟨hIdleN, hNoWrN,
        .write hRef.2.2.2.2.2.2.2.2.2.2.2.1 hRef.2.2.2.2.2.2.2.2.2.2.2.2.1
          hRef.2.2.2.2.2.2.2.2.2.2.2.2.2 hBusTr⟩
    | @read addr prdata port off w pxInputs insPre insPost _ hw1 _ b1 _
        hDec hAl hPxSch hChSch hReadSpec hHwPx hHwCh hHwOther =>
      have hRef := ossBioBus_path1_read_refines_ambaBus hw0.pxbar hIdle0.1 addr prdata port off w
        hDec hAl pxInputs hPxSch (hw0.channels port) (hIdle0.2 port) insPre insPost hChSch b0 b1
        bio0 hReadSpec
      have hIdle1 : OssBioBusPath1Idle hw1 :=
        ⟨by rw [hHwPx]; exact hRef.2.2.2.2.1, fun p => by
          by_cases hp : p = port
          · subst hp; rw [hHwCh]; exact hRef.2.2.2.2.2.2.2.2.2.1
          · rw [hHwOther p hp]; exact hIdle0.2 p⟩
      have hNoWr1 := bioApbReadSpec_preserves_noPendWr hReadSpec hNoPendWr
      rcases ih hIdle1 hNoWr1 rfl hSN with ⟨hIdleN, hNoWrN, hBusTr⟩
      exact ⟨hIdleN, hNoWrN,
        .read hRef.2.2.2.2.2.2.2.2.2.2.1 hRef.2.2.2.2.2.2.2.2.2.2.2 hBusTr⟩

/-- Universal `A2 DaricFabricFaithful` proposition discharged constructively for Path 1 (`pxbar`
`4,892` FF + `9 × qBioChannel` `2,842` FF), transparently citing M1–M9 (`allOssBusQuirks`). -/
@[expose] def OssPath1FabricFaithful : Prop :=
  allOssBusQuirks.length = 9 ∧
  ∀ {ops : List OssBioBusOp} {hw0 hwN : OssBioBusPath1State}
    {b0 bN : AmbaBusState} {bio0 bioN : BioSystem},
    OssBioBusPath1Idle hw0 → (∀ e ∈ b0.wq, ∀ w, e.2 ≠ .write w) →
    OssBioBusPath1HwTrace ops (hw0, b0, bio0) (hwN, bN, bioN) →
    OssBioBusPath1Idle hwN ∧ (∀ e ∈ bN.wq, ∀ w, e.2 ≠ .write w) ∧
    AmbaBusOpTrace ops (b0, bio0) (bN, bioN)

theorem ossPath1FabricFaithful_holds : OssPath1FabricFaithful :=
  ⟨allOssBusQuirks_count, fun hIdle0 hNoWr hTr =>
    ossBioBus_path1_trace_refines_ambaBus hIdle0 hNoWr hTr⟩

/-- Unmodified `Bao1xBusAssumptions` ledger for Path 1 with `A2 daricFabricFaithful` constructively
discharged by universal `ossPath1FabricFaithful_holds` (citing M1–M9). -/
@[expose] def ossPath1BusAssumptions (a1 a3 a4 a5 a6 : Prop) : Bao1xBusAssumptions :=
  { clockOk := a1, daricFabricFaithful := OssPath1FabricFaithful, soleBioHost := a3
  , bioResetOk := a4, bioFirstEnableBenign := a5, bioProgramDiscipline := a6 }

theorem ossPath1BusAssumptions_holds {a1 a3 a4 a5 a6 : Prop}
    (h1 : a1) (h3 : a3) (h4 : a4) (h5 : a5) (h6 : a6) :
    (ossPath1BusAssumptions a1 a3 a4 a5 a6).holds :=
  ⟨h1, ossPath1FabricFaithful_holds, h3, h4, h5, h6⟩

/-! ## 3. Universal (`∀`, `Impl ⊆ Spec`) Path 2 Refinement (`91` FF + `56` FF) → `AmbaBus` -/

/-- Canonical 4-cycle input stream for a single 32-bit `NONSEQ` AHB transfer on
`qOssAhbToAhbSync` (`91` FF). -/
@[expose] def ossSyncSingleInputs (addr wdata rdata : BitVec 32) (hwrite : BitVec 1)
    (hprot hmaster : BitVec 4) (inp3 : OssAhbToAhbSyncIn) : Nat → OssAhbToAhbSyncIn
  | 0 => { hresetn := 1#1, hsels := 1#1, haddrs := addr, htranss := 2#2, hsizes := 2#3
         , hwrites := hwrite, hreadys := 1#1, hprots := hprot, hmasters := hmaster
         , hmastlocks := 0#1, hwdatas := 0#32, hbursts := 0#3
         , hreadym := 1#1, hrespm := 0#1, hrdatam := 0#32 }
  | 1 => { hresetn := 1#1, hsels := 0#1, haddrs := 0#32, htranss := 0#2, hsizes := 0#3
         , hwrites := 0#1, hreadys := 0#1, hprots := 0#4, hmasters := 0#4
         , hmastlocks := 0#1, hwdatas := wdata, hbursts := 0#3
         , hreadym := 1#1, hrespm := 0#1, hrdatam := 0#32 }
  | 2 => { hresetn := 1#1, hsels := 0#1, haddrs := 0#32, htranss := 0#2, hsizes := 0#3
         , hwrites := 0#1, hreadys := 0#1, hprots := 0#4, hmasters := 0#4
         , hmastlocks := 0#1, hwdatas := 0#32, hbursts := 0#3
         , hreadym := 1#1, hrespm := 0#1, hrdatam := rdata }
  | _ => inp3

/-- Canonical 4-cycle input stream for an aligned 32-bit AHB write or read on
`qOssAhbToApbBioMux` (`56` FF). -/
@[expose] def ossApbMuxInputs (addr wdata : BitVec 32) (hwrite : BitVec 1) (hprot0 : BitVec 4)
    (prdata0 prdata1 prdata2 : QVec (BitVec 32) 16)
    (pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 : BitVec 16)
    (inp3 : OssAhbToApbBioMuxIn) : Nat → OssAhbToApbBioMuxIn
  | 0 => { hresetn := 1#1, pclken := 1#1, hsel := 1#1, haddr := addr.extractLsb' 0 16
         , htrans := 2#2, hsize := 2#3, hprot := hprot0, hwrite := hwrite, hready := 1#1
         , hwdata := 0#32, prdata_vec := prdata0, pready_vec := pready0, pslverr_vec := pslverr0 }
  | 1 => { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
         , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := wdata
         , prdata_vec := prdata1, pready_vec := pready1, pslverr_vec := pslverr1 }
  | 2 => { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
         , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := wdata
         , prdata_vec := prdata2, pready_vec := pready2, pslverr_vec := pslverr2 }
  | _ => inp3

private theorem apbMux_outAt_eq (st0 : OssAhbToApbState) (ins : Nat → OssAhbToApbBioMuxIn) :
    let r0 := qOssAhbToApbBioMux.stepFn st0.toQ (ins 0).toQ
    let st1 := OssAhbToApbState.ofQ r0.1
    let r1 := qOssAhbToApbBioMux.stepFn st1.toQ (ins 1).toQ
    let st2 := OssAhbToApbState.ofQ r1.1
    let r2 := qOssAhbToApbBioMux.stepFn st2.toQ (ins 2).toQ
    let st3 := OssAhbToApbState.ofQ r2.1
    qOssAhbToApbBioMux.outAt st0.toQ (fun t => (ins t).toQ) 0 = r0.2 ∧
    qOssAhbToApbBioMux.outAt st0.toQ (fun t => (ins t).toQ) 1 = r1.2 ∧
    qOssAhbToApbBioMux.outAt st0.toQ (fun t => (ins t).toQ) 2 = r2.2 ∧
    qOssAhbToApbBioMux.outAt st0.toQ (fun t => (ins t).toQ) 3 =
      (qOssAhbToApbBioMux.stepFn st3.toQ (ins 3).toQ).2 := by
  dsimp only [QSeqModule.outAt, QSeqModule.stateAt]
  simp only [OssAhbToApbState.toQ_ofQ, and_self]

/-- **Universal (`∀`) Path 2 Write Refinement Against Unmodified `AmbaBus.lean` (`Impl ⊆ Spec`):**
Composes `91`-FF `qOssAhbToAhbSync` + `56`-FF `qOssAhbToApbBioMux` across all 9 BIO ports
(`apbper[4..12]`, arbitrary idle `stApb0`, arbitrary other 15 APB slave responses, zero M1–M6
quirks), simulating **`AmbaBusStep.store` + `commitOp`** on unmodified `AmbaBus.lean`. -/
theorem daricOssBridge_path2_write_refines_ambaBus
    (stApb0 : OssAhbToApbState) (hApbIdle : stApb0.state_q = 0#3)
    (addr data : BitVec 32) (port : BioPort) (off : BitVec 12)
    (hDec : decodeBioPort addr = some (port, off)) (hAl : (addr &&& 3#32) = 0#32)
    (hprot hmaster : BitVec 4)
    (prdata0 prdata1 prdata2 : QVec (BitVec 32) 16)
    (pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 : BitVec 16)
    (hReady2 : pready2.getLsbD (bioPortApbIdx port).toNat = true)
    (hNoErr2 : pslverr2.getLsbD (bioPortApbIdx port).toNat = false)
    (syncInp3 : OssAhbToAhbSyncIn) (apbInp3 : OssAhbToApbBioMuxIn)
    (b : AmbaBusState) (bio : BioSystem)
    (hNoPrior : ∀ e ∈ b.wq, !(e.2.sameKey (.write { addr := addr, data := data, strb := 0xF#4 })))
    (bio' : BioSystem) (imemLatch' : BitVec 32) (restartActive' : BitVec 4)
    (hSem :
      let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
      CommitOpSem (postWriteBusState b bw) bio (.write bw) bio' imemLatch' restartActive') :
    let syncIn := ossSyncSingleInputs addr data 0#32 1#1 hprot hmaster syncInp3
    let apbIn := ossApbMuxInputs addr data 1#1 hprot prdata0 prdata1 prdata2
      pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 apbInp3
    let syncOut (t : Nat) :=
      OssAhbToAhbSyncOut.ofQ (qOssAhbToAhbSync.outAt ossAhbToAhbSyncResetState.toQ
        (fun k => (syncIn k).toQ) t)
    let apbOut (t : Nat) :=
      OssAhbToApbBioMuxOut.ofQ (qOssAhbToApbBioMux.outAt stApb0.toQ (fun k => (apbIn k).toQ) t)
    let pIdx := (bioPortApbIdx port).toNat
    let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
    let b1 := postWriteBusState b bw
    let b2 : AmbaBusState :=
      { b1 with wq := b.wq, imemLatch := imemLatch', restartActive := restartActive',
                cfgTainted := b1.cfgTainted || !isModeledBusOp (.write bw) }
    -- 1. `91`-FF `qOssAhbToAhbSync` forwards exact AHB write (`HADDR`, `HWDATA`, `OKAY`)
    ((syncOut 1).haddrm = addr ∧ (syncOut 1).htransm = 2#2 ∧ (syncOut 1).hwritem = 1#1 ∧
      (syncOut 1).hsizem = 2#3 ∧ (syncOut 2).hwdatam = data ∧
      (syncOut 3).hreadyouts = 1#1 ∧ (syncOut 3).hresps = 0#1) ∧
    -- 2. `56`-FF `qOssAhbToApbBioMux` drives exact SETUP+ACCESS on `apbper[4..12]` (0 crosstalk)
    ((apbOut 1).psel_vec.getLsbD pIdx = true ∧
      (∀ j, j < 16 → j ≠ pIdx → (apbOut 1).psel_vec.getLsbD j = false) ∧
      (apbOut 1).penable = 0#1 ∧ (apbOut 1).pwrite = 1#1 ∧ (apbOut 1).paddr = off ∧
      (apbOut 1).pwdata = data ∧ (apbOut 1).pstrb = 0xF#4) ∧
    ((apbOut 2).psel_vec.getLsbD pIdx = true ∧
      (∀ j, j < 16 → j ≠ pIdx → (apbOut 2).psel_vec.getLsbD j = false) ∧
      (apbOut 2).penable = 1#1 ∧ (apbOut 2).pwrite = 1#1 ∧ (apbOut 2).paddr = off ∧
      (apbOut 2).pwdata = data ∧ (apbOut 2).pstrb = 0xF#4) ∧
    ((apbOut 3).hreadyout = 1#1 ∧ (apbOut 3).hresp = 0#1 ∧
      (apbOut 3).psel_vec = 0#16 ∧ (apbOut 3).penable = 0#1) ∧
    -- 3. Unmodified `AmbaBus.lean` `store` + `commitOp` & `FiveCoreSpec` sync simulation
    AmbaBusStep (b, bio) (.store bw) (b1, bio) ∧
    AmbaBusStep (b1, bio) .tau (b2, bio') ∧
    SyncMmioEventsToBus [.write addr data 32] (b, bio) (b1, bio) := by
  have hBio : IsBioM0Addr addr := (decodeBioPort_isSome_iff addr).mp (by simp [hDec])
  have hSync := qOssAhbToAhbSync_single_exact addr data 0#32 1#1 2#2 hprot hmaster syncInp3
  have hApb := qOssAhbToApbBioMux_write_exact stApb0 hApbIdle addr data hBio hAl port off hDec
    hprot prdata0 prdata1 prdata2 pready0 pready1 pready2 pslverr0 pslverr1 pslverr2
    hReady2 hNoErr2 apbInp3
  have hEq := apbMux_outAt_eq stApb0 (ossApbMuxInputs addr data 1#1 hprot prdata0 prdata1 prdata2
    pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 apbInp3)
  have hBus := ambaBus_store_commit_aligned b bio addr data hBio hAl hNoPrior bio' imemLatch'
    restartActive' hSem
  dsimp only [ossSyncSingleInputs, ossApbMuxInputs] at hSync hApb hEq ⊢
  rw [hEq.2.1, hEq.2.2.1, hEq.2.2.2]
  exact ⟨⟨hSync.2.1.1, hSync.2.1.2.1, hSync.2.1.2.2.1, hSync.2.1.2.2.2.1,
      hSync.2.2.1.2.2.2 rfl, hSync.2.2.2.1, hSync.2.2.2.2.1⟩,
    ⟨hApb.2.1.1, hApb.2.1.2.1, hApb.2.1.2.2.1, hApb.2.1.2.2.2.1, hApb.2.1.2.2.2.2.1,
      hApb.2.1.2.2.2.2.2.1, hApb.2.1.2.2.2.2.2.2.1⟩,
    ⟨hApb.2.2.1.1, hApb.2.2.1.2.1, hApb.2.2.1.2.2.1, hApb.2.2.1.2.2.2.1, hApb.2.2.1.2.2.2.2.1,
      hApb.2.2.1.2.2.2.2.2.1, hApb.2.2.1.2.2.2.2.2.2.1⟩,
    hApb.2.2.2, hBus.1, hBus.2.1, fiveCoreSync_of_ambaBusStore hBio hAl hBus.1⟩

/-- **Universal (`∀`) Path 2 Read Refinement Against Unmodified `AmbaBus.lean` (`Impl ⊆ Spec`):**
Composes `91`-FF `qOssAhbToAhbSync` + `56`-FF `qOssAhbToApbBioMux` across all 9 BIO ports
(`apbper[4..12]`, arbitrary idle `stApb0`, arbitrary other 15 APB slave responses), returning exact
`HRDATA = PRDATA[port]` and simulating **`AmbaBusStep.load`** on unmodified `AmbaBus.lean`. -/
theorem daricOssBridge_path2_read_refines_ambaBus
    (stApb0 : OssAhbToApbState) (hApbIdle : stApb0.state_q = 0#3)
    (addr prdata : BitVec 32) (port : BioPort) (off : BitVec 12)
    (hDec : decodeBioPort addr = some (port, off)) (hAl : (addr &&& 3#32) = 0#32)
    (hprot hmaster : BitVec 4)
    (prdata0 prdata1 prdata2 : QVec (BitVec 32) 16)
    (pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 : BitVec 16)
    (hRdata2 : prdata2.getD 0#32 (bioPortApbIdx port).toNat = prdata)
    (hReady2 : pready2.getLsbD (bioPortApbIdx port).toNat = true)
    (hNoErr2 : pslverr2.getLsbD (bioPortApbIdx port).toNat = false)
    (syncInp3 : OssAhbToAhbSyncIn) (apbInp3 : OssAhbToApbBioMuxIn)
    (b b' : AmbaBusState) (bio : BioSystem)
    (hReadSpec : BioApbReadSpec b bio addr prdata b') :
    let syncIn := ossSyncSingleInputs addr 0#32 prdata 0#1 hprot hmaster syncInp3
    let apbIn := ossApbMuxInputs addr 0#32 0#1 hprot prdata0 prdata1 prdata2
      pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 apbInp3
    let syncOut (t : Nat) :=
      OssAhbToAhbSyncOut.ofQ (qOssAhbToAhbSync.outAt ossAhbToAhbSyncResetState.toQ
        (fun k => (syncIn k).toQ) t)
    let apbOut (t : Nat) :=
      OssAhbToApbBioMuxOut.ofQ (qOssAhbToApbBioMux.outAt stApb0.toQ (fun k => (apbIn k).toQ) t)
    let pIdx := (bioPortApbIdx port).toNat
    -- 1. `91`-FF `qOssAhbToAhbSync` forwards exact AHB read (`HADDR`, `HRDATA = prdata`, `OKAY`)
    ((syncOut 1).haddrm = addr ∧ (syncOut 1).htransm = 2#2 ∧ (syncOut 1).hwritem = 0#1 ∧
      (syncOut 1).hsizem = 2#3 ∧ (syncOut 3).hreadyouts = 1#1 ∧
      (syncOut 3).hresps = 0#1 ∧ (syncOut 3).hrdatas = prdata) ∧
    -- 2. `56`-FF `qOssAhbToApbBioMux` drives exact SETUP+ACCESS on `apbper[4..12]` (0 crosstalk)
    ((apbOut 1).psel_vec.getLsbD pIdx = true ∧
      (∀ j, j < 16 → j ≠ pIdx → (apbOut 1).psel_vec.getLsbD j = false) ∧
      (apbOut 1).penable = 0#1 ∧ (apbOut 1).pwrite = 0#1 ∧ (apbOut 1).paddr = off ∧
      (apbOut 1).pstrb = 0#4) ∧
    ((apbOut 2).psel_vec.getLsbD pIdx = true ∧
      (∀ j, j < 16 → j ≠ pIdx → (apbOut 2).psel_vec.getLsbD j = false) ∧
      (apbOut 2).penable = 1#1 ∧ (apbOut 2).pwrite = 0#1 ∧ (apbOut 2).paddr = off ∧
      (apbOut 2).pstrb = 0#4) ∧
    ((apbOut 3).hreadyout = 1#1 ∧ (apbOut 3).hresp = 0#1 ∧ (apbOut 3).hrdata = prdata ∧
      (apbOut 3).psel_vec = 0#16 ∧ (apbOut 3).penable = 0#1) ∧
    -- 3. Unmodified `AmbaBus.lean` `load` & `FiveCoreSpec` sync simulation
    AmbaBusStep (b, bio) (.load addr 32 prdata true) (b', bio) ∧
    SyncMmioEventsToBus [.read addr prdata 32] (b, bio) (b', bio) := by
  have hBio : IsBioM0Addr addr := (decodeBioPort_isSome_iff addr).mp (by simp [hDec])
  have hSync := qOssAhbToAhbSync_single_exact addr 0#32 prdata 0#1 2#2 hprot hmaster syncInp3
  have hApb := qOssAhbToApbBioMux_read_exact stApb0 hApbIdle addr prdata hBio hAl port off hDec
    hprot prdata0 prdata1 prdata2 pready0 pready1 pready2 pslverr0 pslverr1 pslverr2
    hRdata2 hReady2 hNoErr2 apbInp3
  have hEq := apbMux_outAt_eq stApb0 (ossApbMuxInputs addr 0#32 0#1 hprot prdata0 prdata1 prdata2
    pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 apbInp3)
  have hBus := ambaBus_load_of_bioApbReadSpec b b' bio addr prdata hBio hAl hReadSpec
  dsimp only [ossSyncSingleInputs, ossApbMuxInputs] at hSync hApb hEq ⊢
  rw [hEq.2.1, hEq.2.2.1, hEq.2.2.2]
  exact ⟨⟨hSync.2.1.1, hSync.2.1.2.1, hSync.2.1.2.2.1, hSync.2.1.2.2.2.1,
      hSync.2.2.2.1, hSync.2.2.2.2.1, hSync.2.2.2.2.2 rfl⟩,
    ⟨hApb.2.1.1, hApb.2.1.2.1, hApb.2.1.2.2.1, hApb.2.1.2.2.2.1, hApb.2.1.2.2.2.2.1,
      hApb.2.1.2.2.2.2.2.1⟩,
    ⟨hApb.2.2.1.1, hApb.2.2.1.2.1, hApb.2.2.1.2.2.1, hApb.2.2.1.2.2.2.1, hApb.2.2.1.2.2.2.2.1,
      hApb.2.2.1.2.2.2.2.2.1⟩,
    hApb.2.2.2, hBus, fiveCoreSync_of_ambaBusLoad hBio hBus⟩

/-- Universal `A2 DaricFabricFaithful` proposition discharged constructively for Path 2 (`91`-FF
`qOssAhbToAhbSync` + `56`-FF `qOssAhbToApbBioMux`) with zero M1–M6 quirks across all 9 ports. -/
@[expose] def OssPath2FabricFaithful : Prop :=
  (∀ (stApb0 : OssAhbToApbState), stApb0.state_q = 0#3 →
    ∀ (addr data : BitVec 32) (port : BioPort) (off : BitVec 12),
      decodeBioPort addr = some (port, off) → (addr &&& 3#32) = 0#32 →
      ∀ (hprot hmaster : BitVec 4) (pr0 pr1 pr2 : QVec (BitVec 32) 16)
        (rdy0 rdy1 rdy2 err0 err1 err2 : BitVec 16),
        rdy2.getLsbD (bioPortApbIdx port).toNat = true →
        err2.getLsbD (bioPortApbIdx port).toNat = false →
        ∀ (sy3 : OssAhbToAhbSyncIn) (ap3 : OssAhbToApbBioMuxIn)
          (b : AmbaBusState) (bio : BioSystem),
          (∀ e ∈ b.wq, !(e.2.sameKey (.write { addr := addr, data := data, strb := 0xF#4 }))) →
          ∀ (bio' : BioSystem) (imL' : BitVec 32) (rstA' : BitVec 4),
          let syncIn := ossSyncSingleInputs addr data 0#32 1#1 hprot hmaster sy3
          let apbIn := ossApbMuxInputs addr data 1#1 hprot pr0 pr1 pr2
            rdy0 rdy1 rdy2 err0 err1 err2 ap3
          let syncOut (t : Nat) :=
            OssAhbToAhbSyncOut.ofQ (qOssAhbToAhbSync.outAt ossAhbToAhbSyncResetState.toQ
              (fun k => (syncIn k).toQ) t)
          let apbOut (t : Nat) :=
            OssAhbToApbBioMuxOut.ofQ (qOssAhbToApbBioMux.outAt stApb0.toQ
              (fun k => (apbIn k).toQ) t)
          let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
          let b1 := postWriteBusState b bw
          let b2 : AmbaBusState :=
            { b1 with wq := b.wq, imemLatch := imL', restartActive := rstA',
                      cfgTainted := b1.cfgTainted || !isModeledBusOp (.write bw) }
          CommitOpSem b1 bio (.write bw) bio' imL' rstA' →
          (syncOut 3).hreadyouts = 1#1 ∧ (apbOut 2).penable = 1#1 ∧ (apbOut 2).paddr = off ∧
          (apbOut 2).pwdata = data ∧
          AmbaBusStep (b, bio) (.store bw) (b1, bio) ∧
          AmbaBusStep (b1, bio) .tau (b2, bio')) ∧
  (∀ (stApb0 : OssAhbToApbState), stApb0.state_q = 0#3 →
    ∀ (addr prdata : BitVec 32) (port : BioPort) (off : BitVec 12),
      decodeBioPort addr = some (port, off) → (addr &&& 3#32) = 0#32 →
      ∀ (hprot hmaster : BitVec 4) (pr0 pr1 pr2 : QVec (BitVec 32) 16)
        (rdy0 rdy1 rdy2 err0 err1 err2 : BitVec 16),
        pr2.getD 0#32 (bioPortApbIdx port).toNat = prdata →
        rdy2.getLsbD (bioPortApbIdx port).toNat = true →
        err2.getLsbD (bioPortApbIdx port).toNat = false →
        ∀ (sy3 : OssAhbToAhbSyncIn) (ap3 : OssAhbToApbBioMuxIn)
          (b b' : AmbaBusState) (bio : BioSystem),
          let syncIn := ossSyncSingleInputs addr 0#32 prdata 0#1 hprot hmaster sy3
          let apbIn := ossApbMuxInputs addr 0#32 0#1 hprot pr0 pr1 pr2
            rdy0 rdy1 rdy2 err0 err1 err2 ap3
          let syncOut (t : Nat) :=
            OssAhbToAhbSyncOut.ofQ (qOssAhbToAhbSync.outAt ossAhbToAhbSyncResetState.toQ
              (fun k => (syncIn k).toQ) t)
          let apbOut (t : Nat) :=
            OssAhbToApbBioMuxOut.ofQ (qOssAhbToApbBioMux.outAt stApb0.toQ
              (fun k => (apbIn k).toQ) t)
          BioApbReadSpec b bio addr prdata b' →
          (syncOut 3).hrdatas = prdata ∧ (apbOut 3).hrdata = prdata ∧
          AmbaBusStep (b, bio) (.load addr 32 prdata true) (b', bio))

theorem ossPath2FabricFaithful_holds : OssPath2FabricFaithful := by
  constructor
  · intro st0 hI addr data port off hD hAl hp hm p0 p1 p2 r0 r1 r2 e0 e1 e2 hR hE s3 a3
      b bio hNP bio' imL' rstA' _ _ _ _ bw b1 b2 hSem
    have h := daricOssBridge_path2_write_refines_ambaBus st0 hI addr data port off hD hAl hp hm
      p0 p1 p2 r0 r1 r2 e0 e1 e2 hR hE s3 a3 b bio hNP bio' imL' rstA' hSem
    exact ⟨h.1.2.2.2.2.2.1, h.2.2.1.2.2.1, h.2.2.1.2.2.2.2.1, h.2.2.1.2.2.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro st0 hI addr prdata port off hD hAl hp hm p0 p1 p2 r0 r1 r2 e0 e1 e2 hRd hR hE s3 a3
      b b' bio _ _ _ _ hSp
    have h := daricOssBridge_path2_read_refines_ambaBus st0 hI addr prdata port off hD hAl hp hm
      p0 p1 p2 r0 r1 r2 e0 e1 e2 hRd hR hE s3 a3 b b' bio hSp
    exact ⟨h.1.2.2.2.2.2.2, h.2.2.2.1.2.2.1, h.2.2.2.2.1⟩

/-- Unmodified `Bao1xBusAssumptions` ledger for Path 2 with `A2 daricFabricFaithful` constructively
discharged by universal `ossPath2FabricFaithful_holds` (zero M1–M6 quirks). -/
@[expose] def ossPath2BusAssumptions (a1 a3 a4 a5 a6 : Prop) : Bao1xBusAssumptions :=
  { clockOk := a1, daricFabricFaithful := OssPath2FabricFaithful, soleBioHost := a3
  , bioResetOk := a4, bioFirstEnableBenign := a5, bioProgramDiscipline := a6 }

theorem ossPath2BusAssumptions_holds {a1 a3 a4 a5 a6 : Prop}
    (h1 : a1) (h3 : a3) (h4 : a4) (h5 : a5) (h6 : a6) :
    (ossPath2BusAssumptions a1 a3 a4 a5 a6).holds :=
  ⟨h1, ossPath2FabricFaithful_holds, h3, h4, h5, h6⟩

/-! ## 4. Universal (`∀`) Synthesized Gate-Level Netlist Transfer Seam (Zero CEC Imports) -/

/-- **Generic Gate-Level Netlist Single-Step Equivalence (`OssBusNetlistStepEquiv`):**
Matches both exact `TraceEquiv.SingleStepEquiv` (`4,892`-FF `qOssPxbar2x15Full`, `56`-FF
`qOssAhbToApbBioMux`, `91`-FF `qOssAhbToAhbSync`, `2,842`-FF `qBioChannel`) and dead-flop-projected
`QSeqSiliconStepEquiv` (`2,607`-FF Yosys-specialized `oss_bio_chan_gl.v`). -/
@[expose] def OssBusNetlistStepEquiv {In State Out : QType} {nFF nPO : Nat}
    (m : QSeqModule In State Out)
    (stateInv : State.interp → Prop)
    (pinPred : In.interp → Prop)
    (projSt : State.interp → BitVec nFF)
    (projOut : Out.interp → BitVec nPO)
    (netStep : BitVec nFF → BitVec In.size → BitVec nFF × BitVec nPO)
    (rmap : Fin nFF → Fin nFF)
    (invBit : Fin nFF → Bool := fun _ => false) : Prop :=
  ∀ (qSt : State.interp) (aSt : BitVec nFF) (inp : In.interp),
    stateInv qSt → pinPred inp → aSt = applyRMap rmap invBit (projSt qSt) →
    let (qNext, qOut) := m.stepFn qSt inp
    let (aNext, aOut) := netStep aSt (In.pack inp)
    stateInv qNext ∧ aNext = applyRMap rmap invBit (projSt qNext) ∧ projOut qOut = aOut

/-- Lift any exact `TraceEquiv.SingleStepEquiv` into `OssBusNetlistStepEquiv`. -/
theorem ossBusNetlistStepEquiv_of_singleStepEquiv {In State Out : QType}
    {m : QSeqModule In State Out}
    {netStep : BitVec State.size → BitVec In.size → BitVec State.size × BitVec Out.size}
    {rmap : Fin State.size → Fin State.size} {invBit : Fin State.size → Bool}
    (h : SingleStepEquiv m netStep rmap invBit) :
    OssBusNetlistStepEquiv m (fun _ => True) (fun _ => True) State.pack Out.pack
      netStep rmap invBit := by
  intro qSt aSt inp _ _ hRel
  have hs := h qSt aSt inp hRel
  exact ⟨trivial, hs.1, hs.2⟩

/-- Bit-packed self-step netlist model of any `QSeqModule` (for constructive non-vacuity checks). -/
@[expose] def selfNetStep {In State Out : QType} (m : QSeqModule In State Out) :
    BitVec State.size → BitVec In.size → BitVec State.size × BitVec Out.size :=
  fun aSt pi =>
    let r := m.stepFn (State.unpack aSt) (In.unpack pi)
    (State.pack r.1, Out.pack r.2)

private theorem applyRMap_id {n : Nat} (x : BitVec n) :
    applyRMap (fun i => i) (fun _ => false) x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [applyRMap, getLsbD_bvOfFn _ _ hi, Bool.xor_false]

/-- Reflexive `OssBusNetlistStepEquiv` witness for `selfNetStep m` (zero `decide`, any `QType`). -/
theorem ossBusNetlistStepEquiv_self {In State Out : QType} (m : QSeqModule In State Out) :
    OssBusNetlistStepEquiv m (fun _ => True) (fun _ => True) State.pack Out.pack
      (selfNetStep m) (fun i => i) (fun _ => false) := by
  intro qSt aSt inp _ _ hRel
  rw [applyRMap_id] at hRel; subst hRel
  simp only [selfNetStep, QType.unpack_pack, applyRMap_id, and_self]

/-- List stepper for a bit-level gate-level netlist transition function `netStep`. -/
@[expose] def runNetStepList {nFF nPI nPO : Nat}
    (netStep : BitVec nFF → BitVec nPI → BitVec nFF × BitVec nPO)
    (a0 : BitVec nFF) : List (BitVec nPI) → BitVec nFF × List (BitVec nPO)
  | [] => (a0, [])
  | pi :: rest =>
    let (a1, o1) := netStep a0 pi
    let (aF, os) := runNetStepList netStep a1 rest
    (aF, o1 :: os)

/-- Multi-cycle stream trace equivalence under `OssBusNetlistStepEquiv`. -/
theorem ossBusNetlistStepEquiv_trace {In State Out : QType} {nFF nPO : Nat}
    {m : QSeqModule In State Out}
    {stateInv : State.interp → Prop} {pinPred : In.interp → Prop}
    {projSt : State.interp → BitVec nFF} {projOut : Out.interp → BitVec nPO}
    {netStep : BitVec nFF → BitVec In.size → BitVec nFF × BitVec nPO}
    {rmap : Fin nFF → Fin nFF} {invBit : Fin nFF → Bool}
    (hEq : OssBusNetlistStepEquiv m stateInv pinPred projSt projOut netStep rmap invBit)
    (q0 : State.interp) (a0 : BitVec nFF) (inputs : Nat → In.interp) (N : Nat)
    (hInv0 : stateInv q0) (hRel0 : a0 = applyRMap rmap invBit (projSt q0))
    (hPins : ∀ k, k ≤ N → pinPred (inputs k)) :
    ∀ t, t ≤ N →
      stateInv (m.stateAt q0 inputs t) ∧
      netStateAt netStep a0 (fun k => In.pack (inputs k)) t =
        applyRMap rmap invBit (projSt (m.stateAt q0 inputs t)) ∧
      projOut (m.outAt q0 inputs t) =
        netOutAt netStep a0 (fun k => In.pack (inputs k)) t := by
  have hSt : ∀ t, t ≤ N →
      stateInv (m.stateAt q0 inputs t) ∧
      netStateAt netStep a0 (fun k => In.pack (inputs k)) t =
        applyRMap rmap invBit (projSt (m.stateAt q0 inputs t)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨hInv0, hRel0⟩
    | succ k ih =>
      intro hk
      have ⟨hIk, hRk⟩ := ih (by omega)
      have hs := hEq (m.stateAt q0 inputs k)
        (netStateAt netStep a0 (fun j => In.pack (inputs j)) k) (inputs k)
        hIk (hPins k (by omega)) hRk
      exact ⟨hs.1, hs.2.1⟩
  intro t ht
  have ⟨hIt, hRt⟩ := hSt t ht
  have hs := hEq (m.stateAt q0 inputs t)
    (netStateAt netStep a0 (fun j => In.pack (inputs j)) t) (inputs t)
    hIt (hPins t ht) hRt
  exact ⟨hIt, hRt, hs.2.2⟩

/-- Post-state invariant & `applyRMap` netlist equivalence at step `N + 1` (after consuming
`inputs 0 .. inputs N`), enabling direct multi-transaction netlist chaining. -/
theorem ossBusNetlistStepEquiv_postState {In State Out : QType} {nFF nPO : Nat}
    {m : QSeqModule In State Out}
    {stateInv : State.interp → Prop} {pinPred : In.interp → Prop}
    {projSt : State.interp → BitVec nFF} {projOut : Out.interp → BitVec nPO}
    {netStep : BitVec nFF → BitVec In.size → BitVec nFF × BitVec nPO}
    {rmap : Fin nFF → Fin nFF} {invBit : Fin nFF → Bool}
    (hEq : OssBusNetlistStepEquiv m stateInv pinPred projSt projOut netStep rmap invBit)
    (q0 : State.interp) (a0 : BitVec nFF) (inputs : Nat → In.interp) (N : Nat)
    (hInv0 : stateInv q0) (hRel0 : a0 = applyRMap rmap invBit (projSt q0))
    (hPins : ∀ k, k ≤ N → pinPred (inputs k)) :
    stateInv (m.stateAt q0 inputs (N + 1)) ∧
    netStateAt netStep a0 (fun k => In.pack (inputs k)) (N + 1) =
      applyRMap rmap invBit (projSt (m.stateAt q0 inputs (N + 1))) := by
  have hN := ossBusNetlistStepEquiv_trace hEq q0 a0 inputs N hInv0 hRel0 hPins N (Nat.le_refl N)
  have hs := hEq (m.stateAt q0 inputs N)
    (netStateAt netStep a0 (fun j => In.pack (inputs j)) N) (inputs N)
    hN.1 (hPins N (Nat.le_refl N)) hN.2.1
  exact ⟨hs.1, hs.2.1⟩

/-- Named bit-packing wrapper for `BioChanIn` inputs (avoids `isDefEq` lambda unfolding). -/
@[expose] def packBioChanIn (i : BioChanIn) : BitVec BioChanIn.qtype.size :=
  BioChanIn.qtype.pack i.toQ

/-- Finite-list trace equivalence lifting `OssBusNetlistStepEquiv (qBioChannel base)` onto
`runBioChan` (supporting both `2,607`-FF Yosys-projected and `2,842`-FF full `oss_bio_chan`). -/
theorem ossBusNetlistStepEquiv_runBioChan {nFF nPO : Nat} (base : BitVec 24)
    {stateInv : BioChanState.qtype.interp → Prop} {pinPred : BioChanIn.qtype.interp → Prop}
    {projSt : BioChanState.qtype.interp → BitVec nFF}
    {projOut : BioChanOut.qtype.interp → BitVec nPO}
    {netStep : BitVec nFF → BitVec BioChanIn.qtype.size → BitVec nFF × BitVec nPO}
    {rmap : Fin nFF → Fin nFF} {invBit : Fin nFF → Bool}
    (hEq : OssBusNetlistStepEquiv (qBioChannel base) stateInv pinPred projSt projOut
      netStep rmap invBit)
    (st0 : BioChanState) (a0 : BitVec nFF) (ins : List BioChanIn)
    (hInv : stateInv st0.toQ) (hRel : a0 = applyRMap rmap invBit (projSt st0.toQ))
    (hPins : ∀ i ∈ ins, pinPred i.toQ) :
    stateInv (runBioChan base st0 ins).1.toQ ∧
    (runNetStepList netStep a0 (ins.map packBioChanIn)).1 =
      applyRMap rmap invBit (projSt (runBioChan base st0 ins).1.toQ) ∧
    (runNetStepList netStep a0 (ins.map packBioChanIn)).2 =
      (runBioChan base st0 ins).2.map (fun o => projOut o.toQ) := by
  induction ins generalizing st0 a0 with
  | nil => exact ⟨hInv, hRel, rfl⟩
  | cons inp rest ih =>
    have hP0 : pinPred inp.toQ := hPins inp (List.mem_cons_self ..)
    have hPR : ∀ i ∈ rest, pinPred i.toQ := fun i hi => hPins i (List.mem_cons_of_mem _ hi)
    have hs := hEq st0.toQ a0 inp.toQ hInv hP0 hRel
    dsimp only [runBioChan, runNetStepList, List.map, stepBioChannel, packBioChanIn]
    generalize hq : (qBioChannel base).stepFn st0.toQ inp.toQ = q1 at hs ⊢
    generalize hn : netStep a0 (BioChanIn.qtype.pack inp.toQ) = n1 at hs ⊢
    dsimp only at hs ⊢
    have hI1 : stateInv (BioChanState.ofQ q1.1).toQ := by rw [BioChanState.toQ_ofQ]; exact hs.1
    have hR1 : n1.1 = applyRMap rmap invBit (projSt (BioChanState.ofQ q1.1).toQ) := by
      rw [BioChanState.toQ_ofQ]; exact hs.2.1
    have hTail := ih (BioChanState.ofQ q1.1) n1.1 hI1 hR1 hPR
    refine ⟨hTail.1, hTail.2.1, ?_⟩
    rw [BioChanOut.toQ_ofQ, hs.2.2, hTail.2.2]

/-- **Universal (`∀`) Gate-Level Netlist Transfer Seam — Path 1
(`ossBusNetlist_path1_refines_ambaBus`, `<= std3`):** Plugging ANY Tier-1 verified `cecProc`
netlist equivalence for `qOssPxbar2x15Full` (`4,892` FF) and `qBioChannel (bioPortBase24 port)`
(`2,607`-FF Yosys-projected or `2,842`-FF) transfers BOTH universal Path 1 write (`store` +
`commitOp`) AND universal Path 1 read (`load`) refinement directly onto the Yosys 0.65 gate-level
netlists for EVERY wait count `w` and EVERY legal two-clock schedule `(insPre, insPost)`! -/
theorem ossBusNetlist_path1_refines_ambaBus
    {nPxFF nPxPO nChFF nChPO : Nat}
    (addr : BitVec 32) (port : BioPort) (off : BitVec 12)
    (hDec : decodeBioPort addr = some (port, off)) (hAl : (addr &&& 3#32) = 0#32)
    {pxInv : Pxbar2x15State.qtype.interp → Prop} {pxPin : Pxbar2x15In.qtype.interp → Prop}
    {pxProjSt : Pxbar2x15State.qtype.interp → BitVec nPxFF}
    {pxProjOut : Pxbar2x15Out.qtype.interp → BitVec nPxPO}
    {pxNet : BitVec nPxFF → BitVec Pxbar2x15In.qtype.size → BitVec nPxFF × BitVec nPxPO}
    {pxRmap : Fin nPxFF → Fin nPxFF} {pxInvBit : Fin nPxFF → Bool}
    (hPxEq : OssBusNetlistStepEquiv qOssPxbar2x15Full pxInv pxPin pxProjSt pxProjOut
      pxNet pxRmap pxInvBit)
    (px0 : Pxbar2x15State) (hPxIdle : Pxbar2x15IdleInv px0)
    (aPx0 : BitVec nPxFF) (hPxInv0 : pxInv px0.toQ)
    (hPxRel0 : aPx0 = applyRMap pxRmap pxInvBit (pxProjSt px0.toQ))
    {chInv : BioChanState.qtype.interp → Prop} {chPin : BioChanIn.qtype.interp → Prop}
    {chProjSt : BioChanState.qtype.interp → BitVec nChFF}
    {chProjOut : BioChanOut.qtype.interp → BitVec nChPO}
    {chNet : BitVec nChFF → BitVec BioChanIn.qtype.size → BitVec nChFF × BitVec nChPO}
    {chRmap : Fin nChFF → Fin nChFF} {chInvBit : Fin nChFF → Bool}
    (hChEq : OssBusNetlistStepEquiv (qBioChannel (bioPortBase24 port)) chInv chPin chProjSt
      chProjOut chNet chRmap chInvBit)
    (ch0 : BioChanState) (hChIdle : BioChanIdleInv ch0)
    (aCh0 : BitVec nChFF) (hChInv0 : chInv ch0.toQ)
    (hChRel0 : aCh0 = applyRMap chRmap chInvBit (chProjSt ch0.toQ))
    (hChPinClean : ∀ i : BioChanIn, BioChanCleanCycle i → chPin i.toQ)
    (b : AmbaBusState) (bio : BioSystem) :
    -- 1. Universal gate-level Path 1 WRITE transfer (`∀ w pxInputs insPre insPost ...`)
    (∀ (data : BitVec 32) (w : Nat) (pxInputs : Nat → Pxbar2x15In)
      (insPre insPost : List BioChanIn),
      PxbarCleanWriteSched addr data 0xF#4 0#2 port w pxInputs →
      (∀ t, t ≤ 7 + w → pxPin (pxInputs t).toQ) →
      BioChanCleanWriteSched ch0.a2a.cmd.read addr data 0xF#4 insPre insPost →
      (∀ e ∈ b.wq, !(e.2.sameKey (.write { addr := addr, data := data, strb := 0xF#4 }))) →
      ∀ (bio' : BioSystem) (imemLatch' : BitVec 32) (restartActive' : BitVec 4),
      let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
      let b1 := postWriteBusState b bw
      let b2 : AmbaBusState :=
        { b1 with wq := b.wq, imemLatch := imemLatch', restartActive := restartActive',
                  cfgTainted := b1.cfgTainted || !isModeledBusOp (.write bw) }
      CommitOpSem b1 bio (.write bw) bio' imemLatch' restartActive' →
      let pxPostQ := qOssPxbar2x15Full.stateAt px0.toQ (fun k => (pxInputs k).toQ) (8 + w)
      let rPre  := runBioChan (bioPortBase24 port) ch0 insPre
      let rPost := runBioChan (bioPortBase24 port) rPre.1 insPost
      let nPre  := runNetStepList chNet aCh0 (insPre.map packBioChanIn)
      let nPost := runNetStepList chNet nPre.1 (insPost.map packBioChanIn)
      (∀ t, t ≤ 7 + w →
        netOutAt pxNet aPx0 (fun k => Pxbar2x15In.qtype.pack (pxInputs k).toQ) t =
          pxProjOut (qOssPxbar2x15Full.outAt px0.toQ (fun k => (pxInputs k).toQ) t)) ∧
      pxInv pxPostQ ∧
      Pxbar2x15IdleInv (Pxbar2x15State.ofQ pxPostQ) ∧
      netStateAt pxNet aPx0 (fun k => Pxbar2x15In.qtype.pack (pxInputs k).toQ) (8 + w) =
        applyRMap pxRmap pxInvBit (pxProjSt pxPostQ) ∧
      nPre.2 = rPre.2.map (fun o => chProjOut o.toQ) ∧
      nPost.2 = rPost.2.map (fun o => chProjOut o.toQ) ∧
      nPost.1 = applyRMap chRmap chInvBit (chProjSt rPost.1.toQ) ∧
      apbPClkAccessEvents (insPre ++ insPost) (rPre.2 ++ rPost.2) = [(1#1, off, data)] ∧
      (∀ o ∈ rPre.2, o.s.b.valid = 0#1) ∧
      (∃ o ∈ rPost.2, o.s.b.valid = 1#1 ∧ o.s.b.resp = 0#2) ∧
      BioChanIdleInv rPost.1 ∧ chInv rPost.1.toQ ∧
      AmbaBusStep (b, bio) (.store bw) (b1, bio) ∧
      AmbaBusStep (b1, bio) .tau (b2, bio')) ∧
    -- 2. Universal gate-level Path 1 READ transfer (`∀ w pxInputs insPre insPost ...`)
    (∀ (prdata : BitVec 32) (w : Nat) (pxInputs : Nat → Pxbar2x15In)
      (insPre insPost : List BioChanIn) (b' : AmbaBusState),
      PxbarCleanReadSched addr prdata 0#2 port w pxInputs →
      (∀ t, t ≤ 6 + w → pxPin (pxInputs t).toQ) →
      BioChanCleanReadSched ch0.a2a.cmd.read addr prdata insPre insPost →
      BioApbReadSpec b bio addr prdata b' →
      let pxPostQ := qOssPxbar2x15Full.stateAt px0.toQ (fun k => (pxInputs k).toQ) (7 + w)
      let rPre  := runBioChan (bioPortBase24 port) ch0 insPre
      let rPost := runBioChan (bioPortBase24 port) rPre.1 insPost
      let nPre  := runNetStepList chNet aCh0 (insPre.map packBioChanIn)
      let nPost := runNetStepList chNet nPre.1 (insPost.map packBioChanIn)
      (∀ t, t ≤ 6 + w →
        netOutAt pxNet aPx0 (fun k => Pxbar2x15In.qtype.pack (pxInputs k).toQ) t =
          pxProjOut (qOssPxbar2x15Full.outAt px0.toQ (fun k => (pxInputs k).toQ) t)) ∧
      pxInv pxPostQ ∧
      Pxbar2x15IdleInv (Pxbar2x15State.ofQ pxPostQ) ∧
      netStateAt pxNet aPx0 (fun k => Pxbar2x15In.qtype.pack (pxInputs k).toQ) (7 + w) =
        applyRMap pxRmap pxInvBit (pxProjSt pxPostQ) ∧
      nPre.2 = rPre.2.map (fun o => chProjOut o.toQ) ∧
      nPost.2 = rPost.2.map (fun o => chProjOut o.toQ) ∧
      nPost.1 = applyRMap chRmap chInvBit (chProjSt rPost.1.toQ) ∧
      apbPClkAccessAddrEvents (insPre ++ insPost) (rPre.2 ++ rPost.2) = [(0#1, off)] ∧
      (∀ o ∈ rPre.2, o.s.r.valid = 0#1) ∧
      (∃ o ∈ rPost.2, o.s.r.valid = 1#1 ∧ o.s.r.data = prdata ∧ o.s.r.resp = 0#2) ∧
      BioChanIdleInv rPost.1 ∧ chInv rPost.1.toQ ∧
      AmbaBusStep (b, bio) (.load addr 32 prdata true) (b', bio)) := by
  constructor
  · intro data w pxInputs insPre insPost hPxSch hPxPins hChSch hNoPrior bio' imL' rstA'
      bw b1 b2 hSem pxPostQ rPre rPost nPre nPost
    have hRef := ossBioBus_path1_write_refines_ambaBus px0 hPxIdle addr data port off w hDec hAl
      pxInputs hPxSch ch0 hChIdle insPre insPost hChSch b bio hNoPrior bio' imL' rstA' hSem
    have hPxTr := ossBusNetlistStepEquiv_trace hPxEq px0.toQ aPx0
      (fun k => (pxInputs k).toQ) (7 + w) hPxInv0 hPxRel0 hPxPins
    have hPxPost := ossBusNetlistStepEquiv_postState hPxEq px0.toQ aPx0
      (fun k => (pxInputs k).toQ) (7 + w) hPxInv0 hPxRel0 hPxPins
    rw [show 7 + w + 1 = 8 + w from by omega] at hPxPost
    have ⟨hCleanPre, hCleanPost⟩ := bioChanCleanWriteSched_all_clean hChSch
    have ⟨hNP1, hNP2, hNP3⟩ := ossBusNetlistStepEquiv_runBioChan (bioPortBase24 port) hChEq ch0
      aCh0 insPre hChInv0 hChRel0 (fun i hi => hChPinClean i (hCleanPre i hi))
    have ⟨hNPo1, hNPo2, hNPo3⟩ := ossBusNetlistStepEquiv_runBioChan (bioPortBase24 port) hChEq
      rPre.1 nPre.1 insPost hNP1 hNP2 (fun i hi => hChPinClean i (hCleanPost i hi))
    exact ⟨fun t ht => (hPxTr t ht).2.2.symm, hPxPost.1, hRef.2.2.2.2.2.1, hPxPost.2,
      hNP3, hNPo3, hNPo2,
      hRef.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.1,
      hRef.2.2.2.2.2.2.2.2.2.2.1, hNPo1,
      hRef.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro prdata w pxInputs insPre insPost b' hPxSch hPxPins hChSch hReadSpec
      pxPostQ rPre rPost nPre nPost
    have hRef := ossBioBus_path1_read_refines_ambaBus px0 hPxIdle addr prdata port off w hDec hAl
      pxInputs hPxSch ch0 hChIdle insPre insPost hChSch b b' bio hReadSpec
    have hPxTr := ossBusNetlistStepEquiv_trace hPxEq px0.toQ aPx0
      (fun k => (pxInputs k).toQ) (6 + w) hPxInv0 hPxRel0 hPxPins
    have hPxPost := ossBusNetlistStepEquiv_postState hPxEq px0.toQ aPx0
      (fun k => (pxInputs k).toQ) (6 + w) hPxInv0 hPxRel0 hPxPins
    rw [show 6 + w + 1 = 7 + w from by omega] at hPxPost
    have ⟨hCleanPre, hCleanPost⟩ := bioChanCleanReadSched_all_clean hChSch
    have ⟨hNP1, hNP2, hNP3⟩ := ossBusNetlistStepEquiv_runBioChan (bioPortBase24 port) hChEq ch0
      aCh0 insPre hChInv0 hChRel0 (fun i hi => hChPinClean i (hCleanPre i hi))
    have ⟨hNPo1, hNPo2, hNPo3⟩ := ossBusNetlistStepEquiv_runBioChan (bioPortBase24 port) hChEq
      rPre.1 nPre.1 insPost hNP1 hNP2 (fun i hi => hChPinClean i (hCleanPost i hi))
    exact ⟨fun t ht => (hPxTr t ht).2.2.symm, hPxPost.1, hRef.2.2.2.2.1, hPxPost.2,
      hNP3, hNPo3, hNPo2,
      hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.1,
      hRef.2.2.2.2.2.2.2.2.2.1, hNPo1, hRef.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Universal (`∀`) Gate-Level Netlist Transfer Seam — Path 2
(`ossBusNetlist_path2_refines_ambaBus`, `<= std3`):** Plugging ANY Tier-1 verified `cecProc`
netlist equivalence for `qOssAhbToAhbSync` (`91` FF) and `qOssAhbToApbBioMux` (`56` FF) transfers
BOTH universal Path 2 write (`store` + `commitOp`) AND universal Path 2 read (`load`) refinement
directly onto the Yosys 0.65 gate-level netlists! -/
theorem ossBusNetlist_path2_refines_ambaBus
    {nSyFF nSyPO nApFF nApPO : Nat}
    (addr : BitVec 32) (port : BioPort) (off : BitVec 12)
    (hDec : decodeBioPort addr = some (port, off)) (hAl : (addr &&& 3#32) = 0#32)
    {syInv : OssAhbToAhbSyncState.qtype.interp → Prop}
    {syPin : OssAhbToAhbSyncIn.qtype.interp → Prop}
    {syProjSt : OssAhbToAhbSyncState.qtype.interp → BitVec nSyFF}
    {syProjOut : OssAhbToAhbSyncOut.qtype.interp → BitVec nSyPO}
    {syNet : BitVec nSyFF → BitVec OssAhbToAhbSyncIn.qtype.size → BitVec nSyFF × BitVec nSyPO}
    {syRmap : Fin nSyFF → Fin nSyFF} {syInvBit : Fin nSyFF → Bool}
    (hSyEq : OssBusNetlistStepEquiv qOssAhbToAhbSync syInv syPin syProjSt syProjOut
      syNet syRmap syInvBit)
    (aSy0 : BitVec nSyFF) (hSyInv0 : syInv ossAhbToAhbSyncResetState.toQ)
    (hSyRel0 : aSy0 = applyRMap syRmap syInvBit (syProjSt ossAhbToAhbSyncResetState.toQ))
    {apInv : OssAhbToApbState.qtype.interp → Prop}
    {apPin : OssAhbToApbBioMuxIn.qtype.interp → Prop}
    {apProjSt : OssAhbToApbState.qtype.interp → BitVec nApFF}
    {apProjOut : OssAhbToApbBioMuxOut.qtype.interp → BitVec nApPO}
    {apNet : BitVec nApFF → BitVec OssAhbToApbBioMuxIn.qtype.size → BitVec nApFF × BitVec nApPO}
    {apRmap : Fin nApFF → Fin nApFF} {apInvBit : Fin nApFF → Bool}
    (hApEq : OssBusNetlistStepEquiv qOssAhbToApbBioMux apInv apPin apProjSt apProjOut
      apNet apRmap apInvBit)
    (stApb0 : OssAhbToApbState) (hApbIdle : stApb0.state_q = 0#3)
    (aAp0 : BitVec nApFF) (hApInv0 : apInv stApb0.toQ)
    (hApRel0 : aAp0 = applyRMap apRmap apInvBit (apProjSt stApb0.toQ))
    (b : AmbaBusState) (bio : BioSystem) :
    -- 1. Universal gate-level Path 2 WRITE transfer (`AmbaBusStep.store` + `commitOp`)
    (∀ (data : BitVec 32) (hprot hmaster : BitVec 4)
      (prdata0 prdata1 prdata2 : QVec (BitVec 32) 16)
      (pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 : BitVec 16),
      pready2.getLsbD (bioPortApbIdx port).toNat = true →
      pslverr2.getLsbD (bioPortApbIdx port).toNat = false →
      ∀ (syncInp3 : OssAhbToAhbSyncIn) (apbInp3 : OssAhbToApbBioMuxIn),
      let syncIn := ossSyncSingleInputs addr data 0#32 1#1 hprot hmaster syncInp3
      let apbIn := ossApbMuxInputs addr data 1#1 hprot prdata0 prdata1 prdata2
        pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 apbInp3
      (∀ t, t ≤ 3 → syPin (syncIn t).toQ) → (∀ t, t ≤ 3 → apPin (apbIn t).toQ) →
      (∀ e ∈ b.wq, !(e.2.sameKey (.write { addr := addr, data := data, strb := 0xF#4 }))) →
      ∀ (bio' : BioSystem) (imemLatch' : BitVec 32) (restartActive' : BitVec 4),
      let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
      let b1 := postWriteBusState b bw
      let b2 : AmbaBusState :=
        { b1 with wq := b.wq, imemLatch := imemLatch', restartActive := restartActive',
                  cfgTainted := b1.cfgTainted || !isModeledBusOp (.write bw) }
      CommitOpSem b1 bio (.write bw) bio' imemLatch' restartActive' →
      (∀ t, t ≤ 3 →
        netOutAt syNet aSy0 (fun k => OssAhbToAhbSyncIn.qtype.pack (syncIn k).toQ) t =
          syProjOut (qOssAhbToAhbSync.outAt ossAhbToAhbSyncResetState.toQ
            (fun k => (syncIn k).toQ) t)) ∧
      (syInv (qOssAhbToAhbSync.stateAt ossAhbToAhbSyncResetState.toQ (fun k => (syncIn k).toQ) 4) ∧
       netStateAt syNet aSy0 (fun k => OssAhbToAhbSyncIn.qtype.pack (syncIn k).toQ) 4 =
         applyRMap syRmap syInvBit (syProjSt
           (qOssAhbToAhbSync.stateAt ossAhbToAhbSyncResetState.toQ
             (fun k => (syncIn k).toQ) 4))) ∧
      (∀ t, t ≤ 3 →
        netOutAt apNet aAp0 (fun k => OssAhbToApbBioMuxIn.qtype.pack (apbIn k).toQ) t =
          apProjOut (qOssAhbToApbBioMux.outAt stApb0.toQ (fun k => (apbIn k).toQ) t)) ∧
      (apInv (qOssAhbToApbBioMux.stateAt stApb0.toQ (fun k => (apbIn k).toQ) 4) ∧
       netStateAt apNet aAp0 (fun k => OssAhbToApbBioMuxIn.qtype.pack (apbIn k).toQ) 4 =
         applyRMap apRmap apInvBit (apProjSt
           (qOssAhbToApbBioMux.stateAt stApb0.toQ (fun k => (apbIn k).toQ) 4))) ∧
      AmbaBusStep (b, bio) (.store bw) (b1, bio) ∧
      AmbaBusStep (b1, bio) .tau (b2, bio')) ∧
    -- 2. Universal gate-level Path 2 READ transfer (`AmbaBusStep.load`)
    (∀ (prdata : BitVec 32) (hprot hmaster : BitVec 4)
      (prdata0 prdata1 prdata2 : QVec (BitVec 32) 16)
      (pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 : BitVec 16),
      prdata2.getD 0#32 (bioPortApbIdx port).toNat = prdata →
      pready2.getLsbD (bioPortApbIdx port).toNat = true →
      pslverr2.getLsbD (bioPortApbIdx port).toNat = false →
      ∀ (syncInp3 : OssAhbToAhbSyncIn) (apbInp3 : OssAhbToApbBioMuxIn) (b' : AmbaBusState),
      let syncIn := ossSyncSingleInputs addr 0#32 prdata 0#1 hprot hmaster syncInp3
      let apbIn := ossApbMuxInputs addr 0#32 0#1 hprot prdata0 prdata1 prdata2
        pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 apbInp3
      (∀ t, t ≤ 3 → syPin (syncIn t).toQ) → (∀ t, t ≤ 3 → apPin (apbIn t).toQ) →
      BioApbReadSpec b bio addr prdata b' →
      (∀ t, t ≤ 3 →
        netOutAt syNet aSy0 (fun k => OssAhbToAhbSyncIn.qtype.pack (syncIn k).toQ) t =
          syProjOut (qOssAhbToAhbSync.outAt ossAhbToAhbSyncResetState.toQ
            (fun k => (syncIn k).toQ) t)) ∧
      (syInv (qOssAhbToAhbSync.stateAt ossAhbToAhbSyncResetState.toQ (fun k => (syncIn k).toQ) 4) ∧
       netStateAt syNet aSy0 (fun k => OssAhbToAhbSyncIn.qtype.pack (syncIn k).toQ) 4 =
         applyRMap syRmap syInvBit (syProjSt
           (qOssAhbToAhbSync.stateAt ossAhbToAhbSyncResetState.toQ
             (fun k => (syncIn k).toQ) 4))) ∧
      (∀ t, t ≤ 3 →
        netOutAt apNet aAp0 (fun k => OssAhbToApbBioMuxIn.qtype.pack (apbIn k).toQ) t =
          apProjOut (qOssAhbToApbBioMux.outAt stApb0.toQ (fun k => (apbIn k).toQ) t)) ∧
      (apInv (qOssAhbToApbBioMux.stateAt stApb0.toQ (fun k => (apbIn k).toQ) 4) ∧
       netStateAt apNet aAp0 (fun k => OssAhbToApbBioMuxIn.qtype.pack (apbIn k).toQ) 4 =
         applyRMap apRmap apInvBit (apProjSt
           (qOssAhbToApbBioMux.stateAt stApb0.toQ (fun k => (apbIn k).toQ) 4))) ∧
      AmbaBusStep (b, bio) (.load addr 32 prdata true) (b', bio)) := by
  constructor
  · intro data hprot hmaster pr0 pr1 pr2 rdy0 rdy1 rdy2 err0 err1 err2 hRdy2 hErr2
      syncInp3 apbInp3 syncIn apbIn hSyP hApP hNoPrior bio' imL' rstA' bw b1 b2 hSem
    have hRef := daricOssBridge_path2_write_refines_ambaBus stApb0 hApbIdle addr data port off
      hDec hAl hprot hmaster pr0 pr1 pr2 rdy0 rdy1 rdy2 err0 err1 err2 hRdy2 hErr2
      syncInp3 apbInp3 b bio hNoPrior bio' imL' rstA' hSem
    have hSyTr := ossBusNetlistStepEquiv_trace hSyEq ossAhbToAhbSyncResetState.toQ aSy0
      (fun k => (syncIn k).toQ) 3 hSyInv0 hSyRel0 hSyP
    have hSyPost := ossBusNetlistStepEquiv_postState hSyEq ossAhbToAhbSyncResetState.toQ aSy0
      (fun k => (syncIn k).toQ) 3 hSyInv0 hSyRel0 hSyP
    have hApTr := ossBusNetlistStepEquiv_trace hApEq stApb0.toQ aAp0
      (fun k => (apbIn k).toQ) 3 hApInv0 hApRel0 hApP
    have hApPost := ossBusNetlistStepEquiv_postState hApEq stApb0.toQ aAp0
      (fun k => (apbIn k).toQ) 3 hApInv0 hApRel0 hApP
    exact ⟨fun t ht => (hSyTr t ht).2.2.symm, hSyPost, fun t ht => (hApTr t ht).2.2.symm, hApPost,
      hRef.2.2.2.2.1, hRef.2.2.2.2.2.1⟩
  · intro prdata hprot hmaster pr0 pr1 pr2 rdy0 rdy1 rdy2 err0 err1 err2 hRd2 hRdy2 hErr2
      syncInp3 apbInp3 b' syncIn apbIn hSyP hApP hReadSpec
    have hRef := daricOssBridge_path2_read_refines_ambaBus stApb0 hApbIdle addr prdata port off
      hDec hAl hprot hmaster pr0 pr1 pr2 rdy0 rdy1 rdy2 err0 err1 err2 hRd2 hRdy2 hErr2
      syncInp3 apbInp3 b b' bio hReadSpec
    have hSyTr := ossBusNetlistStepEquiv_trace hSyEq ossAhbToAhbSyncResetState.toQ aSy0
      (fun k => (syncIn k).toQ) 3 hSyInv0 hSyRel0 hSyP
    have hSyPost := ossBusNetlistStepEquiv_postState hSyEq ossAhbToAhbSyncResetState.toQ aSy0
      (fun k => (syncIn k).toQ) 3 hSyInv0 hSyRel0 hSyP
    have hApTr := ossBusNetlistStepEquiv_trace hApEq stApb0.toQ aAp0
      (fun k => (apbIn k).toQ) 3 hApInv0 hApRel0 hApP
    have hApPost := ossBusNetlistStepEquiv_postState hApEq stApb0.toQ aAp0
      (fun k => (apbIn k).toQ) 3 hApInv0 hApRel0 hApP
    exact ⟨fun t ht => (hSyTr t ht).2.2.symm, hSyPost, fun t ht => (hApTr t ht).2.2.symm, hApPost,
      hRef.2.2.2.2.1⟩

/-! ## 5. Zero-Hypothesis Constructive Non-Vacuity Witness & Axiom Guards (`<= std3`) -/

private theorem updPort_eq {α : Type} (f : BioPort → α) (p : BioPort) (v : α) :
    (fun q => if q = p then v else f q) p = v := by
  dsimp only; split
  · rfl
  · exact absurd rfl ‹_›

private theorem updPort_ne {α : Type} (f : BioPort → α) (p q : BioPort) (v : α) (h : q ≠ p) :
    (fun r => if r = p then v else f r) q = f q := by
  dsimp only; split
  · exact absurd ‹_› h
  · rfl

private theorem mkPath1HwWrite {addr data : BitVec 32} {port : BioPort} {off : BitVec 12}
    {w : Nat} {pxInputs : Nat → Pxbar2x15In} {insPre insPost : List BioChanIn}
    {hw : OssBioBusPath1State} {b : AmbaBusState} {bio bio' : BioSystem}
    {imL' : BitVec 32} {rstA' : BitVec 4}
    (hDec : decodeBioPort addr = some (port, off)) (hAl : (addr &&& 3#32) = 0#32)
    (hPx : PxbarCleanWriteSched addr data 0xF#4 0#2 port w pxInputs)
    (hCh : BioChanCleanWriteSched (hw.channels port).a2a.cmd.read addr data 0xF#4 insPre insPost)
    (hSem :
      let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
      CommitOpSem (postWriteBusState b bw) bio (.write bw) bio' imL' rstA') :
    ∃ hw', OssBioBusPath1HwStep (.write addr data) (hw, b, bio)
      (hw', { postWriteBusState b { addr := addr, data := data, strb := 0xF#4 } with
                wq := b.wq, imemLatch := imL', restartActive := rstA',
                cfgTainted := b.cfgTainted ||
                  !isModeledBusOp (.write { addr := addr, data := data, strb := 0xF#4 }) },
       bio') := by
  let px' := Pxbar2x15State.ofQ
    (qOssPxbar2x15Full.stateAt hw.pxbar.toQ (fun i => (pxInputs i).toQ) (8 + w))
  let ch' := (runBioChan (bioPortBase24 port)
    (runBioChan (bioPortBase24 port) (hw.channels port) insPre).1 insPost).1
  exact ⟨{ pxbar := px'
         , channels := fun p => if p = port then ch' else hw.channels p },
    .write hDec hAl hPx hCh hSem rfl (updPort_eq hw.channels port ch')
      (fun p hp => updPort_ne hw.channels port p ch' hp)⟩

private theorem mkPath1HwRead {addr prdata : BitVec 32} {port : BioPort} {off : BitVec 12}
    {w : Nat} {pxInputs : Nat → Pxbar2x15In} {insPre insPost : List BioChanIn}
    {hw : OssBioBusPath1State} {b b' : AmbaBusState} {bio : BioSystem}
    (hDec : decodeBioPort addr = some (port, off)) (hAl : (addr &&& 3#32) = 0#32)
    (hPx : PxbarCleanReadSched addr prdata 0#2 port w pxInputs)
    (hCh : BioChanCleanReadSched (hw.channels port).a2a.cmd.read addr prdata insPre insPost)
    (hSp : BioApbReadSpec b bio addr prdata b') :
    ∃ hw', OssBioBusPath1HwStep (.read addr) (hw, b, bio) (hw', b', bio) := by
  let px' := Pxbar2x15State.ofQ
    (qOssPxbar2x15Full.stateAt hw.pxbar.toQ (fun i => (pxInputs i).toQ) (7 + w))
  let ch' := (runBioChan (bioPortBase24 port)
    (runBioChan (bioPortBase24 port) (hw.channels port) insPre).1 insPost).1
  exact ⟨{ pxbar := px'
         , channels := fun p => if p = port then ch' else hw.channels p },
    .read hDec hAl hPx hCh hSp rfl (updPort_eq hw.channels port ch')
      (fun p hp => updPort_ne hw.channels port p ch' hp)⟩

private theorem exists_idleBioChans :
    ∃ ch : BioPort → BioChanState, ∀ p, BioChanIdleInv (ch p) := by
  let chDef := BioChanState.ofQ BioChanState.qtype.default
  let rstIn : BioChanIn :=
    { ticks := { tick_sys_clk := 1#1, tick_p_clk := 1#1 }
    , sys_rst := 1#1, p_rst := 1#1, s := axilIdleReq 0#1 0#1
    , prdata := 0#32, pready := 1#1, pslverr := 0#1 }
  refine ⟨fun p =>
    let b := bioPortBase24 p
    (stepBioChannel b (stepBioChannel b (stepBioChannel b chDef rstIn).1 rstIn).1 rstIn).1,
    fun p => (bioChannel_reset_reaches_inv (bioPortBase24 p) chDef
      (axilIdleReq 0#1 0#1) 0#32 1#1 0#1).1⟩

/-- **Zero-Hypothesis Constructive Non-Vacuity Witness (`ossBus_refines_ambaBus_nonvacuous`,
`<= std3`):** Constructively instantiates BOTH `ossBusNetlist_path1_refines_ambaBus` (on
`selfNetStep qOssPxbar2x15Full` `4,892` FF + `selfNetStep (qBioChannel ...)` `2,842` FF) AND
`ossBusNetlist_path2_refines_ambaBus` (on `selfNetStep qOssAhbToAhbSync` `91` FF +
`selfNetStep qOssAhbToApbBioMux` `56` FF) AND the universal `ossBioBus_path1_trace_refines_ambaBus`
across concrete BIO transactions (`SFR_CTRL`, `IMEM0[0]`, `SFR_EVENT_STATUS`, `SFR_RXF0`) —
exercising **BOTH `w = 0` AND `w > 0` (`w = 2, 3, 5`) AND multi-ratio padded `(sys_clk, p_clk)`
schedules (`bioPaddedWrPre`/`bioPaddedWrPost`, `bioPaddedRdPre`/`bioPaddedRdPost`)**! -/
theorem ossBus_refines_ambaBus_nonvacuous :
    let imem0Addr : BitVec 32 := imemWordAddr ⟨0, by decide⟩ 0#10
    let b0 : AmbaBusState :=
      { wq := [], next := 0, pclkCtrlEn := 0#4, pclkSnap := snapOfBio BioSystem.init
      , imemLatch := 0#32, restartActive := 0#4 }
    let ops : List OssBioBusOp :=
      [ .write HW_BIO_SFR_CTRL 1#32, .write imem0Addr 0x0000_0013#32
      , .read HW_BIO_SFR_EVENT_STATUS, .read HW_BIO_SFR_RXF0 ]
    -- 1. Concrete Path 1 (`w = 3, 5` + padded schedules) & Path 2 netlist-seam witnesses
    (∃ b1 b2 bio',
      AmbaBusStep (b0, BioSystem.init)
        (.store { addr := HW_BIO_SFR_CTRL, data := 1#32, strb := 0xF#4 }) (b1, BioSystem.init) ∧
      AmbaBusStep (b1, BioSystem.init) .tau (b2, bio')) ∧
    (∃ b1 b2 bio',
      AmbaBusStep (b0, BioSystem.init)
        (.store { addr := imem0Addr, data := 0x0000_0013#32, strb := 0xF#4 })
        (b1, BioSystem.init) ∧
      AmbaBusStep (b1, BioSystem.init) .tau (b2, bio')) ∧
    (∃ prdata b1,
      AmbaBusStep (b0, BioSystem.init) (.load HW_BIO_SFR_EVENT_STATUS 32 prdata true)
        (b1, BioSystem.init)) ∧
    (∃ prdata b1,
      AmbaBusStep (b0, BioSystem.init) (.load HW_BIO_SFR_RXF0 32 prdata true)
        (b1, BioSystem.init)) ∧
    -- 2. Full 4-op universal Path 1 trace witness (mixing `w = 3, 0, 5, 2` + padded/canon)
    (∃ hw0 hwN bN bioN,
      OssBioBusPath1Idle hw0 ∧ OssBioBusPath1Idle hwN ∧
      OssBioBusPath1HwTrace ops (hw0, b0, BioSystem.init) (hwN, bN, bioN) ∧
      AmbaBusOpTrace ops (b0, BioSystem.init) (bN, bioN)) ∧
    (ossPath1BusAssumptions True True True True True).holds ∧
    (ossPath2BusAssumptions True True True True True).holds ∧
    allOssBusQuirks.length = 9 ∧ allOssSynthPins.length = 20 := by
  intro imem0Addr b0 ops
  rcases exists_idleBioChans with ⟨chInit, hChIdle⟩
  let syDef := OssAhbToAhbSyncIn.ofQ OssAhbToAhbSyncIn.qtype.default
  let apDef := OssAhbToApbBioMuxIn.ofQ OssAhbToApbBioMuxIn.qtype.default
  have hPxSelf := ossBusNetlistStepEquiv_self qOssPxbar2x15Full
  have hSySelf := ossBusNetlistStepEquiv_self qOssAhbToAhbSync
  have hApSelf := ossBusNetlistStepEquiv_self qOssAhbToApbBioMux
  -- Transaction 1: Write `HW_BIO_SFR_CTRL` via Path 1 netlist seam (`w = 3`, padded `(sys, p)`!)
  have hDecCtrl : decodeBioPort HW_BIO_SFR_CTRL = some (.sfr, 0x000#12) := by decide
  have hP1Ctrl := ossBusNetlist_path1_refines_ambaBus HW_BIO_SFR_CTRL .sfr 0x000#12 hDecCtrl rfl
    hPxSelf pxbar2x15ReadyState pxbar2x15ReadyState_idleInv
    (Pxbar2x15State.qtype.pack pxbar2x15ReadyState.toQ) trivial (applyRMap_id _).symm
    (ossBusNetlistStepEquiv_self (qBioChannel (bioPortBase24 .sfr)))
    (chInit .sfr) (hChIdle .sfr) (BioChanState.qtype.pack (chInit .sfr).toQ)
    trivial (applyRMap_id _).symm (fun _ _ => trivial) b0 BioSystem.init
  let bwC : BusWrite := { addr := HW_BIO_SFR_CTRL, data := 1#32, strb := 0xF#4 }
  let b1C := postWriteBusState b0 bwC
  let effC := canonicalCommitWrite b1C BioSystem.init bwC
  let pxIn1 := pxbarCleanWriteInputs HW_BIO_SFR_CTRL 1#32 0xF#4 0#2 .sfr 3
  let chPre1 := bioPaddedWrPre (chInit .sfr).a2a.cmd.read HW_BIO_SFR_CTRL 1#32 0xF#4
  have hW1 := hP1Ctrl.1 1#32 3 pxIn1 chPre1 bioPaddedWrPost
    (pxbarCleanWriteInputs_valid _ _ _ _ _ _) (fun _ _ => trivial)
    (bioChanCleanWriteSched_padded _ _ _ _) (by simp [b0])
    effC.1 effC.2.1 effC.2.2 (canonicalCommitWrite_sem b1C BioSystem.init bwC)
  -- Transaction 2: Write `IMEM0[0]` via Path 2 netlist seam
  have hIm0Al : (imem0Addr &&& 3#32) = 0#32 := (imemWordAddr_props ⟨0, by decide⟩ 0#10).2.1
  have hDecIm0 : decodeBioPort imem0Addr = some (.imem ⟨0, by decide⟩, 0x000#12) := by decide
  have hP2Im0 := ossBusNetlist_path2_refines_ambaBus imem0Addr (.imem ⟨0, by decide⟩) 0x000#12
    hDecIm0 hIm0Al hSySelf (OssAhbToAhbSyncState.qtype.pack ossAhbToAhbSyncResetState.toQ)
    trivial (applyRMap_id _).symm hApSelf
    ossAhbToApbResetState rfl (OssAhbToApbState.qtype.pack ossAhbToApbResetState.toQ)
    trivial (applyRMap_id _).symm b0 BioSystem.init
  let bwI : BusWrite := { addr := imem0Addr, data := 0x0000_0013#32, strb := 0xF#4 }
  let b1I := postWriteBusState b0 bwI
  let effI := canonicalCommitWrite b1I BioSystem.init bwI
  have hW2 := hP2Im0.1 0x0000_0013#32 0#4 0#4 (QVec.ofFn fun _ => 0#32)
    (QVec.ofFn fun _ => 0#32) (QVec.ofFn fun _ => 0#32) 0xFFFF#16 0xFFFF#16 0xFFFF#16
    0#16 0#16 0#16 (by decide) (by decide) syDef apDef (fun _ _ => trivial) (fun _ _ => trivial)
    (by simp [b0]) effI.1 effI.2.1 effI.2.2 (canonicalCommitWrite_sem b1I BioSystem.init bwI)
  -- Transaction 3: Read `HW_BIO_SFR_EVENT_STATUS` chained off Tx 1's REAL stepped netlist states!
  have hDecEv : decodeBioPort HW_BIO_SFR_EVENT_STATUS = some (.sfr, 0x040#12) := by decide
  let px1Q := qOssPxbar2x15Full.stateAt pxbar2x15ReadyState.toQ (fun k => (pxIn1 k).toQ) (8 + 3)
  let px1 := Pxbar2x15State.ofQ px1Q
  let aPx1 := netStateAt (selfNetStep qOssPxbar2x15Full)
    (Pxbar2x15State.qtype.pack pxbar2x15ReadyState.toQ)
    (fun k => Pxbar2x15In.qtype.pack (pxIn1 k).toQ) (8 + 3)
  have hPx1Rel : aPx1 = applyRMap (fun i => i) (fun _ => false)
      (Pxbar2x15State.qtype.pack px1.toQ) := by
    have h := hW1.2.2.2.1; rw [Pxbar2x15State.toQ_ofQ]; exact h
  let ch1 := (runBioChan (bioPortBase24 .sfr)
    (runBioChan (bioPortBase24 .sfr) (chInit .sfr) chPre1).1 bioPaddedWrPost).1
  let aCh1 := (runNetStepList (selfNetStep (qBioChannel (bioPortBase24 .sfr)))
    (runNetStepList (selfNetStep (qBioChannel (bioPortBase24 .sfr)))
      (BioChanState.qtype.pack (chInit .sfr).toQ) (chPre1.map packBioChanIn)).1
    (bioPaddedWrPost.map packBioChanIn)).1
  have hP1Ev := ossBusNetlist_path1_refines_ambaBus HW_BIO_SFR_EVENT_STATUS .sfr 0x040#12 hDecEv rfl
    hPxSelf px1 hW1.2.2.1 aPx1 trivial hPx1Rel
    (ossBusNetlistStepEquiv_self (qBioChannel (bioPortBase24 .sfr)))
    ch1 hW1.2.2.2.2.2.2.2.2.2.2.1 aCh1 trivial hW1.2.2.2.2.2.2.1
    (fun _ _ => trivial) b0 BioSystem.init
  rcases bioApbReadSpec_total b0 BioSystem.init HW_BIO_SFR_EVENT_STATUS with ⟨prEv, bEv, hSpEv⟩
  have hR1 := hP1Ev.2 prEv 5 (pxbarCleanReadInputs HW_BIO_SFR_EVENT_STATUS prEv 0#2 .sfr 5)
    (bioPaddedRdPre ch1.a2a.cmd.read HW_BIO_SFR_EVENT_STATUS prEv) bioPaddedRdPost bEv
    (pxbarCleanReadInputs_valid _ _ _ _ _) (fun _ _ => trivial)
    (bioChanCleanReadSched_padded _ _ _) hSpEv
  -- Transaction 4: Read `HW_BIO_SFR_RXF0` via Path 2 netlist seam
  have hDecRxf : decodeBioPort HW_BIO_SFR_RXF0 = some (.sfr, 0x020#12) := by decide
  have hP2Rxf := ossBusNetlist_path2_refines_ambaBus HW_BIO_SFR_RXF0 .sfr 0x020#12 hDecRxf rfl
    hSySelf (OssAhbToAhbSyncState.qtype.pack ossAhbToAhbSyncResetState.toQ)
    trivial (applyRMap_id _).symm hApSelf
    ossAhbToApbResetState rfl (OssAhbToApbState.qtype.pack ossAhbToApbResetState.toQ)
    trivial (applyRMap_id _).symm b0 BioSystem.init
  rcases bioApbReadSpec_total b0 BioSystem.init HW_BIO_SFR_RXF0 with ⟨prRxf, bRxf, hSpRxf⟩
  have hR2 := hP2Rxf.2 prRxf 0#4 0#4 (QVec.ofFn fun _ => 0#32) (QVec.ofFn fun _ => 0#32)
    (QVec.ofFn fun _ => prRxf) 0xFFFF#16 0xFFFF#16 0xFFFF#16 0#16 0#16 0#16
    (by rw [qvec_getD_ofFn 0#32 _ ⟨(bioPortApbIdx .sfr).toNat, (bioPortApbIdx .sfr).isLt⟩])
    (by decide) (by decide) syDef apDef bRxf (fun _ _ => trivial) (fun _ _ => trivial) hSpRxf
  -- Full 4-op universal Path 1 trace genuinely stepping `qOssPxbar2x15Full.stateAt` across all 4!
  let hw0 : OssBioBusPath1State := { pxbar := pxbar2x15ReadyState, channels := chInit }
  let b2C : AmbaBusState :=
    { b1C with wq := b0.wq, imemLatch := effC.2.1, restartActive := effC.2.2,
               cfgTainted := b0.cfgTainted || !isModeledBusOp (.write bwC) }
  rcases mkPath1HwWrite hDecCtrl rfl (pxbarCleanWriteInputs_valid _ _ _ _ _ 3)
      (bioChanCleanWriteSched_padded (hw0.channels .sfr).a2a.cmd.read HW_BIO_SFR_CTRL 1#32 0xF#4)
      (canonicalCommitWrite_sem b1C BioSystem.init bwC) with ⟨hw1, hStep1⟩
  let b1Im := postWriteBusState b2C bwI
  let effIm := canonicalCommitWrite b1Im effC.1 bwI
  let b2Im : AmbaBusState :=
    { b1Im with wq := b2C.wq, imemLatch := effIm.2.1, restartActive := effIm.2.2,
                cfgTainted := b2C.cfgTainted || !isModeledBusOp (.write bwI) }
  rcases mkPath1HwWrite hDecIm0 hIm0Al (pxbarCleanWriteInputs_valid _ _ _ _ _ 0)
      (bioChanCleanWriteSched_canon (hw1.channels (.imem ⟨0, by decide⟩)).a2a.cmd.read
        imem0Addr 0x0000_0013#32 0xF#4)
      (canonicalCommitWrite_sem b1Im effC.1 bwI) with ⟨hw2, hStep2⟩
  rcases bioApbReadSpec_total b2Im effIm.1 HW_BIO_SFR_EVENT_STATUS with ⟨prE3, b3E, hSp3⟩
  rcases mkPath1HwRead hDecEv rfl (pxbarCleanReadInputs_valid _ _ _ _ 5)
      (bioChanCleanReadSched_padded (hw2.channels .sfr).a2a.cmd.read HW_BIO_SFR_EVENT_STATUS prE3)
      hSp3 with ⟨hw3, hStep3⟩
  rcases bioApbReadSpec_total b3E effIm.1 HW_BIO_SFR_RXF0 with ⟨prR4, b4R, hSp4⟩
  rcases mkPath1HwRead hDecRxf rfl (pxbarCleanReadInputs_valid _ _ _ _ 2)
      (bioChanCleanReadSched_canon (hw3.channels .sfr).a2a.cmd.read HW_BIO_SFR_RXF0 prR4)
      hSp4 with ⟨hw4, hStep4⟩
  have hHwTr : OssBioBusPath1HwTrace ops (hw0, b0, BioSystem.init) (hw4, b4R, effIm.1) :=
    .cons hStep1 (.cons hStep2 (.cons hStep3 (.cons hStep4 (.nil _))))
  have hIdle0 : OssBioBusPath1Idle hw0 := ⟨pxbar2x15ReadyState_idleInv, hChIdle⟩
  have ⟨hIdle4, _, hBusTr⟩ :=
    ossBioBus_path1_trace_refines_ambaBus hIdle0 (by simp [b0]) hHwTr
  exact ⟨⟨b1C, { b1C with wq := [], imemLatch := effC.2.1, restartActive := effC.2.2,
                          cfgTainted := b1C.cfgTainted || !isModeledBusOp (.write bwC) }, effC.1,
      hW1.2.2.2.2.2.2.2.2.2.2.2.2.1, hW1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨b1I, { b1I with wq := [], imemLatch := effI.2.1, restartActive := effI.2.2,
                     cfgTainted := b1I.cfgTainted || !isModeledBusOp (.write bwI) }, effI.1,
      hW2.2.2.2.2.1, hW2.2.2.2.2.2⟩,
    ⟨prEv, bEv, hR1.2.2.2.2.2.2.2.2.2.2.2.2⟩, ⟨prRxf, bRxf, hR2.2.2.2.2⟩,
    ⟨hw0, hw4, b4R, effIm.1, hIdle0, hIdle4, hHwTr, hBusTr⟩,
    ossPath1BusAssumptions_holds trivial trivial trivial trivial trivial,
    ossPath2BusAssumptions_holds trivial trivial trivial trivial trivial,
    allOssBusQuirks_count, allOssSynthPins_count⟩

end

/-! ## 6. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.ossBioBus_path1_write_refines_ambaBus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ossBioBus_path1_write_refines_ambaBus

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.ossBioBus_path1_read_refines_ambaBus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ossBioBus_path1_read_refines_ambaBus

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.ossBioBus_path1_trace_refines_ambaBus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ossBioBus_path1_trace_refines_ambaBus

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.daricOssBridge_path2_write_refines_ambaBus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms daricOssBridge_path2_write_refines_ambaBus

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.daricOssBridge_path2_read_refines_ambaBus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms daricOssBridge_path2_read_refines_ambaBus

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.ossBusNetlist_path1_refines_ambaBus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ossBusNetlist_path1_refines_ambaBus

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.ossBusNetlist_path2_refines_ambaBus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ossBusNetlist_path2_refines_ambaBus

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.ossBus_refines_ambaBus_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ossBus_refines_ambaBus_nonvacuous

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
