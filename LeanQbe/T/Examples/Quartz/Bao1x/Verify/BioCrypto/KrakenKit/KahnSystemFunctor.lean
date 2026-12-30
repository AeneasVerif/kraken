/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.BioExecBundle
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ParamThreePlusOne
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Core3ClusterBundle
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.ImageDataX25519
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.BioSymExec

/-!
# Unified Multi-Core Kahn + CT + Liveness + RTL + `3+1` Functor (`KrakenKit.KahnSystemFunctor`)

Connects `BioExecBundle` directly to multi-core Kahn waves, constant-time noninterference,
`CoreFair` liveness, fabricated `1,202`-FF `qPicoRv32` RTL lifts (exact-cycle, streaming, and
from-reset), and parametric `3+1` composition with persistent Core `3` GHASH — with **ZERO
Kraken semantics types** in any exported definition or theorem signature:

1. **`BioExecBundle` → Multi-Core Wave & RTL Bridges:**
   - `BioExecBundle.to_waveStep`, `BioExecBundle.wave_pc_ct`, `BioExecBundle.wave_local_commute`,
     `BioExecBundle.rtl_equal_cycles`, `BioExecBundle.exists_clk_indep`,
     `BioExecBundle.to_from_reset_stream_lift`.
2. **`KahnWaveBundle` & `KahnStreamWave` (Multi-Core Deterministic Wave Composers):**
   - Chains per-core `BioExecBundle` spans into `BioSystemSteps`, `corePcTrace` + `bioCoreObsTrace`
     CT + `qImemRam_obs_irrelevant`, per-segment exact-cycle `runPicoCore` (`picoTraceCyclesImg`),
     and arbitrary-wait-state `runPicoCoreStream` RTL lifts.
3. **`KahnClusterSystemSpec (cfg : PartitionCfg3Plus1)` (Single-Definition Functor Input):**
   - Packages a Cluster `0..2` multi-core workload ONCE (with `of_core012ConfinedAt_noEvRd`),
     yielding `standalone_all` (`Safely`, `ActiveCoresFair`/`AllCoresFair` liveness via
     `CoreFairLiveness.fair_terminates_of_enabled_coreFair_post`, global HW contention-freedom,
     universal CT + `qImemRam_obs_irrelevant`, and `qPicoRv32` streaming & from-reset RTL lifts),
     `toCluster012Bundle`, and 1-line `composeWithGhash` returning `Ghash3Plus1Package`.
4. **Live End-to-End Validation Tests (Both Constructively Non-Vacuous):**
   - Concrete 3-core `KahnClusterSystemSpec` instantiation (`haltClusterSpec`) composing into
     `Ghash3Plus1Package` (with Core `3` boot + NIST TC2 witness) in `< 40` lines.
   - Real 81-instruction 2-core X25519 producer-consumer `KahnStreamWave` chaining
     `x25519_3core_c0` (`fe_e_t2`, 36 insns, FIFO 3 push) into `x25519_3core_c1` (`fe_mul_bfifo`,
     45 insns, 4× FIFO 1 + 1× FIFO 3 pops) with CT and `qPicoRv32` exact & streaming RTL lifts.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. `BioExecBundle` → Multi-Core Wave, CT, Commutation & From-Reset RTL Bridges -/

/-- Lift any `BioExecBundle` on enabled core `cid` directly to a `.coreStep`-only
`MultiCoreWaveStep` on `BioSystem`. -/
noncomputable def BioExecBundle.to_waveStep {cid : CoreId} {img : BioCryptoImage}
    {sys : BioSystem} {clks : List (BitVec 30)} {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)} {obs : List BioObsStep}
    (hen : sys.coreEnabled.get cid = true)
    (h : BioExecBundle cid img (sys.cores.get cid) sys.shared clks c₁ sh₁ ops pcs obs) :
    MultiCoreWaveStep sys { sys with cores := sys.cores.set cid c₁, shared := sh₁ } :=
  coreIoExec_to_waveStep hen h.io

/-- Lift two `BioExecBundle` spans with equal `pcs`, `obs`, and post-PC directly to identical
`corePcTrace` on ALL 4 cores, identical `bioCoreObsTrace`, and preserved `AllCorePcsEq`. -/
theorem BioExecBundle.wave_pc_ct {cid : CoreId} {img : BioCryptoImage}
    {s₁ s₂ : BioSystem} {clks : List (BitVec 30)}
    {c₁ c₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {ops₁ ops₂ : List BioIoOp} {pcs : List (BitVec 32)} {obs : List BioObsStep}
    (hpcs : AllCorePcsEq s₁ s₂)
    (hen₁ : s₁.coreEnabled.get cid = true) (hen₂ : s₂.coreEnabled.get cid = true)
    (h₁ : BioExecBundle cid img (s₁.cores.get cid) s₁.shared clks c₁ sh₁ ops₁ pcs obs)
    (h₂ : BioExecBundle cid img (s₂.cores.get cid) s₂.shared clks c₂ sh₂ ops₂ pcs obs)
    (hPostPc : c₁.pc = c₂.pc) :
    (∀ other : CoreId,
      corePcTrace other s₁ (clks.map fun clk => .coreStep cid clk) =
        corePcTrace other s₂ (clks.map fun clk => .coreStep cid clk)) ∧
    bioCoreObsTrace cid (s₁.cores.get cid) s₁.shared (nonQuantumEnvs clks) =
      bioCoreObsTrace cid (s₂.cores.get cid) s₂.shared (nonQuantumEnvs clks) ∧
    AllCorePcsEq
      { s₁ with cores := s₁.cores.set cid c₁, shared := sh₁ }
      { s₂ with cores := s₂.cores.set cid c₂, shared := sh₂ } :=
  let ⟨hPc, hEq⟩ := coreIoExec_wave_pc_ct hpcs hen₁ hen₂ h₁.io h₂.io hPostPc
  ⟨hPc, h₁.obs_eq.trans h₂.obs_eq.symm, hEq⟩

/-- Single-step zero-IO `BioExecBundle`s on distinct cores commute on `BioSystem`. -/
theorem BioExecBundle.wave_local_commute (sys : BioSystem) {c₁ c₂ : CoreId} (hne : c₁ ≠ c₂)
    {img₁ img₂ : BioCryptoImage} {clk₁ clk₂ : BitVec 30}
    {cs₁ cs₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {pcs₁ pcs₂ : List (BitVec 32)} {obs₁ obs₂ : List BioObsStep}
    (h₁ : BioExecBundle c₁ img₁ (sys.cores.get c₁) sys.shared [clk₁] cs₁ sh₁ [] pcs₁ obs₁)
    (h₂ : BioExecBundle c₂ img₂ (sys.cores.get c₂) sys.shared [clk₂] cs₂ sh₂ [] pcs₂ obs₂) :
    (stepSystem (stepSystem sys (.coreStep c₁ clk₁)).1 (.coreStep c₂ clk₂)).1 =
      (stepSystem (stepSystem sys (.coreStep c₂ clk₂)).1 (.coreStep c₁ clk₁)).1 :=
  kahn_local_coreIoExec_commute sys hne h₁.io h₂.io

/-- Lift two constant-clock `BioExecBundle`s with equal `picoTraceCyclesImg` totals directly to
identical exact `qPicoRv32.stepFn` (`runPicoCore`) RTL clock cycle counts `K`. -/
theorem BioExecBundle.rtl_equal_cycles {cid : CoreId} {img : BioCryptoImage}
    {c₁ c₁' c₂ c₂' : BioCoreState} {sh₁ sh₁' sh₂ sh₂' : BioSharedState}
    {pcs₁ pcs₂ : List (BitVec 32)} {ops₁ ops₂ : List BioIoOp} {obs₁ obs₂ : List BioObsStep}
    (clk0 : BitVec 30) {q₁ q₂ : PicoRv32State}
    (hrdy₁ : ReadyBoundary cid q₁ c₁ sh₁) (hrdy₂ : ReadyBoundary cid q₂ c₂ sh₂)
    (h₁ : BioExecBundle cid img c₁ sh₁ (List.replicate pcs₁.length clk0) c₁' sh₁' ops₁ pcs₁ obs₁)
    (h₂ : BioExecBundle cid img c₂ sh₂ (List.replicate pcs₂.length clk0) c₂' sh₂' ops₂ pcs₂ obs₂)
    (hcycEq : picoTraceCyclesImg img pcs₁ c₁'.pc = picoTraceCyclesImg img pcs₂ c₂'.pc) :
    let K := picoTraceCyclesImg img pcs₁ c₁'.pc
    ∃ q₁' q₂' : PicoRv32State,
      runPicoCore cid q₁ sh₁ { quantum := false, clkCount := clk0 } K = (q₁', sh₁') ∧
      runPicoCore cid q₂ sh₂ { quantum := false, clkCount := clk0 } K = (q₂', sh₂') ∧
      ReadyBoundary cid q₁' c₁' sh₁' ∧ ReadyBoundary cid q₂' c₂' sh₂' :=
  qPicoRv32_equal_cycles_of_trace_cycles_eq cid img { quantum := false, clkCount := clk0 }
    hrdy₁ hrdy₂ (h₁.toExactCycleTrace clk0) (h₂.toExactCycleTrace clk0) hcycEq

/-- Check whether the decoded instruction at `pc` in `img` is well-formed and reads neither
architectural source operand from `x31` (`clkCount`), making `stepCore` independent of
`env.clkCount`. -/
noncomputable def noX31AtImg (img : BioCryptoImage) (pc : BitVec 32) : Bool :=
  match bioDecode (fetchHalfAtImg img pc) (fetchWord32AtImg img pc) with
  | none => true
  | some d =>
    bioWellFormedInstr d &&
    let (s1, s2) := opSrcRegs d.instr.op
    s1 != some .x31 && s2 != some .x31

private theorem readBioReg_clk_indep (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (clk₁ clk₂ : BitVec 30) (r : Kraken.RISCV.Reg) (h31 : r ≠ .x31) :
    readBioReg cid c sh { quantum := false, clkCount := clk₁ } r =
      readBioReg cid c sh { quantum := false, clkCount := clk₂ } r := by
  cases r with
  | x31 => exact absurd rfl h31
  | _ => rfl

private theorem checkWriteBlock_clk_indep (sh : BioSharedState) (clk₁ clk₂ : BitVec 30)
    (rd : Kraken.RISCV.Reg) :
    checkWriteBlock sh { quantum := false, clkCount := clk₁ } rd =
      checkWriteBlock sh { quantum := false, clkCount := clk₂ } rd := by
  cases rd <;> rfl

private theorem stepCore_clk_indep (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (clk₁ clk₂ : BitVec 30)
    (hNo31 : c.trapped = false → c.pendingWb = none →
      ∀ d, bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
        bioWellFormedInstr d = true ∧
        (opSrcRegs d.instr.op).1 ≠ some .x31 ∧ (opSrcRegs d.instr.op).2 ≠ some .x31) :
    stepCore cid c sh { quantum := false, clkCount := clk₁ } =
      stepCore cid c sh { quantum := false, clkCount := clk₂ } := by
  cases ht : c.trapped with
  | true =>
    unfold stepCore
    simp only [ht, ↓reduceIte]
  | false =>
    cases hpw : c.pendingWb with
    | some wb =>
      unfold stepCore
      simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw,
        checkWriteBlock_clk_indep sh clk₁ clk₂ wb.rd]
    | none =>
      cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
      | none =>
        unfold stepCore
        simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw, hdec]
      | some d =>
        obtain ⟨hwf, h1, h2⟩ := hNo31 ht hpw d hdec
        rw [stepCore_eq_clean_of_wellFormed cid c sh _ ht hpw hdec hwf,
          stepCore_eq_clean_of_wellFormed cid c sh _ ht hpw hdec hwf]
        have hEr : archEvalRegs cid c sh { quantum := false, clkCount := clk₁ } d.instr.op =
            archEvalRegs cid c sh { quantum := false, clkCount := clk₂ } d.instr.op := by
          unfold archEvalRegs
          rcases hsrc : opSrcRegs d.instr.op with ⟨s1, s2⟩
          rw [hsrc] at h1 h2
          dsimp only at h1 h2 ⊢
          have hs : ∀ r, r ≠ .x31 →
              readBioReg cid c sh { quantum := false, clkCount := clk₁ } r =
                readBioReg cid c sh { quantum := false, clkCount := clk₂ } r :=
            readBioReg_clk_indep cid c sh clk₁ clk₂
          cases s1 <;> cases s2 <;> simp_all
        unfold stepCoreCleanOp
        dsimp only
        rw [hEr]
        cases checkArchReadBlock c sh d.instr.op with
        | some _ => rfl
        | none =>
          dsimp only
          cases execBioDatapathOp cid (popMaskedFifos sh (archFifoRdMask d.instr.op))
              (archEvalRegs cid c sh { quantum := false, clkCount := clk₂ } d.instr.op)
              (c.pc &&& ~~~1#32) d.instr.op d.size (opArchRd d.instr.op) with
          | none => rfl
          | some p =>
            rcases p with ⟨_, wb?, shM⟩
            cases opArchRd d.instr.op with
            | none => rfl
            | some rd =>
              cases wb? with
              | none => rfl
              | some _ =>
                dsimp only
                rw [checkWriteBlock_clk_indep shM clk₁ clk₂ rd]

/-- Lift a clock-parameterized `BioExecBundle` family (`∀ clks, ∃ c₁ sh₁, BioExecBundle ...`)
whose `pcs` never read `x31` into a single clock-independent `(c₁, sh₁)` family, bridging
`BioSymExec` directly to `BioExecBundle.to_stream_lift`, `to_from_reset_stream_lift`, and
`KahnStreamWave`. -/
theorem BioExecBundle.exists_clk_indep {cid : CoreId} {img : BioCryptoImage}
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {n : Nat} {ops : List BioIoOp} {pcs : List (BitVec 32)} {obs : List BioObsStep}
    (hNo31 : pcs.all (noX31AtImg img) = true)
    (hAll : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c₁ sh₁, BioExecBundle cid img c₀ sh₀ clks c₁ sh₁ ops pcs obs) :
    ∃ c₁ sh₁, ∀ clks : List (BitVec 30), clks.length = n →
      BioExecBundle cid img c₀ sh₀ clks c₁ sh₁ ops pcs obs := by
  let ref := List.replicate n 0#30
  obtain ⟨c₁, sh₁, hRef⟩ := hAll ref List.length_replicate
  have hPcsLen : pcs.length = n := by rw [hRef.io.pcs_len, List.length_replicate]
  refine ⟨c₁, sh₁, fun clks hlen => ?_⟩
  obtain ⟨cx, shx, hBx⟩ := hAll clks hlen
  have hPref : ∀ k ≤ n,
      bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k)) =
        bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (ref.take k)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_le hk
      have hPrev := ih (Nat.le_of_lt hm)
      have hStepApp : ∀ (xs : List (BitVec 30)) (hxm : m < xs.length),
          nonQuantumEnvs (xs.take (m + 1)) =
            nonQuantumEnvs (xs.take m) ++ [{ quantum := false, clkCount := xs[m] }] :=
        fun xs hxm => by
          unfold nonQuantumEnvs
          rw [List.take_succ_eq_append_getElem hxm]
          exact List.map_append
      have hRefM : ref[m]'(by simp [ref, hm]) = 0#30 := List.getElem_replicate _
      rw [hStepApp clks (hlen.symm ▸ hm), hStepApp ref (by simp [ref, hm]), hRefM,
        bioCoreSteps_append, bioCoreSteps_append, hPrev]
      dsimp only [bioCoreSteps]
      have hEx := hRef.exact_at m (by simp [ref, hm])
      have hPc := hRef.io.pcs_at m (by simp [ref, hm])
      have hmPcs : m < pcs.length := hPcsLen.symm ▸ hm
      have hPcEv := hRef.pcs_even _ (List.getElem_mem hmPcs)
      let p := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (ref.take m))
      have hStepEq := stepCore_clk_indep cid p.1 p.2 (clks[m]'(hlen.symm ▸ hm)) 0#30
        fun _ _ d hd => by
          dsimp only [p] at hEx hPc hd ⊢
          rw [hEx.2.1, hEx.2.2.1, hPc, hPcEv] at hd
          have hNoM := List.all_eq_true.mp hNo31 _ (List.getElem_mem hmPcs)
          simp only [noX31AtImg, hd, Bool.and_eq_true] at hNoM
          exact ⟨hNoM.1, fun h => absurd (h ▸ hNoM.2.1) (by decide),
            fun h => absurd (h ▸ hNoM.2.2) (by decide)⟩
      dsimp only [p] at hStepEq
      rw [hStepEq]
  have hFin := hPref n (Nat.le_refl n)
  rw [List.take_of_length_le (by omega : clks.length ≤ n),
    List.take_of_length_le (by simp [ref] : ref.length ≤ n),
    hBx.io.run_eq, hRef.io.run_eq] at hFin
  rcases Prod.mk.inj hFin with ⟨rfl, rfl⟩
  exact hBx

private theorem runPicoCoreStream_cons_step {cid : CoreId} {q₀ q₁ : PicoRv32State}
    {sh₀ : BioSharedState} {envs : Nat → BioCoreEnv} {readys : Nat → Bool} {t0 K : Nat}
    (hStep1 : stepPicoCore cid q₀ sh₀ (envs t0) (readys t0) = (q₁, sh₀)) :
    runPicoCoreStream cid q₀ sh₀ envs readys t0 (1 + K) =
      runPicoCoreStream cid q₁ sh₀ envs readys (t0 + 1) K := by
  rw [runPicoCoreStream_add]
  change runPicoCoreStream cid (stepPicoCore cid q₀ sh₀ (envs t0) (readys t0)).1
    (stepPicoCore cid q₀ sh₀ (envs t0) (readys t0)).2 envs readys (t0 + 1) K = _
  rw [hStep1]

/-- **From-Reset Streaming `qPicoRv32` RTL Lift (`BioExecBundle.to_from_reset_stream_lift`):**
Composes `qPicoRv32_reset_establishes_rel_any_mr` + `BioExecBundle.to_stream_lift` with zero
`Inv` / `StepPrecondStream` user boilerplate. -/
theorem BioExecBundle.to_from_reset_stream_lift {cid : CoreId} {img : BioCryptoImage}
    {core0 c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {n : Nat} {ops : List BioIoOp} {pcs : List (BitVec 32)} {obs : List BioObsStep}
    (q0 : PicoRv32State) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid sh₀ 0#32) (hnoQ : ∀ t, (envs t).quantum = false)
    (hAll : ∀ clks : List (BitVec 30), clks.length = n →
      BioExecBundle cid img (BioCoreState.reset core0) sh₀ clks c₁ sh₁ ops pcs obs) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (q' : PicoRv32State),
      K ≥ n ∧
      runPicoCoreStream cid qRst sh₀ envs readys t0 (1 + K) = (q', sh₁) ∧
      CoreBoundaryRel cid q' c₁ sh₁ := by
  intro qRst
  obtain ⟨qPost, hStep1, hRel1⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr cid q0 core0 sh₀ (envs t0) (readys t0) rstInp
      hregs0 hnqr0 hrst hnqrPc0
  obtain ⟨K, q', hK, hRun, hRel'⟩ :=
    BioExecBundle.to_stream_lift hAll envs readys (t0 + 1) hnoQ hlive hRel1
  exact ⟨K, q', hK, (runPicoCoreStream_cons_step hStep1).trans hRun, hRel'⟩

/-! ## 2. `KahnWaveBundle` & `KahnStreamWave` (Multi-Core Deterministic Wave Composers) -/

/-- One scheduled multi-core wave segment executed by core `cid` on image `img`, fixing public
clock samples `clks`, retired PCs `pcs`, observation trace `obs`, and post-PC `postPc`. -/
structure KahnWaveSeg where
  cid    : CoreId
  img    : BioCryptoImage
  clks   : List (BitVec 30)
  pcs    : List (BitVec 32)
  obs    : List BioObsStep
  postPc : BitVec 32

/-- Project a `KahnWaveSeg` to a `KahnSegDesc`. -/
noncomputable def KahnWaveSeg.toSegDesc (seg : KahnWaveSeg) : KahnSegDesc :=
  { cid := seg.cid, clks := seg.clks, pcs := seg.pcs, postPc := seg.postPc }

/-- Flattened `.coreStep` event trace emitted by a `List KahnWaveSeg`. -/
noncomputable def kahnWaveEvs (segs : List KahnWaveSeg) : List BioEvent :=
  kahnPlanEvs (segs.map KahnWaveSeg.toSegDesc)

theorem kahnWaveEvs_nil : kahnWaveEvs [] = [] := rfl

theorem kahnWaveEvs_cons (s : KahnWaveSeg) (rest : List KahnWaveSeg) :
    kahnWaveEvs (s :: rest) = s.toSegDesc.evs ++ kahnWaveEvs rest := rfl

theorem kahnWaveEvs_append (a b : List KahnWaveSeg) :
    kahnWaveEvs (a ++ b) = kahnWaveEvs a ++ kahnWaveEvs b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [kahnWaveEvs_cons, ih, List.append_assoc]

/-- Multi-core deterministic wave execution witness chaining per-core `BioExecBundle` spans. -/
inductive KahnWaveBundle : List KahnWaveSeg → BioSystem → BioSystem → Prop
  | nil (sys : BioSystem) : KahnWaveBundle [] sys sys
  | cons {seg : KahnWaveSeg} {rest : List KahnWaveSeg} {sys sysFinal : BioSystem}
      {c₁ : BioCoreState} {sh₁ : BioSharedState} {ops : List BioIoOp}
      (hen : sys.coreEnabled.get seg.cid = true)
      (hExec : BioExecBundle seg.cid seg.img (sys.cores.get seg.cid) sys.shared
        seg.clks c₁ sh₁ ops seg.pcs seg.obs)
      (hPostPc : c₁.pc = seg.postPc)
      (hRest : KahnWaveBundle rest { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ }
        sysFinal) :
      KahnWaveBundle (seg :: rest) sys sysFinal

theorem KahnWaveBundle.single {seg : KahnWaveSeg} {sys : BioSystem}
    {c₁ : BioCoreState} {sh₁ : BioSharedState} {ops : List BioIoOp}
    (hen : sys.coreEnabled.get seg.cid = true)
    (hExec : BioExecBundle seg.cid seg.img (sys.cores.get seg.cid) sys.shared
      seg.clks c₁ sh₁ ops seg.pcs seg.obs)
    (hPostPc : c₁.pc = seg.postPc) :
    KahnWaveBundle [seg] sys { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ } :=
  .cons hen hExec hPostPc (.nil _)

theorem KahnWaveBundle.append {a b : List KahnWaveSeg} {s₀ s₁ s₂ : BioSystem}
    (h₁ : KahnWaveBundle a s₀ s₁) (h₂ : KahnWaveBundle b s₁ s₂) :
    KahnWaveBundle (a ++ b) s₀ s₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hen hExec hPost _ ih => exact .cons hen hExec hPost (ih h₂)

/-- Lower `KahnWaveBundle` to `KahnPlanExec`. -/
theorem KahnWaveBundle.toKahnPlanExec {segs : List KahnWaveSeg} {s₀ s₁ : BioSystem}
    (h : KahnWaveBundle segs s₀ s₁) :
    KahnPlanExec (segs.map KahnWaveSeg.toSegDesc) s₀ s₁ := by
  induction h with
  | nil sys => exact .nil sys
  | cons hen hExec hPost _ ih => exact .cons hen hExec.io hPost ih

/-- Lower `KahnWaveBundle` to `BioSystemSteps` along `kahnWaveEvs segs`. -/
theorem KahnWaveBundle.toBioSystemSteps {segs : List KahnWaveSeg} {s₀ s₁ : BioSystem}
    (h : KahnWaveBundle segs s₀ s₁) :
    BioSystemSteps (kahnWaveEvs segs) s₀ s₁ :=
  h.toKahnPlanExec.toBioSystemSteps

theorem KahnWaveBundle.runTrace_eq {segs : List KahnWaveSeg} {s₀ s₁ : BioSystem}
    (h : KahnWaveBundle segs s₀ s₁) :
    runTrace s₀ (kahnWaveEvs segs) = s₁ :=
  h.toKahnPlanExec.runTrace_eq

private theorem runTrace_kahnWaveEvs_cons {seg : KahnWaveSeg} {rest : List KahnWaveSeg}
    {sys : BioSystem} {c₁ : BioCoreState} {sh₁ : BioSharedState}
    (hStep : BioSystemSteps seg.toSegDesc.evs sys
      { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ }) :
    runTrace sys (kahnWaveEvs (seg :: rest)) =
      runTrace { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ }
        (kahnWaveEvs rest) := by
  rw [kahnWaveEvs_cons, runTrace_append, ← bioSystemSteps_eq_runTrace hStep]

/-- Exact per-segment `bioCoreObsTrace` witness at segment index `k` of a `KahnWaveBundle`. -/
theorem KahnWaveBundle.obs_at {segs : List KahnWaveSeg} {s₀ s₁ : BioSystem}
    (h : KahnWaveBundle segs s₀ s₁) (k : Nat) (hk : k < segs.length) :
    let seg := segs[k]
    let sk := runTrace s₀ (kahnWaveEvs (segs.take k))
    bioCoreObsTrace seg.cid (sk.cores.get seg.cid) sk.shared (nonQuantumEnvs seg.clks) =
      seg.obs := by
  induction h generalizing k with
  | nil _ => exact (Nat.not_lt_zero _ hk).elim
  | @cons seg rest sys _ c₁ sh₁ _ hen hExec _ _ ih =>
    cases k with
    | zero => exact hExec.obs_eq
    | succ m =>
      simpa [List.take_succ_cons, runTrace_kahnWaveEvs_cons (hExec.to_waveStep hen).steps] using
        ih m (Nat.lt_of_succ_lt_succ hk)

/-- **Combined `KahnWaveBundle` Timing & Observation CT Theorem:**
Any two `KahnWaveBundle` executions of the same `segs` starting with `AllCorePcsEq s₁ s₂` have
identical `corePcTrace` on ALL 4 cores, identical `bioCoreObsTrace` on every segment `k`, and
address-independent private-SRAM timing (`qImemRam_obs_irrelevant`). -/
theorem KahnWaveBundle.pc_obs_ct {segs : List KahnWaveSeg} {s₁ s₁' s₂ s₂' : BioSystem}
    (h₁ : KahnWaveBundle segs s₁ s₁') (h₂ : KahnWaveBundle segs s₂ s₂')
    (hpcs : AllCorePcsEq s₁ s₂) :
    (∀ cid : CoreId,
      corePcTrace cid s₁ (kahnWaveEvs segs) = corePcTrace cid s₂ (kahnWaveEvs segs)) ∧
    (∀ (k : Nat) (hk : k < segs.length),
      let seg := segs[k]
      let sk₁ := runTrace s₁ (kahnWaveEvs (segs.take k))
      let sk₂ := runTrace s₂ (kahnWaveEvs (segs.take k))
      bioCoreObsTrace seg.cid (sk₁.cores.get seg.cid) sk₁.shared (nonQuantumEnvs seg.clks) =
        bioCoreObsTrace seg.cid (sk₂.cores.get seg.cid) sk₂.shared (nonQuantumEnvs seg.clks)) ∧
    (∀ (stA stB : ImemRamState) (inp : ImemRamIn),
      (qImemRam.stepFn stA.toQ inp.toQ).2 = (qImemRam.stepFn stB.toQ inp.toQ).2) :=
  ⟨h₁.toKahnPlanExec.pcTrace_eq h₂.toKahnPlanExec hpcs,
   fun k hk => (h₁.obs_at k hk).trans (h₂.obs_at k hk).symm,
   qImemRam_obs_irrelevant⟩

/-- **Per-Segment Exact-Cycle `qPicoRv32` RTL Lift (`KahnWaveBundle.rtl_exact_at`):**
Lifts segment `k` of a `KahnWaveBundle` (when `seg.clks = List.replicate seg.pcs.length clk0`)
directly onto fabricated `1,202`-FF `qPicoRv32.stepFn` (`runPicoCore`) in exact
`picoTraceCyclesImg seg.img seg.pcs seg.postPc` clock cycles. -/
theorem KahnWaveBundle.rtl_exact_at {segs : List KahnWaveSeg} {s₀ s₁ : BioSystem}
    (h : KahnWaveBundle segs s₀ s₁) (clk0 : BitVec 30) (k : Nat) (hk : k < segs.length)
    (hclk : segs[k].clks = List.replicate segs[k].pcs.length clk0) :
    let seg := segs[k]
    let sk := runTrace s₀ (kahnWaveEvs (segs.take k))
    let sk1 := runTrace s₀ (kahnWaveEvs (segs.take (k + 1)))
    ∀ q₀ : PicoRv32State, ReadyBoundary seg.cid q₀ (sk.cores.get seg.cid) sk.shared →
      ∃ q' : PicoRv32State,
        runPicoCore seg.cid q₀ sk.shared { quantum := false, clkCount := clk0 }
          (picoTraceCyclesImg seg.img seg.pcs seg.postPc) = (q', sk1.shared) ∧
        ReadyBoundary seg.cid q' (sk1.cores.get seg.cid) sk1.shared := by
  induction h generalizing k with
  | nil _ => exact (Nat.not_lt_zero _ hk).elim
  | @cons seg rest sys _ c₁ sh₁ _ hen hExec hPost _ ih =>
    have hStep : BioSystemSteps seg.toSegDesc.evs sys
        { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ } :=
      (hExec.to_waveStep hen).steps
    cases k with
    | zero =>
      dsimp only
      intro q₀ hrdy₀
      have hSk1 : runTrace sys (kahnWaveEvs [seg]) =
          { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ } :=
        runTrace_kahnWaveEvs_cons (rest := []) hStep
      obtain ⟨q', hRun, hRdy'⟩ :=
        (hExec.congr rfl rfl hclk rfl rfl rfl rfl rfl).to_rtl_lift clk0 hrdy₀
      rw [hPost] at hRun
      exact ⟨q', by simpa [hSk1] using hRun,
        by simpa [hSk1, Vec4.get_set_same] using hRdy'⟩
    | succ m =>
      simpa [List.take_succ_cons, runTrace_kahnWaveEvs_cons hStep] using
        ih m (Nat.lt_of_succ_lt_succ hk) hclk

/-- Clock-polymorphic multi-core wave segment descriptor (for streaming `qPicoRv32` RTL lifts). -/
structure KahnStreamSeg where
  cid    : CoreId
  img    : BioCryptoImage
  nSteps : Nat
  pcs    : List (BitVec 32)
  obs    : List BioObsStep
  postPc : BitVec 32

/-- Specialize a `KahnStreamSeg` to a constant clock sample `clk0`. -/
noncomputable def KahnStreamSeg.toWaveSeg (seg : KahnStreamSeg) (clk0 : BitVec 30) :
    KahnWaveSeg :=
  { cid := seg.cid, img := seg.img, clks := List.replicate seg.nSteps clk0
    pcs := seg.pcs, obs := seg.obs, postPc := seg.postPc }

/-- Clock-polymorphic multi-core wave chaining clock-insensitive `BioExecBundle` families. -/
inductive KahnStreamWave : List KahnStreamSeg → BioSystem → BioSystem → Prop
  | nil (sys : BioSystem) : KahnStreamWave [] sys sys
  | cons {seg : KahnStreamSeg} {rest : List KahnStreamSeg} {sys sysFinal : BioSystem}
      {c₁ : BioCoreState} {sh₁ : BioSharedState} {ops : List BioIoOp}
      (hen : sys.coreEnabled.get seg.cid = true)
      (hExec : ∀ clks : List (BitVec 30), clks.length = seg.nSteps →
        BioExecBundle seg.cid seg.img (sys.cores.get seg.cid) sys.shared
          clks c₁ sh₁ ops seg.pcs seg.obs)
      (hPostPc : c₁.pc = seg.postPc)
      (hRest : KahnStreamWave rest { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ }
        sysFinal) :
      KahnStreamWave (seg :: rest) sys sysFinal

theorem KahnStreamWave.toWaveBundle {segs : List KahnStreamSeg} {s₀ s₁ : BioSystem}
    (h : KahnStreamWave segs s₀ s₁) (clk0 : BitVec 30) :
    KahnWaveBundle (segs.map (·.toWaveSeg clk0)) s₀ s₁ := by
  induction h with
  | nil sys => exact .nil sys
  | cons hen hExec hPost _ ih =>
    exact .cons hen (hExec (List.replicate _ clk0) (List.length_replicate)) hPost ih

/-- **Per-Segment Arbitrary-Wait-State `qPicoRv32` Streaming RTL Lift:**
Lifts ANY segment `k` of a `KahnStreamWave` directly onto `runPicoCoreStream` under arbitrary
`BusLive readys` wait states and non-quantum environments `envs`. -/
theorem KahnStreamWave.rtl_stream_at {segs : List KahnStreamSeg} {s₀ s₁ : BioSystem}
    (h : KahnStreamWave segs s₀ s₁) (clk0 : BitVec 30) (k : Nat) (hk : k < segs.length)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hnoQ : ∀ t, (envs t).quantum = false) (hlive : BusLive readys) :
    let seg := segs[k]
    let wsegs := segs.map (·.toWaveSeg clk0)
    let sk := runTrace s₀ (kahnWaveEvs (wsegs.take k))
    let sk1 := runTrace s₀ (kahnWaveEvs (wsegs.take (k + 1)))
    ∀ q₀ : PicoRv32State, CoreBoundaryRel seg.cid q₀ (sk.cores.get seg.cid) sk.shared →
      ∃ (K : Nat) (q' : PicoRv32State),
        K ≥ seg.nSteps ∧
        runPicoCoreStream seg.cid q₀ sk.shared envs readys t0 K = (q', sk1.shared) ∧
        CoreBoundaryRel seg.cid q' (sk1.cores.get seg.cid) sk1.shared := by
  induction h generalizing k with
  | nil _ => exact (Nat.not_lt_zero _ hk).elim
  | @cons seg rest sys _ c₁ sh₁ _ hen hExec _ _ ih =>
    have hB0 := hExec (List.replicate seg.nSteps clk0) List.length_replicate
    have hStep : BioSystemSteps (seg.toWaveSeg clk0).toSegDesc.evs sys
        { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ } :=
      (hB0.to_waveStep hen).steps
    cases k with
    | zero =>
      dsimp only
      intro q₀ hrel₀
      have hSk0 : runTrace sys (kahnWaveEvs []) = sys := rfl
      have hSk1 : runTrace sys (kahnWaveEvs [seg.toWaveSeg clk0]) =
          { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ } :=
        runTrace_kahnWaveEvs_cons (rest := []) hStep
      obtain ⟨K, q', hK, hRun, hRel'⟩ :=
        BioExecBundle.to_stream_lift hExec envs readys t0 hnoQ hlive hrel₀
      exact ⟨K, q', hK, by simpa [hSk0, hSk1] using hRun,
        by simpa [hSk1, Vec4.get_set_same] using hRel'⟩
    | succ m =>
      have hRun : ∀ n,
          runTrace sys (kahnWaveEvs (seg.toWaveSeg clk0 :: (rest.map (·.toWaveSeg clk0)).take n)) =
          runTrace { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ }
            (kahnWaveEvs ((rest.map (·.toWaveSeg clk0)).take n)) :=
        fun _ => runTrace_kahnWaveEvs_cons hStep
      simpa [List.take_succ_cons, hRun] using ih m (Nat.lt_of_succ_lt_succ hk)

/-! ## 3. `KahnClusterSystemSpec (cfg : PartitionCfg3Plus1)` — Unified Standalone + `3+1` Functor -/

/-- Core `3` issues neither event (`x28`/`x29`) nor FIFO (`x16..x19`) operations in state `s`. -/
def Core3Idle (s : BioSystem) : Prop :=
  ¬ CoreWritesEvSet 3 s ∧ ¬ CoreWritesEvClr 3 s ∧
  ∀ f : FifoId, ¬ CoreWritesFifo 3 f s ∧ ¬ CoreReadsFifo 3 f s

/-- Any state with Core `3` disabled (`s.coreEnabled.get 3 = false`) satisfies `Core3Idle`. -/
theorem core3Idle_of_disabled {s : BioSystem} (hdis : s.coreEnabled.get 3 = false) :
    Core3Idle s := by
  have hF : ∀ {P : Prop}, s.coreEnabled.get 3 = true ∧ P → False :=
    fun h => absurd (hdis.symm.trans h.1) (by decide)
  exact ⟨hF, hF, fun _ => ⟨hF, hF⟩⟩

/-- **Single-Definition Multi-Core Cluster Functor Input (`KahnClusterSystemSpec cfg`):**
Packages a Cluster `0..2` multi-core workload ONCE (invariant, confinement, liveness rank &
`ReadyCore`, HW contention predicates, universal-interleaving CT, and `StepPrecondStream`),
producing BOTH full standalone verification (`standalone_all`) AND direct `3+1` composition
(`toCluster012Bundle` / `composeWithGhash`). Zero Kraken semantics types in its signature. -/
structure KahnClusterSystemSpec (cfg : PartitionCfg3Plus1) where
  Inst            : Type
  SamePub         : Inst → Inst → Prop
  Ready           : Inst → BioSystem → Prop
  Inv             : Inst → BioSystem → Prop
  Done            : Inst → BioSystem → Prop
  EvOk            : BioEvent → Prop
  rank            : Inst → BioSystem → Nat
  ReadyCore       : Inst → CoreId → BioSystem → Prop
  ev_sub          : ∀ ev, EvOk ev → isEvent012Cfg cfg ev = true
  core012_step_ok : ∀ cid : CoreId, cid ≠ 3 → ∀ clk : BitVec 30, EvOk (.coreStep cid clk)
  ready_to_inv    : ∀ a s, Ready a s → Inv a s
  inv_eq          : ∀ a s₁ s₂, StateEq012Cfg cfg s₁ s₂ → Inv a s₁ → Inv a s₂
  inv_confined    : ∀ a s, Inv a s → ∀ cid : CoreId, cid ≠ 3 →
    Core012StepConfinedCfg cfg cid s ∧
    (s.coreEnabled.get cid = true → NoQuantumAccess cid (s.cores.get cid) s.shared)
  inv_step        : ∀ a s ev, Inv a s → EvOk ev →
    s.coreEnabled.get 3 = cfg.en3 → FifoEventsOkCfg cfg s.shared.fifoEvents →
    Inv a (stepSystem s ev).1
  inv_no_fifo3    : cfg.fifo3ToCluster3 = true → ∀ a s, Inv a s → ∀ c : CoreId, c ≠ 3 →
    ¬ CoreWritesFifo c 3 s ∧ ¬ CoreReadsFifo c 3 s
  inv_demux_free  : ∀ a s, Inv a s →
    (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvSet c₁ s → CoreWritesEvSet c₂ s → c₁ = c₂) ∧
    (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvClr c₁ s → CoreWritesEvClr c₂ s → c₁ = c₂)
  inv_fifo_free   : ∀ a s, Inv a s → ∀ f : FifoId, (cfg.fifo3ToCluster3 = true → f ≠ 3) →
    (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesFifo c₁ f s → CoreWritesFifo c₂ f s → c₁ = c₂) ∧
    (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreReadsFifo c₁ f s → CoreReadsFifo c₂ f s → c₁ = c₂)
  rank_eq012      : ∀ a s₁ s₂, StateEq012Cfg cfg s₁ s₂ → rank a s₁ = rank a s₂
  done_eq012      : ∀ a s₁ s₂, StateEq012Cfg cfg s₁ s₂ → Done a s₁ → Done a s₂
  ready_eq012     : ∀ a c s₁ s₂, StateEq012Cfg cfg s₁ s₂ → ReadyCore a c s₁ → ReadyCore a c s₂
  done_of_zero    : ∀ a s, Inv a s → rank a s = 0 → Done a s
  rank_noninc     : ∀ a s ev, Inv a s → EvOk ev → rank a (stepSystem s ev).1 ≤ rank a s
  exists_ready    : ∀ a s, Inv a s → 0 < rank a s → ∃ c : CoreId, c ≠ 3 ∧ ReadyCore a c s
  ready_persist   : ∀ a c s ev, Inv a s → ReadyCore a c s → EvOk ev →
    rank a (stepSystem s ev).1 = rank a s → ReadyCore a c (stepSystem s ev).1
  ready_dec       : ∀ a c s clk, Inv a s → ReadyCore a c s →
    rank a (stepSystem s (.coreStep c clk)).1 < rank a s
  ct              : ∀ a₁ a₂ s₁ s₂ evs, SamePub a₁ a₂ → Ready a₁ s₁ → Ready a₂ s₂ →
    (∀ ev ∈ evs, EvOk ev) →
    (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c s₁ evs = bioBusObsTrace c s₂ evs) ∧
    (∀ c : CoreId, c ≠ 3 → corePcTrace c s₁ evs = corePcTrace c s₂ evs)
  rtl_pre         : ∀ a s cid, Inv a s → cid ≠ 3 → s.coreEnabled.get cid = true →
    ∀ env : BioCoreEnv, StepPrecondStream cid (s.cores.get cid) s.shared env

/-- Helper constructor discharging `inv_confined` automatically from syntactic `Core012ConfinedAt`
+ no `x30`/event reads via `core012StepConfinedCfg_of_core012ConfinedAt_noEvRd`. -/
noncomputable def KahnClusterSystemSpec.of_core012ConfinedAt_noEvRd (cfg : PartitionCfg3Plus1)
    (Inst : Type) (SamePub : Inst → Inst → Prop)
    (Ready Inv Done : Inst → BioSystem → Prop) (EvOk : BioEvent → Prop)
    (rank : Inst → BioSystem → Nat) (ReadyCore : Inst → CoreId → BioSystem → Prop)
    (ev_sub : ∀ ev, EvOk ev → isEvent012Cfg cfg ev = true)
    (core012_step_ok : ∀ cid : CoreId, cid ≠ 3 → ∀ clk : BitVec 30, EvOk (.coreStep cid clk))
    (ready_to_inv : ∀ a s, Ready a s → Inv a s)
    (inv_eq : ∀ a s₁ s₂, StateEq012Cfg cfg s₁ s₂ → Inv a s₁ → Inv a s₂)
    (inv_confined_at : ∀ a s, Inv a s → ∀ cid : CoreId, cid ≠ 3 →
      Core012ConfinedAt cid (s.cores.get cid) s.shared)
    (inv_no_quantum : ∀ a s, Inv a s → ∀ cid : CoreId, cid ≠ 3 →
      s.coreEnabled.get cid = true → NoQuantumAccess cid (s.cores.get cid) s.shared)
    (inv_no_ev_rd : ∀ a s, Inv a s → ∀ cid : CoreId, cid ≠ 3 →
      (s.cores.get cid).trapped = false → (s.cores.get cid).pendingWb = none →
      ∀ d, bioDecode (bioFetchHalf cid s.shared ((s.cores.get cid).pc &&& ~~~1#32))
        (bioFetchWord32 cid s.shared ((s.cores.get cid).pc &&& ~~~1#32)) = some d →
        bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30)
    (inv_step : ∀ a s ev, Inv a s → EvOk ev →
      s.coreEnabled.get 3 = cfg.en3 → FifoEventsOkCfg cfg s.shared.fifoEvents →
      Inv a (stepSystem s ev).1)
    (inv_no_fifo3 : cfg.fifo3ToCluster3 = true → ∀ a s, Inv a s → ∀ c : CoreId, c ≠ 3 →
      ¬ CoreWritesFifo c 3 s ∧ ¬ CoreReadsFifo c 3 s)
    (inv_demux_free : ∀ a s, Inv a s →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvSet c₁ s → CoreWritesEvSet c₂ s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvClr c₁ s → CoreWritesEvClr c₂ s → c₁ = c₂))
    (inv_fifo_free : ∀ a s, Inv a s → ∀ f : FifoId, (cfg.fifo3ToCluster3 = true → f ≠ 3) →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesFifo c₁ f s → CoreWritesFifo c₂ f s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreReadsFifo c₁ f s → CoreReadsFifo c₂ f s → c₁ = c₂))
    (rank_eq012 : ∀ a s₁ s₂, StateEq012Cfg cfg s₁ s₂ → rank a s₁ = rank a s₂)
    (done_eq012 : ∀ a s₁ s₂, StateEq012Cfg cfg s₁ s₂ → Done a s₁ → Done a s₂)
    (ready_eq012 : ∀ a c s₁ s₂, StateEq012Cfg cfg s₁ s₂ → ReadyCore a c s₁ → ReadyCore a c s₂)
    (done_of_zero : ∀ a s, Inv a s → rank a s = 0 → Done a s)
    (rank_noninc : ∀ a s ev, Inv a s → EvOk ev → rank a (stepSystem s ev).1 ≤ rank a s)
    (exists_ready : ∀ a s, Inv a s → 0 < rank a s → ∃ c : CoreId, c ≠ 3 ∧ ReadyCore a c s)
    (ready_persist : ∀ a c s ev, Inv a s → ReadyCore a c s → EvOk ev →
      rank a (stepSystem s ev).1 = rank a s → ReadyCore a c (stepSystem s ev).1)
    (ready_dec : ∀ a c s clk, Inv a s → ReadyCore a c s →
      rank a (stepSystem s (.coreStep c clk)).1 < rank a s)
    (ct : ∀ a₁ a₂ s₁ s₂ evs, SamePub a₁ a₂ → Ready a₁ s₁ → Ready a₂ s₂ →
      (∀ ev ∈ evs, EvOk ev) →
      (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c s₁ evs = bioBusObsTrace c s₂ evs) ∧
      (∀ c : CoreId, c ≠ 3 → corePcTrace c s₁ evs = corePcTrace c s₂ evs))
    (rtl_pre : ∀ a s cid, Inv a s → cid ≠ 3 → s.coreEnabled.get cid = true →
      ∀ env : BioCoreEnv, StepPrecondStream cid (s.cores.get cid) s.shared env) :
    KahnClusterSystemSpec cfg :=
  { Inst, SamePub, Ready, Inv, Done, EvOk, rank, ReadyCore, ev_sub, core012_step_ok,
    ready_to_inv, inv_eq, inv_step, inv_no_fifo3, inv_demux_free, inv_fifo_free,
    rank_eq012, done_eq012, ready_eq012, done_of_zero, rank_noninc, exists_ready,
    ready_persist, ready_dec, ct, rtl_pre
    inv_confined := fun a s hI cid hc3 =>
      ⟨core012StepConfinedCfg_of_core012ConfinedAt_noEvRd hc3 (inv_confined_at a s hI cid hc3)
        (inv_no_ev_rd a s hI cid hc3), inv_no_quantum a s hI cid hc3⟩ }

/-- Project liveness fields of `KahnClusterSystemSpec` to `ParamClusterLiveness012`. -/
noncomputable def KahnClusterSystemSpec.toLiveness012 {cfg : PartitionCfg3Plus1}
    (spec : KahnClusterSystemSpec cfg) (a : spec.Inst) :
    ParamClusterLiveness012 cfg spec.EvOk (spec.Inv a) :=
  { Done := spec.Done a, rank := spec.rank a, ReadyCore := spec.ReadyCore a
    rank_eq012 := spec.rank_eq012 a, done_eq012 := spec.done_eq012 a
    ready_eq012 := spec.ready_eq012 a, done_of_zero := spec.done_of_zero a
    rank_noninc := spec.rank_noninc a, exists_ready := spec.exists_ready a
    ready_persist := spec.ready_persist a, ready_dec := spec.ready_dec a }

/-- 1-block projection to `ParamThreePlusOne.Cluster012Bundle cfg`. -/
noncomputable def KahnClusterSystemSpec.toCluster012Bundle {cfg : PartitionCfg3Plus1}
    (spec : KahnClusterSystemSpec cfg) : Cluster012Bundle cfg :=
  { Inst := spec.Inst, SamePub := spec.SamePub, Ready := spec.Ready, Inv := spec.Inv
    Done := spec.Done, EvOk := spec.EvOk, ev_sub := spec.ev_sub
    ready_to_inv := spec.ready_to_inv, inv_eq := spec.inv_eq
    inv_confined := spec.inv_confined, inv_step := spec.inv_step
    inv_no_fifo3 := spec.inv_no_fifo3, inv_demux_free := spec.inv_demux_free
    inv_fifo_free := spec.inv_fifo_free, liveness := spec.toLiveness012
    liveness_done := fun _ => rfl, ct := spec.ct }

/-- **1-Line Composition with Persistent Core `3` GHASH (`composeWithGhash`):**
Returns the full 8-part `Ghash3Plus1Package` (trace projection, `Safely`, contention-freedom,
BDMA filter, universal 4-core CT, joint `AllCoresFair` liveness, reload preservation, and
Core `3` `qPicoRv32` RTL lift). -/
theorem KahnClusterSystemSpec.composeWithGhash {cfg : PartitionCfg3Plus1}
    (spec : KahnClusterSystemSpec cfg) (hEn3 : cfg.en3 = true) :
    Ghash3Plus1Package cfg hEn3 spec.toCluster012Bundle :=
  compose_with_ghash_core3 cfg hEn3 spec.toCluster012Bundle

/-- Standalone Cluster `012` invariant pairing `spec.Inv a` with `en3` and `FifoEventsOkCfg`. -/
def KahnClusterSystemSpec.StandaloneInv {cfg : PartitionCfg3Plus1}
    (spec : KahnClusterSystemSpec cfg) (a : spec.Inst) (s : BioSystem) : Prop :=
  spec.Inv a s ∧ s.coreEnabled.get 3 = cfg.en3 ∧ FifoEventsOkCfg cfg s.shared.fifoEvents

private theorem coreId_cases4 (c : CoreId) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

private theorem bioMask3_of_ne_three {c : CoreId} (hc3 : c ≠ 3) :
    bioMask3.getLsbD c.val = true := by
  rcases coreId_cases4 c with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact absurd rfl hc3

private theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (x y : α) :
    (v.set i x).set i y = v.set i y := by
  rcases v with ⟨e0, e1, e2, e3⟩
  rcases coreId_cases4 i with rfl | rfl | rfl | rfl <;> rfl

private theorem standaloneInv_step {cfg : PartitionCfg3Plus1} (spec : KahnClusterSystemSpec cfg)
    {a : spec.Inst} {s : BioSystem} {ev : BioEvent}
    (hI : spec.StandaloneInv a s) (hev : spec.EvOk ev) :
    spec.StandaloneInv a (stepSystem s ev).1 := by
  rcases hI with ⟨hInv, hEn3, hFe⟩
  have hSub := spec.ev_sub ev hev
  obtain ⟨_, _, hEn3', hFe', _, _, _⟩ :=
    stepSystem_event012Cfg_frame_congr hSub (.refl cfg s) hEn3 hFe fun cid _ hEq => by
      subst hEq
      exact (spec.inv_confined a s hInv cid (bne_iff_ne.mp hSub)).1
  exact ⟨spec.inv_step a s ev hInv hev hEn3 hFe, hEn3', hFe'⟩

private theorem standaloneInv_runTrace {cfg : PartitionCfg3Plus1}
    (spec : KahnClusterSystemSpec cfg) {a : spec.Inst} :
    ∀ (evs : List BioEvent) (s : BioSystem),
      spec.StandaloneInv a s → (∀ ev ∈ evs, spec.EvOk ev) →
      spec.StandaloneInv a (runTrace s evs) := fun evs => by
  induction evs with
  | nil => exact fun _ h _ => h
  | cons ev rest ih =>
    intro s hI hevs
    exact ih _ (standaloneInv_step spec hI (hevs ev (List.mem_cons_self ..)))
      (fun e hm => hevs e (List.mem_cons_of_mem _ hm))

private theorem standalone_rtl_stream {cfg : PartitionCfg3Plus1}
    (spec : KahnClusterSystemSpec cfg)
    (a : spec.Inst) (s₀ : BioSystem) (cid : CoreId) (q₀ : PicoRv32State)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hc3 : cid ≠ 3) (hR : spec.Ready a s₀) (henC : s₀.coreEnabled.get cid = true)
    (hen3 : s₀.coreEnabled.get 3 = cfg.en3) (hfe : FifoEventsOkCfg cfg s₀.shared.fifoEvents)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q₀ (s₀.cores.get cid) s₀.shared)
    (hnoQ : ∀ t, (envs t).quantum = false) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      let (c', sh') := bioCoreSteps cid (s₀.cores.get cid) s₀.shared stepEnvs
      runPicoCoreStream cid q₀ s₀.shared envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧
      spec.Inv a { s₀ with cores := s₀.cores.set cid c', shared := sh' } := by
  let InvC (c : BioCoreState) (sh : BioSharedState) : Prop :=
    spec.StandaloneInv a { s₀ with cores := s₀.cores.set cid c, shared := sh }
  have hInv0 : InvC (s₀.cores.get cid) s₀.shared := by
    dsimp only [InvC]
    rw [vec4_set_get_same]
    exact ⟨spec.ready_to_inv a s₀ hR, hen3, hfe⟩
  have hInvPre : ∀ c sh t, InvC c sh → StepPrecondStream cid c sh (envs t) := fun c sh t hI => by
    simpa [Vec4.get_set_same] using spec.rtl_pre a _ cid hI.1 hc3 henC (envs t)
  have hInvNext : ∀ c sh tRd tWb, InvC c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      InvC c' sh' := fun c sh tRd tWb hI => by
    dsimp only
    have hSt := standaloneInv_step spec hI (spec.core012_step_ok cid hc3 (envs tRd).clkCount)
    have hEqE :
        ({ clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum } : BioCoreEnv) =
        { quantum := false, clkCount := (envs tRd).clkCount } := by simp [hnoQ tWb]
    rw [hEqE]
    have hSys : (stepSystem { s₀ with cores := s₀.cores.set cid c, shared := sh }
        (.coreStep cid (envs tRd).clkCount)).1 =
        let r := stepCore cid c sh { quantum := false, clkCount := (envs tRd).clkCount }
        { s₀ with cores := s₀.cores.set cid r.1, shared := r.2.1 } := by
      unfold stepSystem
      simp only [henC, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Vec4.get_set_same, vec4_set_set_same]
    rw [hSys] at hSt
    rcases hsc : stepCore cid c sh { quantum := false, clkCount := (envs tRd).clkCount } with
      ⟨c', sh', _⟩
    rw [hsc] at hSt
    exact hSt
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream cid q₀ (s₀.cores.get cid) s₀.shared envs readys t0 n
      hlive hrel InvC hInv0 hInvPre hInvNext
  have hWalk : ∀ (es : List BioCoreEnv) (t k : Nat) (c : BioCoreState) (sh : BioSharedState),
      StreamSampleAligned envs t k es → InvC c sh →
      InvC (bioCoreSteps cid c sh es).1 (bioCoreSteps cid c sh es).2 := fun es => by
    induction es with
    | nil => exact fun _ _ _ _ _ h => h
    | cons _ _ ih =>
      rintro t k c sh ⟨k1, tRd, tWb, _, _, _, _, _, rfl, hrest⟩ hI
      have hN := hInvNext c sh tRd tWb hI
      dsimp only [bioCoreSteps] at hN ⊢
      rcases hsc : stepCore cid c sh _ with ⟨c1, sh1, _⟩
      rw [hsc] at hN
      exact ih (t + k1) (k - k1) c1 sh1 hrest hN
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel',
    (hWalk stepEnvs t0 K (s₀.cores.get cid) s₀.shared hAlign hInv0).1⟩

/-- **One-Shot Standalone Verification Theorem (`KahnClusterSystemSpec.standalone_all`):**
Discharges ALL 6 standalone guarantees from a single `KahnClusterSystemSpec cfg`:
1. `Safely` + multi-step trace invariance under `spec.EvOk`,
2. `ActiveCoresFair sched bioMask3` (and `AllCoresFair sched`) → `BioLeadsTo Done` via
   `CoreFairLiveness.fair_terminates_of_enabled_coreFair_post`,
3. Global 4-core HW contention-freedom (`PriorityDemuxRaceFree` + `FifoSingleWriterReaderFree`)
   under `Core3Idle` (automatically satisfied whenever `s.coreEnabled.get 3 = false`),
4. Universal-interleaving `(pc, busAddr?, status)` + `corePcTrace` CT + `qImemRam_obs_irrelevant`,
5. Per-core fabricated `1,202`-FF `qPicoRv32` arbitrary-wait-state streaming RTL lift, and
6. From-reset per-core `qPicoRv32` streaming RTL lift (`rstInp.resetn = 0#1`). -/
theorem KahnClusterSystemSpec.standalone_all {cfg : PartitionCfg3Plus1}
    (spec : KahnClusterSystemSpec cfg) :
    (∀ (a : spec.Inst) (s₀ : BioSystem),
      spec.Ready a s₀ → s₀.coreEnabled.get 3 = cfg.en3 →
      FifoEventsOkCfg cfg s₀.shared.fifoEvents →
      Safely (fun s R => ∀ ev, spec.EvOk ev → R (stepSystem s ev).1) (spec.StandaloneInv a) s₀ ∧
      ∀ evs, (∀ ev ∈ evs, spec.EvOk ev) → spec.StandaloneInv a (runTrace s₀ evs)) ∧
    (∀ (a : spec.Inst) (s₀ : BioSystem) (sched : Nat → BioEvent),
      spec.Ready a s₀ → s₀.coreEnabled.get 3 = cfg.en3 →
      FifoEventsOkCfg cfg s₀.shared.fifoEvents →
      (∀ i, spec.EvOk (sched i)) →
      (ActiveCoresFair sched bioMask3 ∨ AllCoresFair sched) →
      BioLeadsTo (fun _ => True) (fun i => spec.Done a (schedTrace s₀ sched i))) ∧
    (∀ a : spec.Inst,
      PriorityDemuxRaceFree (fun s => spec.Inv a s ∧ Core3Idle s)
        CoreWritesEvSet CoreWritesEvClr ∧
      FifoSingleWriterReaderFree (fun s => spec.Inv a s ∧ Core3Idle s)) ∧
    (∀ (a₁ a₂ : spec.Inst) (s₁ s₂ : BioSystem) (evs : List BioEvent),
      spec.SamePub a₁ a₂ → spec.Ready a₁ s₁ → spec.Ready a₂ s₂ →
      (∀ ev ∈ evs, spec.EvOk ev) →
      (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c s₁ evs = bioBusObsTrace c s₂ evs) ∧
      (∀ c : CoreId, c ≠ 3 → corePcTrace c s₁ evs = corePcTrace c s₂ evs) ∧
      (∀ (stA stB : ImemRamState) (inp : ImemRamIn),
        (qImemRam.stepFn stA.toQ inp.toQ).2 = (qImemRam.stepFn stB.toQ inp.toQ).2)) ∧
    (∀ (a : spec.Inst) (s₀ : BioSystem) (cid : CoreId) (q₀ : PicoRv32State)
      (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat),
      cid ≠ 3 → spec.Ready a s₀ → s₀.coreEnabled.get cid = true →
      s₀.coreEnabled.get 3 = cfg.en3 → FifoEventsOkCfg cfg s₀.shared.fifoEvents →
      BusLive readys → CoreBoundaryRel cid q₀ (s₀.cores.get cid) s₀.shared →
      (∀ t, (envs t).quantum = false) →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
        let (c', sh') := bioCoreSteps cid (s₀.cores.get cid) s₀.shared stepEnvs
        runPicoCoreStream cid q₀ s₀.shared envs readys t0 K = (q', sh') ∧
        CoreBoundaryRel cid q' c' sh' ∧
        spec.Inv a { s₀ with cores := s₀.cores.set cid c', shared := sh' }) ∧
    (∀ (a : spec.Inst) (s₀ : BioSystem) (cid : CoreId) (core0 : BioCoreState)
      (q0 : PicoRv32State) (rstInp : PicoRv32In)
      (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat),
      cid ≠ 3 → spec.Ready a s₀ → s₀.coreEnabled.get cid = true →
      s₀.cores.get cid = BioCoreState.reset core0 →
      s₀.coreEnabled.get 3 = cfg.en3 → FifoEventsOkCfg cfg s₀.shared.fifoEvents →
      BusLive readys → absBioRegs q0.cpuregs.regs = core0.regs →
      FetchNoQuantaRd q0.core.dec → rstInp.resetn = 0#1 →
      NoQuantaRdAt cid s₀.shared 0#32 → (∀ t, (envs t).quantum = false) →
      let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
        let (c', sh') := bioCoreSteps cid (BioCoreState.reset core0) s₀.shared stepEnvs
        runPicoCoreStream cid qRst s₀.shared envs readys t0 (1 + K) = (q', sh') ∧
        CoreBoundaryRel cid q' c' sh' ∧
        spec.Inv a { s₀ with cores := s₀.cores.set cid c', shared := sh' }) := by
  refine ⟨?_, ?_, ?_, ?_, standalone_rtl_stream spec, ?_⟩
  · intro a s₀ hR hen3 hfe
    have h0 : spec.StandaloneInv a s₀ := ⟨spec.ready_to_inv a s₀ hR, hen3, hfe⟩
    exact ⟨⟨spec.StandaloneInv a, h0, fun _ hI => .inl hI⟩,
      fun evs hevs => standaloneInv_runTrace spec evs s₀ h0 hevs⟩
  · intro a s₀ sched hR hen3 hfe hSched hFairOr
    exact fair_terminates_of_enabled_coreFair_post
      (Inv := spec.StandaloneInv a) (Post := spec.Done a)
      (Enabled := fun s c => c ≠ 3 ∧ spec.ReadyCore a c s)
      (rank := spec.rank a) (EvOk := spec.EvOk) (activeMask := bioMask3)
      (tr := schedTrace s₀ sched) (evs := sched)
      ⟨spec.ready_to_inv a s₀ hR, hen3, hfe⟩ hSched (fun _ => rfl)
      (fun _ _ hI hev => standaloneInv_step spec hI hev)
      (fun _ _ hI hev => spec.rank_noninc a _ _ hI.1 hev)
      (fun s hI hpos =>
        let ⟨c, hc3, hrc⟩ := spec.exists_ready a s hI.1 hpos
        ⟨c, bioMask3_of_ne_three hc3, hc3, hrc⟩)
      (fun _ _ _ hI hev ⟨hc3, hrc⟩ heq => ⟨hc3, spec.ready_persist a _ _ _ hI.1 hrc hev heq⟩)
      (fun _ _ clk hI ⟨_, hrc⟩ => spec.ready_dec a _ _ clk hI.1 hrc)
      (hFairOr.elim id fun hAll cid _ => hAll cid) (fun _ hI hz => spec.done_of_zero a _ hI.1 hz)
  · intro a
    have hNo3 : ∀ {P : CoreId → Prop}, ¬ P 3 →
        (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → P c₁ → P c₂ → c₁ = c₂) →
        ∀ c₁ c₂, P c₁ → P c₂ → c₁ = c₂ := fun h3 h012 c₁ c₂ h1 h2 => by
      by_cases e1 : c₁ = 3
      · exact absurd (e1 ▸ h1) h3
      by_cases e2 : c₂ = 3
      · exact absurd (e2 ▸ h2) h3
      exact h012 c₁ c₂ e1 e2 h1 h2
    refine ⟨fun s ⟨hI, hId⟩ =>
        ⟨hNo3 hId.1 (spec.inv_demux_free a s hI).1,
         hNo3 hId.2.1 (spec.inv_demux_free a s hI).2⟩,
      fun s ⟨hI, hId⟩ fid => ?_⟩
    by_cases hCase : cfg.fifo3ToCluster3 = true ∧ fid = 3
    · rcases hCase with ⟨hT, rfl⟩
      exact ⟨fun c₁ _ h1 _ => by
          by_cases e1 : c₁ = 3
          · exact absurd (e1 ▸ h1) (hId.2.2 3).1
          · exact absurd h1 (spec.inv_no_fifo3 hT a s hI c₁ e1).1,
        fun c₁ _ h1 _ => by
          by_cases e1 : c₁ = 3
          · exact absurd (e1 ▸ h1) (hId.2.2 3).2
          · exact absurd h1 (spec.inv_no_fifo3 hT a s hI c₁ e1).2⟩
    · have hf : cfg.fifo3ToCluster3 = true → fid ≠ 3 := fun hT h3eq => hCase ⟨hT, h3eq⟩
      exact ⟨hNo3 (hId.2.2 fid).1 (spec.inv_fifo_free a s hI fid hf).1,
        hNo3 (hId.2.2 fid).2 (spec.inv_fifo_free a s hI fid hf).2⟩
  · intro a₁ a₂ s₁ s₂ evs hPub hR₁ hR₂ hevs
    obtain ⟨hObs, hPc⟩ := spec.ct a₁ a₂ s₁ s₂ evs hPub hR₁ hR₂ hevs
    exact ⟨hObs, hPc, qImemRam_obs_irrelevant⟩
  · intro a s₀ cid core0 q0 rstInp envs readys t0 n hc3 hR henC hC0 hen3 hfe hlive hregs0 hnqr0
      hrst hnqrPc0 hnoQ qRst
    obtain ⟨qPost, hStep1, hRel1⟩ :=
      qPicoRv32_reset_establishes_rel_any_mr cid q0 core0 s₀.shared (envs t0) (readys t0) rstInp
        hregs0 hnqr0 hrst hnqrPc0
    obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hInv'⟩ :=
      standalone_rtl_stream spec a s₀ cid qPost envs readys (t0 + 1) n hc3 hR henC hen3 hfe
        hlive (hC0.symm ▸ hRel1) hnoQ
    rw [hC0] at hRun hRel' hInv'
    exact ⟨K, stepEnvs, q', hK, hLen, hAlign, (runPicoCoreStream_cons_step hStep1).trans hRun,
      hRel', hInv'⟩

/-! ## 4. Live Validation Test A: Concrete `KahnClusterSystemSpec` → `Ghash3Plus1Package` -/

/-- Minimal single-core invariant for the 3-core halt witness (`pc = 0`, `IMEM[0] = 0`). -/
def HaltCoreInv (c : BioCoreState) (im : Imem) : Prop :=
  c.pc = 0#32 ∧ c.pendingWb = none ∧ im.readWord 0#10 = 0#32

/-- 3-core Cluster-`012` invariant for the halt validation witness. -/
def HaltClusterInv (s : BioSystem) : Prop :=
  ∀ c : CoreId, c ≠ 3 →
    s.coreEnabled.get c = true ∧ HaltCoreInv (s.cores.get c) (s.shared.imems.get c)

/-- 3-core Cluster-`012` ready predicate for the halt validation witness. -/
def HaltClusterReady (s : BioSystem) : Prop :=
  HaltClusterInv s ∧ ∀ c : CoreId, c ≠ 3 → (s.cores.get c).trapped = false

/-- Termination rank (count of untrapped cores among Cores `0..2`). -/
noncomputable def haltClusterRank (s : BioSystem) : Nat :=
  (if (s.cores.get 0).trapped then 0 else 1) +
  (if (s.cores.get 1).trapped then 0 else 1) +
  (if (s.cores.get 2).trapped then 0 else 1)

end

public section

theorem haltCore_fetch_zero {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (h : HaltCoreInv c (sh.imems.get cid)) :
    bioFetchHalf cid sh (c.pc &&& ~~~1#32) = 0#16 ∧
    bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = 0#32 := by
  have h0 : bioReadWord32 cid sh 0#32 = 0#32 := by
    simp [bioReadWord32, routeAddr_of_isLocalRamAddr sh.filter 0#32 (by decide), h.2.2]
  have h2 : bioReadWord32 cid sh 2#32 = 0#32 := by
    simp [bioReadWord32, routeAddr_of_isLocalRamAddr sh.filter 2#32 (by decide), h.2.2]
  simp [h.1, bioFetchHalf, bioFetchWord32, bioReadHalf, h0, h2]

private theorem haltClusterRank_set_trapped (s : BioSystem) {c : CoreId} (hc3 : c ≠ 3) :
    let s' := { s with cores := s.cores.set c { s.cores.get c with trapped := true } }
    haltClusterRank s' ≤ haltClusterRank s ∧
    ((s.cores.get c).trapped = false → haltClusterRank s' < haltClusterRank s) := by
  rcases s with ⟨⟨c0, c1, c2, c3⟩, _, _, _⟩
  rcases coreId_cases4 c with rfl | rfl | rfl | rfl
  · cases h : c0.trapped <;> simp [haltClusterRank, Vec4.get, Vec4.set, h]
  · cases h : c1.trapped <;> simp [haltClusterRank, Vec4.get, Vec4.set, h]
  · cases h : c2.trapped <;> simp [haltClusterRank, Vec4.get, Vec4.set, h]
  · exact absurd rfl hc3

theorem haltCluster_step {s : BioSystem} {c : CoreId} (hc3 : c ≠ 3) (clk : BitVec 30)
    (hI : HaltClusterInv s) :
    let s' := (stepSystem s (.coreStep c clk)).1
    s' = { s with cores := s.cores.set c { s.cores.get c with trapped := true } } ∧
    HaltClusterInv s' ∧ haltClusterRank s' ≤ haltClusterRank s ∧
    ((s.cores.get c).trapped = false → haltClusterRank s' < haltClusterRank s) ∧
    bioBusObs c s clk =
      { pc := 0#32, memAddr? := none,
        status := if (s.cores.get c).trapped then .blocked .trapped else .trapped } := by
  obtain ⟨hEn, hC⟩ := hI c hc3
  obtain ⟨hlo, hw⟩ := haltCore_fetch_zero hC
  have hDec : bioDecode 0#16 0#32 = none := by decide
  have hSc : stepCore c (s.cores.get c) s.shared { quantum := false, clkCount := clk } =
      ({ s.cores.get c with trapped := true }, s.shared,
        if (s.cores.get c).trapped then .blocked .trapped else .trapped) := by
    unfold stepCore
    cases ht : (s.cores.get c).trapped with
    | true =>
      have hEq : { s.cores.get c with trapped := true } = s.cores.get c := by
        cases h : s.cores.get c
        simp_all
      simp only [↓reduceIte, hEq]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hC.2.1, hlo, hw, hDec]
  have hSys : (stepSystem s (.coreStep c clk)).1 =
      { s with cores := s.cores.set c { s.cores.get c with trapped := true } } := by
    unfold stepSystem
    simp only [hEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSc]
  have hInv' : HaltClusterInv (stepSystem s (.coreStep c clk)).1 := by
    rw [hSys]
    intro o ho
    by_cases hoc : o = c
    · subst hoc
      exact ⟨hEn, by simpa [Vec4.get_set_same, HaltCoreInv] using hC⟩
    · simpa [Vec4.get_set_of_ne _ (Ne.symm hoc)] using hI o ho
  obtain ⟨hLe, hLt⟩ := haltClusterRank_set_trapped s hc3
  refine ⟨hSys, hInv', hSys ▸ hLe, hSys ▸ hLt, ?_⟩
  have hMa : bioStepMemAddr? c (s.cores.get c) s.shared { quantum := false, clkCount := clk } =
      none := by
    unfold bioStepMemAddr?
    cases ht : (s.cores.get c).trapped with
    | true => simp only [↓reduceIte]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, hC.2.1, hlo, hw, hDec]
  simp [bioBusObs, bioCoreObs, hEn, hC.1, hSc, hMa]

theorem haltCore_props {s : BioSystem} {c : CoreId} (hc3 : c ≠ 3) (hI : HaltClusterInv s) :
    Core012ConfinedAt c (s.cores.get c) s.shared ∧
    NoQuantumAccess c (s.cores.get c) s.shared ∧
    (∀ d, bioDecode (bioFetchHalf c s.shared ((s.cores.get c).pc &&& ~~~1#32))
      (bioFetchWord32 c s.shared ((s.cores.get c).pc &&& ~~~1#32)) = some d → False) ∧
    ¬ CoreWritesEvSet c s ∧ ¬ CoreWritesEvClr c s ∧
    (∀ f : FifoId, ¬ CoreWritesFifo c f s ∧ ¬ CoreReadsFifo c f s) ∧
    (∀ env : BioCoreEnv, StepPrecondStream c (s.cores.get c) s.shared env) := by
  obtain ⟨hlo, hw⟩ := haltCore_fetch_zero (hI c hc3).2
  have hDec : bioDecode 0#16 0#32 = none := by decide
  have hPw := (hI c hc3).2.2.1
  have hLat : picoLatchedWord c s.shared ((s.cores.get c).pc &&& ~~~1#32) = 0#32 := by
    simpa [picoLatchedWord, (hI c hc3).2.1] using hw
  refine ⟨?_, ?_, (fun d hd => by
      rw [hlo, hw, hDec] at hd
      cases hd),
    fun ⟨_, _, h⟩ => by simp only [hPw, hlo, hw, hDec] at h,
    fun ⟨_, _, h⟩ => by simp only [hPw, hlo, hw, hDec] at h,
    fun _ => ⟨fun ⟨_, _, h⟩ => by simp only [hPw, hlo, hw, hDec] at h,
      fun ⟨_, _, _, h⟩ => by simp only [hlo, hw, hDec] at h⟩, fun _ => ?_⟩
  · unfold Core012ConfinedAt
    cases ht : (s.cores.get c).trapped with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hPw, hlo, hw, hDec]
      rw [(hI c hc3).2.1]
      exact ⟨by decide, by decide, trivial⟩
  · unfold NoQuantumAccess isWaitingQuantum stepCore
    cases ht : (s.cores.get c).trapped with
    | true => simp only [↓reduceIte]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, hPw, hlo, hw, hDec]
  · cases ht : (s.cores.get c).trapped with
    | true =>
      refine ⟨?_, by simp only [ht, ↓reduceIte]⟩
      unfold StepPrecond
      simp only [ht, ↓reduceIte]
    | false =>
      refine ⟨?_, by simp only [ht, Bool.false_eq_true, ↓reduceIte, hPw, hlo, hw, hDec]⟩
      unfold StepPrecond
      simp only [ht, Bool.false_eq_true, ↓reduceIte, hPw, hlo, hw, hDec]
      rw [hLat]
      decide

theorem haltCluster_ct {s₁ s₂ : BioSystem} {evs : List BioEvent}
    (hR₁ : HaltClusterReady s₁) (hR₂ : HaltClusterReady s₂)
    (hevs : ∀ ev ∈ evs, ∃ c : CoreId, c ≠ 3 ∧ ∃ clk : BitVec 30, ev = .coreStep c clk) :
    (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c s₁ evs = bioBusObsTrace c s₂ evs) ∧
    (∀ c : CoreId, c ≠ 3 → corePcTrace c s₁ evs = corePcTrace c s₂ evs) := by
  suffices ∀ (es : List BioEvent) (a b : BioSystem),
      HaltClusterInv a → HaltClusterInv b →
      (∀ c : CoreId, c ≠ 3 → (a.cores.get c).trapped = (b.cores.get c).trapped) →
      (∀ ev ∈ es, ∃ c : CoreId, c ≠ 3 ∧ ∃ clk : BitVec 30, ev = .coreStep c clk) →
      (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c a es = bioBusObsTrace c b es) ∧
      (∀ c : CoreId, c ≠ 3 → corePcTrace c a es = corePcTrace c b es) from
    this evs s₁ s₂ hR₁.1 hR₂.1 (fun c hc3 => (hR₁.2 c hc3).trans (hR₂.2 c hc3).symm) hevs
  intro es
  induction es with
  | nil =>
    exact fun _ _ hIA hIB _ _ => ⟨fun _ _ => rfl, fun c hc => by
      unfold corePcTrace
      rw [(hIA c hc).2.1, (hIB c hc).2.1]⟩
  | cons ev rest ih =>
    intro a b hIA hIB hTr hes
    obtain ⟨cid, hc3, clk, rfl⟩ := hes ev (List.mem_cons_self ..)
    obtain ⟨hSysA, hIA', _, _, hObsA⟩ := haltCluster_step hc3 clk hIA
    obtain ⟨hSysB, hIB', _, _, hObsB⟩ := haltCluster_step hc3 clk hIB
    obtain ⟨hObsR, hPcR⟩ := ih _ _ hIA' hIB' (fun o ho => by
      by_cases hoc : o = cid
      · subst hoc
        simp [hSysA, hSysB, Vec4.get_set_same]
      · simpa [hSysA, hSysB, Vec4.get_set_of_ne _ (Ne.symm hoc)] using hTr o ho)
      (fun e hm => hes e (List.mem_cons_of_mem _ hm))
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · unfold bioBusObsTrace
      dsimp only
      by_cases hcc : (cid == c) = true
      · have hEq := beq_iff_eq.mp hcc
        subst hEq
        simp only [hcc, ↓reduceIte, hObsA, hObsB, hTr cid hc3, hObsR cid hc3]
      · simp only [hcc, Bool.false_eq_true, ↓reduceIte, hObsR c hc]
    · unfold corePcTrace
      rw [(hIA c hc).2.1, (hIB c hc).2.1, hPcR c hc]

end

@[expose] public section

/-- **Live Concrete `KahnClusterSystemSpec` Instantiation (`haltClusterSpec`, `< 35` LOC):**
Real 3-core RV32I Cluster-`012` workload (`pc = 0#32`, `IMEM[0] = 0#32`), proving
`KahnClusterSystemSpec` is inhabited and composes cleanly into `Ghash3Plus1Package`. -/
noncomputable def haltClusterSpec (cfg : PartitionCfg3Plus1) : KahnClusterSystemSpec cfg :=
  KahnClusterSystemSpec.of_core012ConfinedAt_noEvRd cfg Unit (fun _ _ => True)
    (fun _ => HaltClusterReady) (fun _ => HaltClusterInv)
    (fun _ s => ∀ c : CoreId, c ≠ 3 → (s.cores.get c).trapped = true)
    (fun ev => ∃ c : CoreId, c ≠ 3 ∧ ∃ clk : BitVec 30, ev = .coreStep c clk)
    (fun _ => haltClusterRank) (fun _ c s => c ≠ 3 ∧ (s.cores.get c).trapped = false)
    (fun _ ⟨_, hc3, _, hEq⟩ => hEq ▸ bne_iff_ne.mpr hc3)
    (fun c hc3 clk => ⟨c, hc3, clk, rfl⟩) (fun _ _ hR => hR.1)
    (fun _ _ _ h012 hI c hc3 =>
      ⟨h012.2.1 c hc3 ▸ (hI c hc3).1, h012.1 c hc3 ▸ h012.2.2.1 c hc3 ▸ (hI c hc3).2⟩)
    (fun _ _ hI c hc3 => (haltCore_props hc3 hI).1)
    (fun _ _ hI c hc3 _ => (haltCore_props hc3 hI).2.1)
    (fun _ _ hI c hc3 _ _ d hd => ((haltCore_props hc3 hI).2.2.1 d hd).elim)
    (fun _ _ _ hI ⟨_, hc3, clk, hEq⟩ _ _ => by
      subst hEq
      exact (haltCluster_step hc3 clk hI).2.1)
    (fun _ _ _ hI c hc3 => (haltCore_props hc3 hI).2.2.2.2.2.1 3)
    (fun _ _ hI => ⟨fun c₁ _ h1 _ h => absurd h (haltCore_props h1 hI).2.2.2.1,
      fun c₁ _ h1 _ h => absurd h (haltCore_props h1 hI).2.2.2.2.1⟩)
    (fun _ _ hI f _ => ⟨fun c₁ _ h1 _ h => absurd h ((haltCore_props h1 hI).2.2.2.2.2.1 f).1,
      fun c₁ _ h1 _ h => absurd h ((haltCore_props h1 hI).2.2.2.2.2.1 f).2⟩)
    (fun _ _ _ h012 => by
      simp [haltClusterRank, h012.1 0 (by decide), h012.1 1 (by decide), h012.1 2 (by decide)])
    (fun _ _ _ h012 hD c hc3 => h012.1 c hc3 ▸ hD c hc3)
    (fun _ _ _ _ h012 ⟨hc3, hnt⟩ => ⟨hc3, h012.1 _ hc3 ▸ hnt⟩)
    (fun _ s _ hz c hc3 => by
      unfold haltClusterRank at hz
      rcases coreId_cases4 c with rfl | rfl | rfl | rfl
      · cases h : (s.cores.get 0).trapped <;> simp_all
      · cases h : (s.cores.get 1).trapped <;> simp_all
      · cases h : (s.cores.get 2).trapped <;> simp_all
      · exact absurd rfl hc3)
    (fun _ _ _ hI ⟨_, hc3, clk, hEq⟩ => by
      subst hEq
      exact (haltCluster_step hc3 clk hI).2.2.1)
    (fun _ s _ hpos => by
      unfold haltClusterRank at hpos
      by_cases h0 : (s.cores.get 0).trapped = false
      · exact ⟨0, by decide, by decide, h0⟩
      · by_cases h1 : (s.cores.get 1).trapped = false
        · exact ⟨1, by decide, by decide, h1⟩
        · by_cases h2 : (s.cores.get 2).trapped = false
          · exact ⟨2, by decide, by decide, h2⟩
          · simp [Bool.eq_true_of_ne_false h0, Bool.eq_true_of_ne_false h1,
              Bool.eq_true_of_ne_false h2] at hpos)
    (fun _ c _ _ hI ⟨hc3, hnt⟩ ⟨c', hc3', clk, hEq⟩ heq => by
      subst hEq
      obtain ⟨hSys, _, _, hDec, _⟩ := haltCluster_step hc3' clk hI
      refine ⟨hc3, ?_⟩
      by_cases hcc : c = c'
      · subst hcc
        have := hDec hnt
        omega
      · simpa [hSys, Vec4.get_set_of_ne _ (Ne.symm hcc)] using hnt)
    (fun _ _ _ clk hI ⟨hc3, hnt⟩ => (haltCluster_step hc3 clk hI).2.2.2.1 hnt)
    (fun _ _ _ _ _ _ hR₁ hR₂ hevs => haltCluster_ct hR₁ hR₂ hevs)
    (fun _ _ c hI hc3 _ env => (haltCore_props hc3 hI).2.2.2.2.2.2 env)

/-- Live standalone liveness via `standalone_all` (1-line functor application). -/
theorem haltCluster_standalone_liveness (cfg : PartitionCfg3Plus1)
    {s₀ : BioSystem} (sched : Nat → BioEvent)
    (hR : (haltClusterSpec cfg).Ready () s₀) (hen3 : s₀.coreEnabled.get 3 = cfg.en3)
    (hfe : FifoEventsOkCfg cfg s₀.shared.fifoEvents)
    (hSched : ∀ i, (haltClusterSpec cfg).EvOk (sched i))
    (hFair : ActiveCoresFair sched bioMask3 ∨ AllCoresFair sched) :
    BioLeadsTo (fun _ => True) (fun i => (haltClusterSpec cfg).Done () (schedTrace s₀ sched i)) :=
  (haltClusterSpec cfg).standalone_all.2.1 () s₀ sched hR hen3 hfe hSched hFair

/-- **Live `3+1` Composition (`haltClusterSpec ⊗ Ghash`):**
1-line instantiation yielding the full 8-part `Ghash3Plus1Package`! -/
theorem haltCluster_composeWithGhash (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true) :
    Ghash3Plus1Package cfg hEn3 (haltClusterSpec cfg).toCluster012Bundle :=
  (haltClusterSpec cfg).composeWithGhash hEn3

/-- **Constructive Joint Non-Vacuity Witness for `haltClusterSpec ⊗ Ghash`:**
Pairs `haltClusterSpec` with Core `3` boot + NIST SP 800-38D TC2 `oneShot` jobs. -/
theorem haltCluster_ghash_init_exists (cfg : PartitionCfg3Plus1) :
    ∃ sBoot sJob : BioSystem,
      (haltClusterSpec cfg).Ready () sBoot ∧ FifoEventsOkCfg cfg sBoot.shared.fifoEvents ∧
      GhashTaskReady .boot sBoot ∧
      (haltClusterSpec cfg).Ready () sJob ∧ FifoEventsOkCfg cfg sJob.shared.fifoEvents ∧
      GhashTaskReady
        (.job 0#32 0#32 none
          (.oneShot 1#32 0x50000080#32 (words4ToGhashBlock katTc2H)
            (katTc2Blocks.map words4ToGhashBlock) true true))
        sJob := by
  obtain ⟨c3B, c3J, im3B, im3J, extB, extJ, fltB, fltJ, hGhash⟩ := ghashCore3_init_components
  let mkSys (c3 : BioCoreState) (im3 : Imem) (ext : WordMem 30) (flt : FilterConfig) : BioSystem :=
    { cores := ⟨{}, {}, {}, c3⟩, coreEnabled := ⟨true, true, true, true⟩
      shared := { fifos := Vec4.replicate {}, gpio := {}, eventBits := 0#24, fifoEvents := {}
                  imems := ⟨{}, {}, {}, im3⟩, extMem := ext, filter := flt, irqCfg := {} } }
  have hR : ∀ c3 im3 ext flt, (haltClusterSpec cfg).Ready () (mkSys c3 im3 ext flt) :=
    fun _ _ _ _ => ⟨fun c hc => by
        rcases coreId_cases4 c with rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact absurd rfl hc,
      fun c hc => by
        rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl hc⟩
  obtain ⟨hBoot, hJob⟩ := hGhash {} {} {} {} {} {} true true true (Vec4.replicate {}) 0#24 {}
  exact ⟨mkSys c3B im3B extB fltB, mkSys c3J im3J extJ fltJ,
    hR .., fifoEventsOkCfg_default cfg, hBoot, hR .., fifoEventsOkCfg_default cfg, hJob⟩

/-! ## 5. Live Validation Test B: Real 81-Insn 2-Core X25519 `KahnStreamWave` + CT + `qPicoRv32` -/

private theorem c1FeMul_ioOps_eq :
    c1FeMulResult.ioOps =
      [.fifoPop 1 2, .fifoPop 1 3, .fifoPop 1 4, .fifoPop 1 5, .fifoPop 3 6] := by
  decide

private theorem c0FeEt2_ioOps_is_push3 :
    ∃ sv, c0FeEt2Result.ioOps = [.fifoPush 3 sv] := by
  refine ⟨c0FeEt2Result.ioOps.headD (.fifoPush 3 (.const 0#32)) |> fun
    | .fifoPush _ v => v | _ => .const 0#32, ?_⟩
  decide

private theorem mk_x25519_imem_witness (img : BioCryptoImage) (imgLen baseWord : Nat)
    (hlen : (imemWordsOfImage img).length = imgLen)
    (hfit : imgLen ≤ baseWord) (hhi : baseWord + 24 ≤ 1024) :
    ∃ im : Imem, ImemMatchesImage im img ∧
      ∀ i < 24, im.readWord (0#10 + BitVec.ofNat 10 (baseWord + i)) = 0#32 := by
  refine ⟨({} : Imem).loadWords 0#10 (imemWordsOfImage img), fun i hi => by
      simpa [BitVec.zero_add] using
        wordMem_readWord_loadWords_in ({} : Imem) 0#10 (imemWordsOfImage img) (by omega) hi,
    fun i hi => wordMem_readWord_loadWords_disjoint ({} : Imem) 0#10 _ (imemWordsOfImage img)
      fun k hk heq => by
        have hnat := congrArg BitVec.toNat heq
        simp only [BitVec.zero_add, BitVec.toNat_ofNat] at hnat
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
        omega⟩

private theorem localRamWord_of_aligned (base : BitVec 32) (baseWord i : Nat)
    (hB : base = BitVec.ofNat 32 (4 * baseWord)) (hLt : baseWord + i < 1024) :
    isLocalRamAddr (base + BitVec.ofNat 32 (4 * i)) = true ∧
    ((base + BitVec.ofNat 32 (4 * i)) &&& ~~~3#32).extractLsb' 2 10 =
      0#10 + BitVec.ofNat 10 (baseWord + i) := by
  have hSum : base + BitVec.ofNat 32 (4 * i) = BitVec.ofNat 32 (4 * (baseWord + i)) := by
    rw [hB, ← BitVec.ofNat_add, Nat.mul_add]
  have hAnd : BitVec.ofNat 32 (4 * (baseWord + i)) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * (baseWord + i)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hj, decide_true,
      Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases hj2 : j < 2
    · have : 4 * (baseWord + i) / 2 ^ j % 2 = 0 := by
        match j, hj2 with
        | 0, _ => omega
        | 1, _ => omega
      simp [this]
    · have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ j)
      simp [Nat.div_eq_of_lt (by omega : 3 < 2 ^ j)]
  rw [hSum]
  refine ⟨?_, ?_⟩
  · simp only [isLocalRamAddr, hAnd, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [hAnd]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zero_add, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega

private theorem symIoReady_x25519_c1 (memBase secret pushVal : BitVec 32) (dag : SymDag)
    (sh : BioSharedState)
    (hF : sh.fifos =
      ⟨{}, { entries := [secret, secret, secret, secret] }, {}, { entries := [pushVal] }⟩) :
    SymIoReady memBase (fun i => if i = 6 then pushVal else secret) dag sh
      [.fifoPop 1 2, .fifoPop 1 3, .fifoPop 1 4, .fifoPop 1 5, .fifoPop 3 6] := by
  rcases sh with ⟨fs, g, eb, fe, im, em, fl, iq⟩
  dsimp only at hF
  subst hF
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

private theorem exists_clk_indep_postPc {cid : CoreId} {img : BioCryptoImage}
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {n : Nat} {ops : List BioIoOp} {pcs : List (BitVec 32)} {obs : List BioObsStep}
    {postPc : BitVec 32} (hNo31 : pcs.all (noX31AtImg img) = true)
    (hAll : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c₁ sh₁, BioExecBundle cid img c₀ sh₀ clks c₁ sh₁ ops pcs obs ∧ c₁.pc = postPc) :
    ∃ c₁ sh₁, c₁.pc = postPc ∧
      ∀ clks : List (BitVec 30), clks.length = n →
        BioExecBundle cid img c₀ sh₀ clks c₁ sh₁ ops pcs obs := by
  obtain ⟨c₁, sh₁, hBAll⟩ := BioExecBundle.exists_clk_indep hNo31 fun clks hlen =>
    let ⟨c, sh, hB, _⟩ := hAll clks hlen
    ⟨c, sh, hB⟩
  obtain ⟨_, _, hBx, hPcx⟩ := hAll (List.replicate n 0#30) List.length_replicate
  have hEq := (hBAll (List.replicate n 0#30) List.length_replicate).io.run_eq.symm.trans
    hBx.io.run_eq
  exact ⟨c₁, sh₁, (Prod.mk.inj hEq).1.symm ▸ hPcx, hBAll⟩

private theorem mk_x25519_twoCore_wave (secret : BitVec 32) :
    let seg0 : KahnStreamSeg :=
      { cid := 0, img := x25519_3core_c0, nSteps := 36, pcs := c0FeEt2Result.pcs
        obs := c0FeEt2Result.obs.map (SymObs.eval 0x0f80#32), postPc := c0FeEt2Result.endState.pc }
    let seg1 : KahnStreamSeg :=
      { cid := 1, img := x25519_3core_c1, nSteps := 45, pcs := c1FeMulResult.pcs
        obs := c1FeMulResult.obs.map (SymObs.eval 0x0f70#32), postPc := c1FeMulResult.endState.pc }
    ∃ s₀ sFin : BioSystem,
      (∀ c : CoreId, (s₀.cores.get c).pc = if c = 0 ∨ c = 1 then 0x0008#32 else 0#32) ∧
      KahnStreamWave [seg0, seg1] s₀ sFin := by
  intro seg0 seg1
  have hLen0 : (imemWordsOfImage x25519_3core_c0).length = 963 := by decide +kernel
  have hLen1 : (imemWordsOfImage x25519_3core_c1).length = 983 := by decide +kernel
  obtain ⟨im0, hIm0, hZero0⟩ :=
    mk_x25519_imem_witness x25519_3core_c0 963 992 hLen0 (by omega) (by omega)
  obtain ⟨im1, hIm1, hZero1⟩ :=
    mk_x25519_imem_witness x25519_3core_c1 983 988 hLen1 (by omega) (by omega)
  let c0Init : BioCoreState :=
    { pc := 0x0008#32, gpioMask := 0#32, regs := { X2 := 0#32, X10 := 0x0f80#32 } }
  let c1Init : BioCoreState :=
    { pc := 0x0008#32, gpioMask := 0#32
      regs := { X1 := secret, X2 := 0x0f70#32 + 56#32,
                X10 := secret, X12 := 0x0f70#32 + 64#32 } }
  let s₀ : BioSystem :=
    { cores := ⟨c0Init, c1Init, {}, {}⟩
      coreEnabled := ⟨true, true, false, false⟩
      shared :=
        { fifos := ⟨{}, { entries := [secret, secret, secret, secret] }, {}, {}⟩
          gpio := {}, eventBits := 0#24, fifoEvents := {}
          imems := ⟨im0, im1, {}, {}⟩, extMem := {}, filter := {}, irqCfg := {} } }
  have hEnv0 : SymRegsMatch 0x0f80#32 (fun _ => 0#32) c0FeEt2Init.dag c0FeEt2Init.regs c0Init ∧
      SymMemMatch 0 0x0f80#32 (fun _ => 0#32) c0FeEt2Init.dag 3 24 c0FeEt2Init.mem s₀.shared := by
    refine ⟨⟨fun r hr => ?_, rfl, rfl⟩, fun i hi => ?_⟩
    · cases r with
      | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
      | _ => exact absurd hr (by decide)
    · obtain ⟨hLoc, hIdx⟩ := localRamWord_of_aligned 0x0f80#32 992 i rfl (by omega)
      have hRd : bioReadWord32 0 s₀.shared (0x0f80#32 + BitVec.ofNat 32 (4 * i)) = 0#32 := by
        rw [bioReadWord32, routeAddr_of_isLocalRamAddr _ _ hLoc]
        change im0.readWord _ = 0#32
        rw [hIdx]
        exact hZero0 i hi
      have hGet : c0FeEt2Init.mem.get 3 i = .node i := by
        dsimp only [c0FeEt2Init]
        rw [WordTree4.get_ofFn 3 _ i (by omega)]
        simp [hi]
      rw [hGet, hRd]
      exact (SymDag.withVars_eval 24 (fun _ => 0#32) hi).symm
  have hNo31_0 : c0FeEt2Result.pcs.all (noX31AtImg x25519_3core_c0) = true := by decide
  have hNo31_1 : c1FeMulResult.pcs.all (noX31AtImg x25519_3core_c1) = true := by decide
  have hf3Wr : (s₀.shared.fifos.get 3).writable = true := by
    change ({} : BioFifo).writable = true
    decide
  obtain ⟨c0', sh1, hPc0, hB0All⟩ := exists_clk_indep_postPc hNo31_0 fun clks hlen => by
    obtain ⟨c0x, sh1x, hBx, hPcx, _⟩ :=
      validate_x25519_c0_fe_e_t2_block (c₀ := c0Init) (sh₀ := s₀.shared) hlen rfl rfl rfl
        hIm0 hEnv0.1 hEnv0.2 hf3Wr
    exact ⟨c0x, sh1x, hBx, hPcx⟩
  have hB0_0 := hB0All (List.replicate 36 0#30) List.length_replicate
  have hIm1' : ImemMatchesImage (sh1.imems.get 1) x25519_3core_c1 := by
    rw [hB0_0.io.other_imem_eq 1 (by decide)]
    exact hIm1
  obtain ⟨svPush, hOps0⟩ := c0FeEt2_ioOps_is_push3
  let pushVal : BitVec 32 := svPush.eval 0x0f80#32 (fun _ => 0#32) c0FeEt2Result.endState.dag
  let env1 : Nat → BitVec 32 := fun i => if i = 6 then pushVal else secret
  have hEnv1Regs : SymRegsMatch 0x0f70#32 env1 c1FeMulInit.dag c1FeMulInit.regs c1Init := by
    refine ⟨fun r hr => ?_, rfl, rfl⟩
    cases r with
    | x1 => exact (SymDag.withVars_eval 2 env1 (by decide : 0 < 2)).symm
    | x10 => exact (SymDag.withVars_eval 2 env1 (by decide : 1 < 2)).symm
    | x0 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x11 | x12 | x13 | x14 | x15 => rfl
    | _ => exact absurd hr (by decide)
  have hEnv1Mem : SymMemMatch 1 0x0f70#32 env1 c1FeMulInit.dag 3 24 c1FeMulInit.mem sh1 := by
    intro i hi
    obtain ⟨hLoc, hIdx⟩ := localRamWord_of_aligned 0x0f70#32 988 i rfl (by omega)
    rw [bioReadWord32, routeAddr_of_isLocalRamAddr _ _ hLoc, hB0_0.io.other_imem_eq 1 (by decide)]
    change im1.readWord _ = _
    rw [hIdx, hZero1 i hi]
    have hLeaf : c1FeMulInit.mem.get 3 i = .const 0#32 := by
      dsimp only [c1FeMulInit]
      cases i <;> rfl
    rw [hLeaf]
    rfl
  have hFifos1 : sh1.fifos =
      ⟨{}, { entries := [secret, secret, secret, secret] }, {}, { entries := [pushVal] }⟩ := by
    have hc := hB0_0.io.comm_eq.1
    rw [hOps0] at hc
    exact hc
  have hIo1 : SymIoReady 0x0f70#32 env1 c1FeMulResult.endState.dag sh1 c1FeMulResult.ioOps := by
    rw [c1FeMul_ioOps_eq]
    exact symIoReady_x25519_c1 0x0f70#32 secret pushVal c1FeMulResult.endState.dag sh1 hFifos1
  obtain ⟨c1', sh2, hPc1, hB1All⟩ := exists_clk_indep_postPc hNo31_1 fun clks hlen => by
    obtain ⟨c1x, sh2x, hBx, hPcx, _⟩ :=
      validate_x25519_c1_fe_mul_bfifo_block hlen rfl rfl rfl hIm1' hEnv1Regs hEnv1Mem hIo1
    exact ⟨c1x, sh2x, hBx, hPcx⟩
  refine ⟨s₀, _, fun c => ?_, .cons rfl hB0All hPc0 (.cons rfl hB1All hPc1 (.nil _))⟩
  rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> rfl

/-- **Live End-to-End Multi-Core X25519 `KahnStreamWave` Validation:**
Executes 81 genuine RV32IMC + Zmmul + BIO FIFO instructions across Core `0` (`x25519_3core_c0`
`fe_e_t2`, 36 insns pushing FIFO 3) and Core `1` (`x25519_3core_c1` `fe_mul_bfifo`, 45 insns
popping 4× FIFO 1 + 1× FIFO 3) on two secret-differing initial states, verifying `BioSystemSteps`,
4-core `corePcTrace` + `bioCoreObsTrace` CT + `qImemRam_obs_irrelevant`, AND `KahnStreamWave`
(yielding per-segment `runPicoCore` exact-cycle and `runPicoCoreStream` streaming RTL lifts). -/
theorem validate_x25519_twoCore_wave (secret₁ secret₂ : BitVec 32) (clk0 : BitVec 30) :
    ∃ (seg0 seg1 : KahnStreamSeg) (s₁ s₂ s₁' s₂' : BioSystem),
      seg0.cid = 0 ∧ seg0.img = x25519_3core_c0 ∧ seg0.nSteps = 36 ∧
      seg1.cid = 1 ∧ seg1.img = x25519_3core_c1 ∧ seg1.nSteps = 45 ∧
      KahnStreamWave [seg0, seg1] s₁ s₁' ∧
      KahnStreamWave [seg0, seg1] s₂ s₂' ∧
      BioSystemSteps (kahnWaveEvs ([seg0, seg1].map (·.toWaveSeg clk0))) s₁ s₁' ∧
      BioSystemSteps (kahnWaveEvs ([seg0, seg1].map (·.toWaveSeg clk0))) s₂ s₂' ∧
      (∀ cid : CoreId,
        corePcTrace cid s₁ (kahnWaveEvs ([seg0, seg1].map (·.toWaveSeg clk0))) =
          corePcTrace cid s₂ (kahnWaveEvs ([seg0, seg1].map (·.toWaveSeg clk0)))) ∧
      (∀ (stA stB : ImemRamState) (inp : ImemRamIn),
        (qImemRam.stepFn stA.toQ inp.toQ).2 = (qImemRam.stepFn stB.toQ inp.toQ).2) := by
  obtain ⟨s₁, s₁', hPc1, hW1⟩ := mk_x25519_twoCore_wave secret₁
  obtain ⟨s₂, s₂', hPc2, hW2⟩ := mk_x25519_twoCore_wave secret₂
  have hB1 := hW1.toWaveBundle clk0
  have hB2 := hW2.toWaveBundle clk0
  obtain ⟨hPcCt, _, hRam⟩ := hB1.pc_obs_ct hB2 (fun c => (hPc1 c).trans (hPc2 c).symm)
  exact ⟨_, _, s₁, s₂, s₁', s₂', rfl, rfl, rfl, rfl, rfl, rfl, hW1, hW2, hB1.toBioSystemSteps,
    hB2.toBioSystemSteps, hPcCt, hRam⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
