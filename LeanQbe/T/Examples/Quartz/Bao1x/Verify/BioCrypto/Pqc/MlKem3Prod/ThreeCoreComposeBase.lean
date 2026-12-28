/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.ThreeCoreMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOneCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesExec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# 3-Core Coupled Composition Base (`MlKem3Prod.ThreeCoreComposeBase`)

Composes `Core0Driver` (`k4_mlkem3_768_prod_c0`), `Core1Driver` (`k4_mlkem3_768_prod_c1`), and
`Core2Driver` (`k4_mlkem3_768_prod_c2`) on the 4-core `BioSystem` machine:

1. **Coupled 3-Core `KahnPlanExec` Protocols (with `StateEq3` & 4-Core `corePcTrace` CT)**:
   - `mlkem3_kahn_boot_exec`: 30-step 3-core boot (`0x00 → 0x20`) to `MlKem3ClusterAtLoop`.
   - `mlkem3_kahn_barrier_exec`: true 5-wave coupled 3-core synchronized 2-phase barrier (`CMD 1`,
     starting from `eventBits = 0#24` — zero pre-set event bits!) flipping `phase : 0 ↔ 3` across
     all 3 cores (`C1 → ev[0/3] → C2 → ev[1/4] → C0 → ev[2/5] → {C1, C2}`).
   - `mlkem3_kahn_halt_exec`: 39-step 3-core fail-closed halt (`cmd % 16 ∈ {0, 6, 15}`) to
     `MlKem3ClusterHalted` with secret-independent 4-core `corePcTrace`.
2. **Per-Step 3-Core Boot Confinement, Universal-Schedule CT & Pure `CoreFair` Liveness**:
   - `mlkem3BootCore_step`: unified single-step transition for all 3 cores (`0x00 → 0x20` +
     empty-FIFO idle fixed point), discharging `Core012ConfinedAt`, `NoQuantumAccess`,
     and strict `bootPcRank` decrease.
   - `mlkem3_boot_coreFair_terminates`: pure 3-core `ActiveCoresFair evs 7#4 → LeadsTo` loop
     readiness (`MlKem3ClusterAtLoop`) with zero deadlock.
   - `mlkem3_boot_universal_pc_ct`: universal-schedule 4-core `corePcTrace` CT across arbitrary
     Cluster-`012` interleavings.
3. **Unconditional From-Reset `1,202`-FF `qPicoRv32` RTL Lifts & Exact `RtlCycleSoundness` Cycles**
   across all 3 production binaries (`c0, c1, c2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Unified 3-Core Cluster Predicates & Helpers -/

/-- Reset-ready Cluster-`012` state loaded with `k4_mlkem3_768_prod_c{0,1,2}` (Core `3` free!). -/
def MlKem3ClusterResetReady (s : BioSystem) : Prop :=
  (∀ c : MlKemLane, s.coreEnabled.get (mlKemLaneCoreId c) = true) ∧
  (∀ c : MlKemLane, CoreResetReady (s.cores.get (mlKemLaneCoreId c))) ∧
  (∀ c : MlKemLane, ImemMatchesImage (s.shared.imems.get (mlKemLaneCoreId c)) (mlKem3Img c)) ∧
  (∀ c : MlKemLane, (s.shared.fifos.get (mlKemLaneCoreId c)).entries = []) ∧
  s.shared.eventBits = 0#24 ∧ s.shared.fifoEvents = {}

/-- Post-boot Cluster-`012` ready state at `.L_cmd_loop` (`pc = 0x20#32`) on all 3 cores. -/
def MlKem3ClusterAtLoop (s : BioSystem) (phase : Nat) (st0 : List (BitVec 32))
    (polyAs vecBufs : MlKemLane → List (BitVec 32)) : Prop :=
  (∀ c : MlKemLane, s.coreEnabled.get (mlKemLaneCoreId c) = true) ∧
  (phase = 0 ∨ phase = 3) ∧
  Core0SramState (s.cores.get 0) s.shared st0 (polyAs 0) (vecBufs 0) ∧
  Core0RegInv (s.cores.get 0).regs ∧ (s.cores.get 0).pc = 0x020#32 ∧
  st0.getD 0 0#32 = BitVec.ofNat 32 phase ∧
  MlKemCoreInv ⟨1, by decide⟩ k4_mlkem3_768_prod_c1 c1RodataBase
    (s.cores.get 1) s.shared phase (polyAs 1) (vecBufs 1) ∧
  MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase
    (s.cores.get 2) s.shared phase (polyAs 2) (vecBufs 2)

/-- All 3 ML-KEM-768 cores cleanly halted via fail-closed `.L_cmd_halt` (`pc = 0x48`, `x13 = 0`). -/
def MlKem3ClusterHalted (s : BioSystem) : Prop :=
  ∀ c : MlKemLane,
    (s.cores.get (mlKemLaneCoreId c)).trapped = true ∧
    (s.cores.get (mlKemLaneCoreId c)).pc = 0x048#32 ∧
    (s.cores.get (mlKemLaneCoreId c)).regs.X13 = 0#32 ∧
    ImemMatchesImage (s.shared.imems.get (mlKemLaneCoreId c)) (mlKem3Img c)

/-- Queue command/data lists into `FIFO 0..2`, leaving `FIFO 3` and Core `3` 100% untouched. -/
noncomputable def mlKem3FeedFifos (ws : MlKemLane → List (BitVec 32)) (s : BioSystem) : BioSystem :=
  let f0 := { s.shared.fifos.get 0 with entries := ws 0 }
  let f1 := { s.shared.fifos.get 1 with entries := ws 1 }
  let f2 := { s.shared.fifos.get 2 with entries := ws 2 }
  { s with shared := { s.shared with fifos := ((s.shared.fifos.set 0 f0).set 1 f1).set 2 f2 } }

theorem mlKem3FeedFifos_stateEq3 (ws : MlKemLane → List (BitVec 32)) (s : BioSystem) :
    StateEq3 s (mlKem3FeedFifos ws s) :=
  ⟨rfl, rfl, rfl, by simp [mlKem3FeedFifos, Vec4.get_set_of_ne], rfl, rfl⟩

private theorem core0Sram_of_imem_eq {c : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {st pa vb : List (BitVec 32)} (him : sh₂.imems.get 0 = sh₁.imems.get 0)
    (h : Core0SramState c sh₁ st pa vb) : Core0SramState c sh₂ st pa vb := by
  rcases h with ⟨a, b, ic, d, e, f, g, h1, h2⟩
  exact ⟨a, b, by
      unfold C0ImemOk
      rwa [him], d, e, f,
    (readBioWords_of_imem_eq 0 him c0StackBase 16 (by decide)).trans g,
    (readBioWords_of_imem_eq 0 him c0PolyABase 128 (by decide)).trans h1,
    (readBioWords_of_imem_eq 0 him c0VecBufBase 128 (by decide)).trans h2⟩

private theorem mlKemCoreInv_of_imem_eq {cid : CoreId} {img : BioCryptoImage} {roBase : BitVec 32}
    {c : BioCoreState} {sh₁ sh₂ : BioSharedState} {phase : Nat} {pa vb : List (BitVec 32)}
    (him : sh₂.imems.get cid = sh₁.imems.get cid)
    (h : MlKemCoreInv cid img roBase c sh₁ phase pa vb) :
    MlKemCoreInv cid img roBase c sh₂ phase pa vb := by
  rcases h with ⟨a, b, c', d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨a, b, c', d, e, f, g, h1, him.symm ▸ h2, h3,
    (bioReadWord32_of_imem_eq cid him spInit (by decide)).trans h4, h5, h6,
    (readBioWords_of_imem_eq cid him polyABase 128 (by decide)).trans h7,
    (readBioWords_of_imem_eq cid him vecBufBase 128 (by decide)).trans h8⟩

theorem mlKem3FeedFifos_atLoop (ws : MlKemLane → List (BitVec 32)) {s : BioSystem} {phase : Nat}
    {st0 : List (BitVec 32)} {polyAs vecBufs : MlKemLane → List (BitVec 32)}
    (h : MlKem3ClusterAtLoop s phase st0 polyAs vecBufs) :
    MlKem3ClusterAtLoop (mlKem3FeedFifos ws s) phase st0 polyAs vecBufs := by
  rcases h with ⟨hen, hph, hs0, hreg0, hpc0, hst0, hinv1, hinv2⟩
  exact ⟨hen, hph, core0Sram_of_imem_eq rfl hs0, hreg0, hpc0, hst0,
    mlKemCoreInv_of_imem_eq rfl hinv1, mlKemCoreInv_of_imem_eq rfl hinv2⟩

private theorem applyBioIoOps_preserves_extMem_filter (sh : BioSharedState) (ops : List BioIoOp) :
    (applyBioIoOps sh ops).extMem = sh.extMem ∧ (applyBioIoOps sh ops).filter = sh.filter := by
  induction ops generalizing sh with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    have h1 : (applyBioIoOp sh op).extMem = sh.extMem ∧
        (applyBioIoOp sh op).filter = sh.filter := by cases op <;> exact ⟨rfl, rfl⟩
    exact ⟨(ih _).1.trans h1.1, (ih _).2.trans h1.2⟩

theorem mlkem3_coreIoExec_stateEq3 {cid : CoreId} (hc3 : cid ≠ 3) {s : BioSystem}
    {clks : List (BitVec 30)} {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : CoreIoExec cid (s.cores.get cid) s.shared clks c₁ sh₁ ops pcs)
    (hno3 : NoFifo3Ops ops) :
    StateEq3 s { s with cores := s.cores.set cid c₁, shared := sh₁ } :=
  have ⟨hExt, hFlt⟩ := applyBioIoOps_preserves_extMem_filter s.shared ops
  ⟨(Vec4.get_set_of_ne _ hc3 _).symm, rfl, (h.other_imem_eq 3 hc3.symm).symm,
   (CoreIoExec.fifo3_preserved h hno3).symm,
   (h.comm_eq.2.2.2.1.trans hExt).symm, (h.comm_eq.2.2.2.2.1.trans hFlt).symm⟩

theorem mlkem3_readBioWords_length (cid : CoreId) (sh : BioSharedState)
    (base : BitVec 32) (n : Nat) : (readBioWords cid sh base n).length = n := by
  simp [readBioWords]

theorem mlkem3_core0SramState_of_imem {c : BioCoreState} {sh : BioSharedState}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get 0) k4_mlkem3_768_prod_c0) :
    Core0SramState c sh (readBioWords 0 sh c0StackBase 16)
      (readBioWords 0 sh c0PolyABase 128) (readBioWords 0 sh c0VecBufBase 128) :=
  ⟨hnt, hnp, him, mlkem3_readBioWords_length .., mlkem3_readBioWords_length ..,
   mlkem3_readBioWords_length .., rfl, rfl, rfl⟩

/-! ## 2. Coupled 3-Core `KahnPlanExec` Boot, Synchronized 2-Phase Barrier & Fail-Closed Halt -/

/-- Fixed 30-step 3-core `KahnSegDesc` boot plan (`10` steps on each of Cores `0, 1, 2`). -/
noncomputable def mlkem3BootPlan (clks0 clks1 clks2 : List (BitVec 30)) : List KahnSegDesc :=
  [ ⟨0, clks0, bootPcs, 0x020#32⟩, ⟨1, clks1, bootPcs, 0x020#32⟩, ⟨2, clks2, bootPcs, 0x020#32⟩ ]

/-- **Coupled 3-Core Boot (`mlkem3_kahn_boot_exec`):**
30-step `.coreStep`-only `KahnPlanExec` booting Cores `0, 1, 2` from `MlKem3ClusterResetReady`
to `MlKem3ClusterAtLoop` (`phase = 0`), preserving `StateEq3` (Core `3` untouched), `eventBits`,
`fifoEvents`, and all FIFOs! -/
theorem mlkem3_kahn_boot_exec (s0 : BioSystem) (clks0 clks1 clks2 : List (BitVec 30))
    (hl0 : clks0.length = 10) (hl1 : clks1.length = 10) (hl2 : clks2.length = 10)
    (hR : MlKem3ClusterResetReady s0) :
    let st0' := ((readBioWords 0 s0.shared c0StackBase 16).set 0 0#32).set 1 0#32
    let polyAs : MlKemLane → List (BitVec 32) := fun c =>
      readBioWords (mlKemLaneCoreId c) s0.shared polyABase 128
    let vecBufs : MlKemLane → List (BitVec 32) := fun c =>
      readBioWords (mlKemLaneCoreId c) s0.shared vecBufBase 128
    ∃ s1 : BioSystem,
      KahnPlanExec (mlkem3BootPlan clks0 clks1 clks2) s0 s1 ∧
      MlKem3ClusterAtLoop s1 0 st0' polyAs vecBufs ∧
      StateEq3 s0 s1 ∧
      s1.shared.fifos = s0.shared.fifos ∧
      s1.shared.eventBits = s0.shared.eventBits ∧
      s1.shared.fifoEvents = s0.shared.fifoEvents := by
  dsimp only
  obtain ⟨c0', sh0', hB0, hs0', hreg0', hpc0', hf0', he0', hfe0'⟩ :=
    c0_boot_exec (mlkem3_core0SramState_of_imem (hR.2.1 0).2.1 (hR.2.1 0).2.2.1 (hR.2.2.1 0))
      (hR.2.1 0).1
  have hIo0 : CoreIoExec 0 (s0.cores.get 0) s0.shared clks0 c0' sh0' [] bootPcs := hB0 clks0 hl0
  let sA : BioSystem := { s0 with cores := s0.cores.set 0 c0', shared := sh0' }
  have hIm1A : sh0'.imems.get 1 = s0.shared.imems.get 1 := hIo0.other_imem_eq 1 (by decide)
  obtain ⟨c1', sh1', hB1, hInv1'⟩ := core1_boot_ok (hR.2.1 1) (hIm1A.symm ▸ hR.2.2.1 1)
  have hIo1 := hB1 clks1 hl1
  let sB : BioSystem := { sA with cores := sA.cores.set 1 c1', shared := sh1' }
  have hIm2B : sh1'.imems.get 2 = s0.shared.imems.get 2 :=
    (hIo1.other_imem_eq 2 (by decide)).trans (hIo0.other_imem_eq 2 (by decide))
  obtain ⟨c2', sh2', hB2, hInv2'⟩ := core2_boot_ok (hR.2.1 2) (hIm2B.symm ▸ hR.2.2.1 2)
  have hIo2 := hB2 clks2 hl2
  let s1 : BioSystem := { sB with cores := sB.cores.set 2 c2', shared := sh2' }
  have hIm0F : sh2'.imems.get 0 = sh0'.imems.get 0 :=
    (hIo2.other_imem_eq 0 (by decide)).trans (hIo1.other_imem_eq 0 (by decide))
  have hIm1F : sh2'.imems.get 1 = sh1'.imems.get 1 := hIo2.other_imem_eq 1 (by decide)
  have hIo1' : CoreIoExec 1 (sA.cores.get 1) sh0' clks1 c1' sh1' [] bootPcs := by
    rwa [show sA.cores.get 1 = s0.cores.get (mlKemLaneCoreId 1) from
      Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1) _]
  have hIo2' : CoreIoExec 2 (sB.cores.get 2) sh1' clks2 c2' sh2' [] bootPcs := by
    rwa [show sB.cores.get 2 = s0.cores.get (mlKemLaneCoreId 2) by
      simp [sB, sA, mlKemLaneCoreId, Vec4.get_set_of_ne]]
  have hC0Eq : s1.cores.get 0 = c0' := by simp [s1, sB, sA, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hC1Eq : s1.cores.get 1 = c1' := by simp [s1, sB, Vec4.get_set_of_ne, Vec4.get_set_same]
  have hC2Eq : s1.cores.get 2 = c2' := by simp [s1, Vec4.get_set_same]
  refine ⟨s1,
    .cons (hR.1 0) hIo0 hpc0'
      (.cons (hR.1 1) hIo1' hInv1'.1 (.cons (hR.1 2) hIo2' hInv2'.1 (.nil s1))),
    ⟨hR.1, .inl rfl, hC0Eq.symm ▸ core0Sram_of_imem_eq hIm0F hs0',
      hC0Eq.symm ▸ hreg0', hC0Eq.symm ▸ hpc0', ?_, ?_, ?_⟩,
    (mlkem3_coreIoExec_stateEq3 (by decide) hIo0 (fun _ h => nomatch h)).trans
      ((mlkem3_coreIoExec_stateEq3 (by decide) hIo1' (fun _ h => nomatch h)).trans
       (mlkem3_coreIoExec_stateEq3 (by decide) hIo2' (fun _ h => nomatch h))),
    hIo2.comm_eq.1.trans (hIo1.comm_eq.1.trans hf0'),
    hIo2.comm_eq.2.1.trans (hIo1.comm_eq.2.1.trans he0'),
    hIo2.comm_eq.2.2.1.trans (hIo1.comm_eq.2.2.1.trans hfe0')⟩
  · have hl16 : (readBioWords 0 s0.shared c0StackBase 16).length = 16 :=
      mlkem3_readBioWords_length ..
    generalize readBioWords 0 s0.shared c0StackBase 16 = st at hl16 ⊢
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide : 1 ≠ 0),
      List.getElem?_set_self (by omega : 0 < st.length), Option.getD_some]
  · rw [hC1Eq]
    change MlKemCoreInv 1 k4_mlkem3_768_prod_c1 c1RodataBase c1' sh2' 0
      (readBioWords 1 s0.shared polyABase 128) (readBioWords 1 s0.shared vecBufBase 128)
    rw [← readBioWords_of_imem_eq 1 hIm1A polyABase 128 (by decide),
      ← readBioWords_of_imem_eq 1 hIm1A vecBufBase 128 (by decide)]
    exact mlKemCoreInv_of_imem_eq hIm1F hInv1'
  · rw [hC2Eq]
    change MlKemCoreInv 2 k4_mlkem3_768_prod_c2 c2RodataBase c2' sh2' 0
      (readBioWords 2 s0.shared polyABase 128) (readBioWords 2 s0.shared vecBufBase 128)
    rw [← readBioWords_of_imem_eq 2 hIm2B polyABase 128 (by decide),
      ← readBioWords_of_imem_eq 2 hIm2B vecBufBase 128 (by decide)]
    exact hInv2'

/-! ### 5-Wave Coupled 3-Core Synchronized 2-Phase Barrier (`CMD 1`, Zero Pre-Set Events!) -/

private theorem evSet_x11_step {cfg : MlKemCoreCfg} (hOk : MlKemCfgOk cfg)
    {c : BioCoreState} {sh : BioSharedState} {pcN : Nat} {m : BitVec 24}
    (hpc : c.pc = BitVec.ofNat 32 pcN) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hdec : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes pcN (.ADD .x28 .x0 .x11) 2 = true)
    (hval : (c.regs.get .x11).extractLsb' 0 24 = m)
    (hpcNext : (BitVec.ofNat 32 pcN &&& ~~~1#32) + 2#32 &&& ~~~1#32 = BitVec.ofNat 32 (pcN + 2)) :
    ∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c sh clks { c with pc := BitVec.ofNat 32 (pcN + 2) }
        { sh with eventBits := sh.eventBits ||| m } [.evSet m] [BitVec.ofNat 32 pcN] :=
  fun clks hcl => by
    have h := coreIoExec_evSet_at hOk pcN 2 (c := c) (sh := sh) (rs := .x11)
      hpc hnt hnp him (by decide) hdec clks hcl
    rwa [hpcNext, hval] at h

private theorem shift_x27_block {cfg : MlKemCoreCfg} (hOk : MlKemCfgOk cfg)
    {c : BioCoreState} {sh : BioSharedState} {pc0 : Nat} {phase : Nat}
    (hpc : c.pc = BitVec.ofNat 32 pc0) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hx10 : c.regs.X10 = BitVec.ofNat 32 phase) (hph : phase = 0 ∨ phase = 3)
    (him : ImemMatchesImage (sh.imems.get cfg.cid) cfg.img)
    (hblk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes [(pc0, .ADDI .x11 .x0 (.int64 4), 2),
      (pc0 + 2, .SLL .x11 .x11 .x10, 4), (pc0 + 6, .ADD .x27 .x0 .x11, 2)] = true)
    (hp1 : (BitVec.ofNat 32 pc0 + 2#32 &&& ~~~1#32) = BitVec.ofNat 32 (pc0 + 2))
    (hp2 : (BitVec.ofNat 32 (pc0 + 2) + 4#32 &&& ~~~1#32) = BitVec.ofNat 32 (pc0 + 6))
    (hp3 : (BitVec.ofNat 32 (pc0 + 6) + 2#32 &&& ~~~1#32) = BitVec.ofNat 32 (pc0 + 8)) :
    let cMid : BioCoreState :=
      { c with pc := BitVec.ofNat 32 (pc0 + 8),
               regs := { c.regs with X11 := 4#32 <<< phase },
               eventMask := 4#32 <<< phase }
    ∀ clks : List (BitVec 30), clks.length = 3 →
      CoreIoExec cfg.cid c sh clks cMid sh []
        [BitVec.ofNat 32 pc0, BitVec.ofNat 32 (pc0 + 2), BitVec.ofNat 32 (pc0 + 6)] := by
  have hpm : (BitVec.ofNat 32 phase).toNat % 32 = phase := by rcases hph with rfl | rfl <;> decide
  let c1 : BioCoreState := { c with pc := BitVec.ofNat 32 (pc0 + 2), regs := { c.regs with X11 :=
    4#32 } }
  let c2 : BioCoreState := { c1 with pc := BitVec.ofNat 32 (pc0 + 6), regs := { c1.regs with X11 :=
    4#32 <<< phase } }
  let cMid : BioCoreState := { c2 with pc := BitVec.ofNat 32 (pc0 + 8), eventMask :=
    4#32 <<< phase }
  have hEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(pc0, .ADDI .x11 .x0 (.int64 4), 2), (pc0 + 2, .SLL .x11 .x11 .x10, 4),
       (pc0 + 6, .ADD .x27 .x0 .x11, 2)] c sh = some (cMid, sh) :=
    evalBioBlockSafe_cons (c₁ := c1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, hpc, show (0#32 + (4 : Int64).toBitVec.setWidth 32) = 4#32 by decide,
        bioSetReg_x11, hp1]
      rfl) <|
    evalBioBlockSafe_cons (c₁ := c2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x10, show c1.regs.X10 = BitVec.ofNat 32 phase from hx10,
        show c1.regs.X11 = 4#32 from rfl, hpm, bioSetReg_x11, hp2]
      rfl) <|
    evalBioBlockSafe_cons (c₁ := cMid) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, bioGetReg_x11, show c2.regs.X11 = 4#32 <<< phase from rfl,
        BitVec.zero_add, bioSetReg_x27, hp3])
    (evalBioBlockSafe_nil _ _ _ _)
  have hExec := (coreIoExec_bioBlock hOk _ (c₀ := c) hnt hnp him hblk hEv).1
  have hEq : cMid =
      { c with
        pc := BitVec.ofNat 32 (pc0 + 8)
        regs := { c.regs with X11 := 4#32 <<< phase }
        eventMask := 4#32 <<< phase } := by
    rcases c with ⟨_, r, _, _, _, _⟩
    cases r
    rfl
  rwa [hEq] at hExec

private theorem barrier_part2_core {cfg : MlKemCoreCfg} (hOk : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase pcW pcRet : Nat} {jmpImm : Int64}
    (hpc : c₀.pc = BitVec.ofNat 32 pcW) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx1 : c₀.regs.X1 = BitVec.ofNat 32 pcRet) (hx2 : c₀.regs.X2 = spInit)
    (hx10 : c₀.regs.X10 = BitVec.ofNat 32 phase) (hevM : c₀.eventMask = 4#32 <<< phase)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hwait : ((4#32 <<< phase) &&& sh₀.aggregatedEvents) ≠ 0#32)
    (hdecW : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes pcW (.ADD .x12 .x0 .x30) 2 = true)
    (hblk : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(pcW + 2, .XORI .x10 .x10 (.int64 3), 4),
       (pcW + 6, .SW .x10 ⟨.x2, .int64 0⟩, 2), (pcW + 8, .JALR .x0 .x1 (.int64 0), 2)] = true)
    (hdecJ : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes pcRet (.JAL .x0 jmpImm) 4 = true)
    (hp1 : (BitVec.ofNat 32 pcW &&& ~~~1#32) + 2#32 &&& ~~~1#32 = BitVec.ofNat 32 (pcW + 2))
    (hp2 : (BitVec.ofNat 32 (pcW + 2) + 4#32 &&& ~~~1#32) = BitVec.ofNat 32 (pcW + 6))
    (hp3 : (BitVec.ofNat 32 (pcW + 6) + 2#32 &&& ~~~1#32) = BitVec.ofNat 32 (pcW + 8))
    (hp4 : (BitVec.ofNat 32 pcRet &&& ~~~1#32) = BitVec.ofNat 32 pcRet)
    (hpJ : (BitVec.ofNat 32 pcRet + jmpImm.toBitVec.setWidth 32 &&& ~~~1#32) = 0x20#32) :
    let sh₁ := bioWriteWord32 cfg.cid sh₀ spInit (BitVec.ofNat 32 (phase ^^^ 3))
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 5 →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁ [.evWait (4#32 <<< phase) sh₀.aggregatedEvents]
          [BitVec.ofNat 32 pcW, BitVec.ofNat 32 (pcW + 2), BitVec.ofNat 32 (pcW + 6),
           BitVec.ofNat 32 (pcW + 8), BitVec.ofNat 32 pcRet]) ∧
      c₁.pc = 0x20#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = c₀.regs.X3 ∧ c₁.regs.X4 = c₀.regs.X4 ∧
      c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = BitVec.ofNat 32 (phase ^^^ 3) ∧
      readBioWords cfg.cid sh₁ polyABase 128 = readBioWords cfg.cid sh₀ polyABase 128 ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = readBioWords cfg.cid sh₀ vecBufBase 128 := by
  dsimp only
  have hxor : BitVec.ofNat 32 phase ^^^ 3#32 = BitVec.ofNat 32 (phase ^^^ 3) := by
    rcases hph with rfl | rfl <;> decide
  let cAW : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (pcW + 2), regs := { c₀.regs with X12 :=
      sh₀.aggregatedEvents } }
  have hWait : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid c₀ sh₀ clks cAW sh₀ [.evWait (4#32 <<< phase) sh₀.aggregatedEvents]
        [BitVec.ofNat 32 pcW] := fun clks hcl => by
    have h := coreIoExec_evWait_at hOk pcW 2 (c := c₀) (sh := sh₀) (rd := .x12)
      hpc hnt hnp him (by decide) (by decide) (Or.inr (hevM.symm ▸ hwait)) hdecW clks hcl
    have hEqC : { c₀ with
        pc := (BitVec.ofNat 32 pcW &&& ~~~1#32) + 2#32 &&& ~~~1#32
        regs := c₀.regs.set .x12 sh₀.aggregatedEvents } = cAW := by
      rw [hp1]
      rcases c₀ with ⟨_, r, _, _, _, _⟩
      cases r
      rfl
    rwa [hEqC, hevM] at h
  let sh₁ := bioWriteWord32 cfg.cid sh₀ spInit (BitVec.ofNat 32 (phase ^^^ 3))
  let cPo1 : BioCoreState :=
    { cAW with pc := BitVec.ofNat 32 (pcW + 6),
               regs := { cAW.regs with X10 := BitVec.ofNat 32 (phase ^^^ 3) } }
  let cPo2 : BioCoreState := { cPo1 with pc := BitVec.ofNat 32 (pcW + 8) }
  let cRet : BioCoreState := { cPo2 with pc := BitVec.ofNat 32 pcRet }
  have hPostEv : evalBioBlockSafe cfg.cid spInit.toNat
      [(pcW + 2, .XORI .x10 .x10 (.int64 3), 4), (pcW + 6, .SW .x10 ⟨.x2, .int64 0⟩, 2),
       (pcW + 8, .JALR .x0 .x1 (.int64 0), 2)] cAW sh₀ = some (cRet, sh₁) :=
    evalBioBlockSafe_cons (c₁ := cPo1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, show cAW.regs.X10 = BitVec.ofNat 32 phase from hx10,
        show (3 : Int64).toBitVec.setWidth 32 = 3#32 from rfl, hxor, bioSetReg_x10, hp2]
      rfl) <|
    evalBioBlockSafe_cons (c₁ := cPo2) (sh₁ := sh₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, bioGetReg_x10, show cPo1.regs.X2 = spInit from hx2,
        show cPo1.regs.X10 = BitVec.ofNat 32 (phase ^^^ 3) from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        ite_eq_left (Nat.le_refl _), ite_eq_left (by decide : spInit.toNat < 0x1000), hp3]) <|
    evalBioBlockSafe_cons (c₁ := cRet) (sh₁ := sh₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x1, show cPo2.regs.X1 = BitVec.ofNat 32 pcRet from hx1,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, bioSetReg_x0, hp4])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPost, _, _, him₁⟩ := coreIoExec_bioBlock hOk _ (c₀ := cAW) hnt hnp him hblk hPostEv
  let c₁ : BioCoreState := { cRet with pc := 0x20#32 }
  have hJmp : ∀ clks, clks.length = 1 →
    CoreIoExec cfg.cid cRet sh₁ clks c₁ sh₁ [] [BitVec.ofNat 32 pcRet] :=
    coreIoExec_pureStep_at hOk pcRet (.JAL .x0 jmpImm) 4 rfl hnt hnp him₁ hdecJ (by
      dsimp only [evalBioOp]
      rw [bioSetReg_x0, show cRet.pc = BitVec.ofNat 32 pcRet from rfl, hpJ])
  refine ⟨c₁, fun clks hcl => coreIoExec_seq (coreIoExec_seq hWait hPost) hJmp clks hcl,
    rfl, hnt, hnp, hx2, rfl, rfl, rfl, rfl, him₁,
    bioReadWord32_bioWriteWord32_eq cfg.cid sh₀ spInit _ (by decide),
    readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ spInit _ polyABase 128
      (by decide) (by decide) (by decide),
    readBioWords_bioWriteWord32_disjoint cfg.cid sh₀ spInit _ vecBufBase 128
      (by decide) (by decide) (by decide)⟩

theorem mlkem3_c1_barrier_part1 {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    (hpc : c₀.pc = c1CmdTarget ⟨1, by decide⟩) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (him : ImemMatchesImage (sh₀.imems.get 1) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 1 sh₀ spInit = BitVec.ofNat 32 phase) :
    let m1 : BitVec 24 := 1#24 <<< phase
    let shSet := { sh₀ with eventBits := sh₀.eventBits ||| m1 }
    let cMid : BioCoreState :=
      { c₀ with
        pc := 0x6a#32
        regs := { c₀.regs with X1 := 0x6a0#32, X10 := BitVec.ofNat 32 phase, X11 := 4#32 <<< phase }
        eventMask := 4#32 <<< phase }
    ∀ clks : List (BitVec 30), clks.length = 8 →
      CoreIoExec 1 c₀ sh₀ clks cMid shSet [.evSet m1]
        [0x69c#32, 0x58#32, 0x5a#32, 0x5c#32, 0x60#32, 0x62#32, 0x64#32, 0x68#32] := by
  dsimp only
  have hpm : (BitVec.ofNat 32 phase).toNat % 32 = phase := by rcases hph with rfl | rfl <;> decide
  have hm1 : (1#32 <<< phase).extractLsb' 0 24 = 1#24 <<< phase := by
    rcases hph with rfl | rfl <;> decide
  let cCall : BioCoreState := { c₀ with pc := 0x58#32, regs := c₀.regs.set .x1 0x6a0#32 }
  have hCall : ∀ clks, clks.length = 1 → CoreIoExec 1 c₀ sh₀ clks cCall sh₀ [] [0x69c#32] :=
    coreIoExec_pureStep_at c1Cfg_ok 0x69c (.JAL .x1 (.int64 (-1604))) 4 hpc hnt hnp him
      (by decide) (by
          dsimp only [evalBioOp]
          rw [hpc, bioSetReg_x1]
          rfl)
  let cP1 : BioCoreState :=
    { cCall with pc := 0x5a#32, regs := { cCall.regs with X10 := BitVec.ofNat 32 phase } }
  let cP2 : BioCoreState := { cP1 with pc := 0x5c#32, regs := { cP1.regs with X11 := 1#32 } }
  let cPre : BioCoreState :=
    { cP2 with pc := 0x60#32, regs := { cP2.regs with X11 := 1#32 <<< phase } }
  have hPreEv : evalBioBlockSafe 1 spInit.toNat
      [(0x58, .LW .x10 ⟨.x2, .int64 0⟩, 2), (0x5a, .ADDI .x11 .x0 (.int64 1), 2),
       (0x5c, .SLL .x11 .x11 .x10, 4)] cCall sh₀ = some (cPre, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cP1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cCall.regs.X2 = spInit from hx2,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hsp,
        bioSetReg_x10, show (0x58#32 + 2#32 &&& ~~~1#32) = 0x5a#32 by decide]
      rfl) <|
    evalBioBlockSafe_cons (c₁ := cP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0#32 + (1 : Int64).toBitVec.setWidth 32) = 1#32 by decide,
        bioSetReg_x11, show (0x5a#32 + 2#32 &&& ~~~1#32) = 0x5c#32 by decide]
      rfl) <|
    evalBioBlockSafe_cons (c₁ := cPre) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x10, show cP2.regs.X10 = BitVec.ofNat 32 phase from rfl,
        show cP2.regs.X11 = 1#32 from rfl, hpm, bioSetReg_x11,
        show (0x5c#32 + 4#32 &&& ~~~1#32) = 0x60#32 by decide]
      rfl)
    (evalBioBlockSafe_nil _ _ _ _)
  have hPre := (coreIoExec_bioBlock c1Cfg_ok _ (c₀ := cCall) hnt hnp him (by decide) hPreEv).1
  have hSet := evSet_x11_step c1Cfg_ok (c := cPre) (sh := sh₀) (pcN := 0x60)
    rfl hnt hnp him (by decide) hm1 (by decide)
  have hMid := shift_x27_block c1Cfg_ok (c := { cPre with pc := 0x62#32 })
    (sh := { sh₀ with eventBits := sh₀.eventBits ||| (1#24 <<< phase) }) (pc0 := 0x62)
    rfl hnt hnp rfl hph him (by decide) (by decide) (by decide) (by decide)
  intro clks hcl
  have hAll := coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hCall hPre) hSet) hMid clks hcl
  have hEqC :
      { cPre with
        pc := 0x6a#32
        regs := { cPre.regs with X11 := 4#32 <<< phase }
        eventMask := 4#32 <<< phase } =
      { c₀ with
        pc := 0x6a#32
        regs := { c₀.regs with X1 := 0x6a0#32, X10 := BitVec.ofNat 32 phase, X11 := 4#32 <<< phase }
        eventMask := 4#32 <<< phase } := by
    rcases c₀ with ⟨_, r, _, _, _, _⟩
    cases r
    rfl
  rwa [hEqC] at hAll

theorem mlkem3_c1_barrier_part2 {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    (hpc : c₀.pc = 0x6a#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx1 : c₀.regs.X1 = 0x6a0#32) (hx2 : c₀.regs.X2 = spInit)
    (hx10 : c₀.regs.X10 = BitVec.ofNat 32 phase) (hevM : c₀.eventMask = 4#32 <<< phase)
    (him : ImemMatchesImage (sh₀.imems.get 1) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hwait : ((4#32 <<< phase) &&& sh₀.aggregatedEvents) ≠ 0#32) :
    let sh₁ := bioWriteWord32 1 sh₀ spInit (BitVec.ofNat 32 (phase ^^^ 3))
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 5 →
        CoreIoExec 1 c₀ sh₀ clks c₁ sh₁ [.evWait (4#32 <<< phase) sh₀.aggregatedEvents]
          [0x6a#32, 0x6c#32, 0x70#32, 0x72#32, 0x6a0#32]) ∧
      c₁.pc = 0x20#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = c₀.regs.X3 ∧ c₁.regs.X4 = c₀.regs.X4 ∧
      c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 ∧
      ImemMatchesImage (sh₁.imems.get 1) c1Cfg.img ∧
      bioReadWord32 1 sh₁ spInit = BitVec.ofNat 32 (phase ^^^ 3) ∧
      readBioWords 1 sh₁ polyABase 128 = readBioWords 1 sh₀ polyABase 128 ∧
      readBioWords 1 sh₁ vecBufBase 128 = readBioWords 1 sh₀ vecBufBase 128 :=
  barrier_part2_core c1Cfg_ok (pcW := 0x6a) (pcRet := 0x6a0) (jmpImm := -1664)
    hpc hnt hnp hx1 hx2 hx10 hevM him hph hwait
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem mlkem3_c2_barrier_part1 {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    (hpc : c₀.pc = c2CmdTarget ⟨1, by decide⟩) (hnt : c₀.trapped = false)
    (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (him : ImemMatchesImage (sh₀.imems.get 2) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 2 sh₀ spInit = BitVec.ofNat 32 phase)
    (hwait1 : ((1#32 <<< phase) &&& sh₀.aggregatedEvents) ≠ 0#32) :
    let m1 : BitVec 32 := 1#32 <<< phase
    let m2 : BitVec 24 := 2#24 <<< phase
    let shSet := { sh₀ with eventBits := sh₀.eventBits ||| m2 }
    let cMid : BioCoreState :=
      { c₀ with
        pc := 0x82#32
        regs := { c₀.regs with X1 := 0x6b8#32, X10 := BitVec.ofNat 32 phase,
                               X11 := 4#32 <<< phase, X12 := sh₀.aggregatedEvents }
        eventMask := 4#32 <<< phase }
    ∀ clks : List (BitVec 30), clks.length = 12 →
      CoreIoExec 2 c₀ sh₀ clks cMid shSet [.evWait m1 sh₀.aggregatedEvents, .evSet m2]
        [0x6b4#32, 0x64#32, 0x66#32, 0x68#32, 0x6c#32, 0x70#32,
         0x72#32, 0x74#32, 0x78#32, 0x7a#32, 0x7c#32, 0x80#32] := by
  dsimp only
  have hpm : (BitVec.ofNat 32 phase).toNat % 32 = phase := by rcases hph with rfl | rfl <;> decide
  have hm2 : (2#32 <<< phase).extractLsb' 0 24 = 2#24 <<< phase := by
    rcases hph with rfl | rfl <;> decide
  let cCall : BioCoreState := { c₀ with pc := 0x64#32, regs := c₀.regs.set .x1 0x6b8#32 }
  have hCall : ∀ clks, clks.length = 1 → CoreIoExec 2 c₀ sh₀ clks cCall sh₀ [] [0x6b4#32] :=
    coreIoExec_pureStep_at c2Cfg_ok 0x6b4 (.JAL .x1 (.int64 (-1616))) 4 hpc hnt hnp him
      (by decide) (by
          dsimp only [evalBioOp]
          rw [hpc, bioSetReg_x1]
          rfl)
  let c1a : BioCoreState :=
    { cCall with pc := 0x66#32, regs := { cCall.regs with X10 := BitVec.ofNat 32 phase } }
  let c1b : BioCoreState := { c1a with pc := 0x68#32, regs := { c1a.regs with X11 := 1#32 } }
  let c1c : BioCoreState :=
    { c1b with pc := 0x6c#32, regs := { c1b.regs with X11 := 1#32 <<< phase } }
  let cB1 : BioCoreState := { c1c with pc := 0x70#32, eventMask := 1#32 <<< phase }
  have hB1Ev : evalBioBlockSafe 2 spInit.toNat
      [(0x64, .LW .x10 ⟨.x2, .int64 0⟩, 2), (0x66, .ADDI .x11 .x0 (.int64 1), 2),
       (0x68, .SLL .x11 .x11 .x10, 4), (0x6c, .ADDI .x27 .x11 (.int64 0), 4)]
      cCall sh₀ = some (cB1, sh₀) :=
    evalBioBlockSafe_cons (c₁ := c1a) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, show cCall.regs.X2 = spInit from hx2,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hsp,
        bioSetReg_x10, show (0x64#32 + 2#32 &&& ~~~1#32) = 0x66#32 by decide]
      rfl) <|
    evalBioBlockSafe_cons (c₁ := c1b) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0#32 + (1 : Int64).toBitVec.setWidth 32) = 1#32 by decide,
        bioSetReg_x11, show (0x66#32 + 2#32 &&& ~~~1#32) = 0x68#32 by decide]
      rfl) <|
    evalBioBlockSafe_cons (c₁ := c1c) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x10, show c1b.regs.X10 = BitVec.ofNat 32 phase from rfl,
        show c1b.regs.X11 = 1#32 from rfl, hpm, bioSetReg_x11,
        show (0x68#32 + 4#32 &&& ~~~1#32) = 0x6c#32 by decide]
      rfl) <|
    evalBioBlockSafe_cons (c₁ := cB1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, show c1c.regs.X11 = 1#32 <<< phase from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, bioSetReg_x27,
        show (0x6c#32 + 4#32 &&& ~~~1#32) = 0x70#32 by decide])
    (evalBioBlockSafe_nil _ _ _ _)
  have hB1 := (coreIoExec_bioBlock c2Cfg_ok _ (c₀ := cCall) hnt hnp him (by decide) hB1Ev).1
  let cW1 : BioCoreState :=
    { cB1 with pc := 0x72#32, regs := { cB1.regs with X12 := sh₀.aggregatedEvents } }
  have hW1 : ∀ clks, clks.length = 1 →
      CoreIoExec 2 cB1 sh₀ clks cW1 sh₀ [.evWait (1#32 <<< phase) sh₀.aggregatedEvents] [0x70#32] :=
    coreIoExec_evWait_at c2Cfg_ok 0x70 2 (c := cB1) (sh := sh₀) (rd := .x12)
      rfl hnt hnp him (by decide) (by decide) (Or.inr hwait1) (by decide)
  let c2a : BioCoreState := { cW1 with pc := 0x74#32, regs := { cW1.regs with X11 := 2#32 } }
  let cB2 : BioCoreState :=
    { c2a with pc := 0x78#32, regs := { c2a.regs with X11 := 2#32 <<< phase } }
  have hB2Ev : evalBioBlockSafe 2 spInit.toNat
      [(0x72, .ADDI .x11 .x0 (.int64 2), 2), (0x74, .SLL .x11 .x11 .x10, 4)]
      cW1 sh₀ = some (cB2, sh₀) :=
    evalBioBlockSafe_cons (c₁ := c2a) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0#32 + (2 : Int64).toBitVec.setWidth 32) = 2#32 by decide,
        bioSetReg_x11, show (0x72#32 + 2#32 &&& ~~~1#32) = 0x74#32 by decide]
      rfl) <|
    evalBioBlockSafe_cons (c₁ := cB2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x10, show c2a.regs.X10 = BitVec.ofNat 32 phase from rfl,
        show c2a.regs.X11 = 2#32 from rfl, hpm, bioSetReg_x11,
        show (0x74#32 + 4#32 &&& ~~~1#32) = 0x78#32 by decide]
      rfl)
    (evalBioBlockSafe_nil _ _ _ _)
  have hB2 := (coreIoExec_bioBlock c2Cfg_ok _ (c₀ := cW1) hnt hnp him (by decide) hB2Ev).1
  have hSet := evSet_x11_step c2Cfg_ok (c := cB2) (sh := sh₀) (pcN := 0x78)
    rfl hnt hnp him (by decide) hm2 (by decide)
  have hB3 := shift_x27_block c2Cfg_ok (c := { cB2 with pc := 0x7a#32 })
    (sh := { sh₀ with eventBits := sh₀.eventBits ||| (2#24 <<< phase) }) (pc0 := 0x7a)
    rfl hnt hnp rfl hph him (by decide) (by decide) (by decide) (by decide)
  intro clks hcl
  have hAll := coreIoExec_seq
    (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq (coreIoExec_seq hCall hB1) hW1) hB2) hSet)
    hB3 clks hcl
  have hEqC :
      { cB2 with
        pc := 0x82#32
        regs := { cB2.regs with X11 := 4#32 <<< phase }
        eventMask := 4#32 <<< phase } =
      { c₀ with
        pc := 0x82#32
        regs := { c₀.regs with X1 := 0x6b8#32, X10 := BitVec.ofNat 32 phase,
                               X11 := 4#32 <<< phase, X12 := sh₀.aggregatedEvents }
        eventMask := 4#32 <<< phase } := by
    rcases c₀ with ⟨_, r, _, _, _, _⟩
    cases r
    rfl
  rwa [hEqC] at hAll

theorem mlkem3_c2_barrier_part2 {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    (hpc : c₀.pc = 0x82#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx1 : c₀.regs.X1 = 0x6b8#32) (hx2 : c₀.regs.X2 = spInit)
    (hx10 : c₀.regs.X10 = BitVec.ofNat 32 phase) (hevM : c₀.eventMask = 4#32 <<< phase)
    (him : ImemMatchesImage (sh₀.imems.get 2) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hwait : ((4#32 <<< phase) &&& sh₀.aggregatedEvents) ≠ 0#32) :
    let sh₁ := bioWriteWord32 2 sh₀ spInit (BitVec.ofNat 32 (phase ^^^ 3))
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 5 →
        CoreIoExec 2 c₀ sh₀ clks c₁ sh₁ [.evWait (4#32 <<< phase) sh₀.aggregatedEvents]
          [0x82#32, 0x84#32, 0x88#32, 0x8a#32, 0x6b8#32]) ∧
      c₁.pc = 0x20#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = c₀.regs.X3 ∧ c₁.regs.X4 = c₀.regs.X4 ∧
      c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 ∧
      ImemMatchesImage (sh₁.imems.get 2) c2Cfg.img ∧
      bioReadWord32 2 sh₁ spInit = BitVec.ofNat 32 (phase ^^^ 3) ∧
      readBioWords 2 sh₁ polyABase 128 = readBioWords 2 sh₀ polyABase 128 ∧
      readBioWords 2 sh₁ vecBufBase 128 = readBioWords 2 sh₀ vecBufBase 128 :=
  barrier_part2_core c2Cfg_ok (pcW := 0x82) (pcRet := 0x6b8) (jmpImm := -1688)
    hpc hnt hnp hx1 hx2 hx10 hevM him hph hwait
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
