/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtChipLockstep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtCoreRefines
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Baochip1xRefinesKraken
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtChipStep2k
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Whole-Chip & Gate-Level Silicon Constant-Time Refinement of `Kraken.RISCV.CT`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtRefinesKraken`)

**CT-2 Capstone Module** (`0` `import all`, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) connecting `Kraken.RISCV.CT` (`ByteIsConstantTimeAt`,
`CtProfile.zkt`, `CtProfile.bao1x`) end-to-end to the full `11,548`-FF taped-out Baochip-1x
Quartz RTL (`qBaochip1xSiliconWrap`) and any CEC-verified `11,548`-FF gate-level silicon netlist
(`SiliconStepEquiv` / `Baochip1xSiliconCorrectness`):

1. **`baochip1xQuartz_ct_lockstep_of_kraken`**:
   Whole-chip `11,548`-FF `QuartzChipClosedRun` lockstep from `ByteIsConstantTimeAt .rv32im prof`
   (for any `prof.Refines .bao1x`, including `.zkt` and `.bao1x`), proving `t₁ = t₂`,
   bit-for-bit identical `quartzChipTimingTrace`, preserved `ChipPubStateEqNS`, `DebugAclkIdle`,
   `debugResetSync`, and `funcPost` on both final chip states.
2. **`baochip1xQuartz_ct_refines_kraken_zkt`**:
   Single-copy `ct.pdf` public hardware timing predictors `(hwCycles, hwObs)` + two-run hardware
   timing noninterference on `11,548`-FF `QuartzChipClosedRun` from
   `ByteIsConstantTimeAt .rv32im .zkt`.
3. **`baochip1xSilicon_ct_refines_kraken_zkt`** & **`baochip1xSilicon_ct_of_cert`**:
   Lifts `baochip1xQuartz_ct_refines_kraken_zkt` via `siliconChipClosedRun_iff_quartz` and
   `siliconChipTimingTrace_eq_quartz` / `siliconChipTimingTrace_of_cert` to ANY CEC-verified
   `11,548`-FF gate-level silicon netlist `(hBij, hStep)` and 1-line `Baochip1xSiliconCorrectness`
   certificate corollary.
4. **`baochip1xQuartz_ct_joint_lockstep`** & **`baochip1xSilicon_ct_joint_lockstep`**:
   Joint-induction whole-chip & silicon CT drivers parameterized by `Bao1xProgGuardPolicy` with
   **ZERO `CoreStepGuard`, ZERO `PipeGhost`, and ZERO `hNoEbreakAll`** hypotheses for CT-3!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AddrMap AxiTypes AxiFabric CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs CoreStageSpecs CacheSpecs DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete Baochip1xRefinesRv32 Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

private theorem quartzChipClosedRun_extract_vexBusStep
    {q0 : Baochip1xState.interp} {inputs : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace : Nat → ChipRams18} {envTrace coreEnv : Nat → Bao1xBusEnvState} {t : Nat}
    (hRun : QuartzChipClosedRun q0 inputs ramTrace envTrace t)
    (hPins : Bao1xCleanPinSchedule inputs t)
    (hCoup : ChipM2FabricCoupled q0 inputs ramTrace envTrace coreEnv t)
    {k : Nat} (hk : k < t) :
    let eff := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let st := fun j => qBaochip1xSiliconWrap.stateAt q0 eff j
    VexCoreBusStep (qget((st k) .vexCore), (ramTrace k).cache) (coreEnv k)
      (vexInOfBaochip1x (st k) (eff k))
      (qget((st (k + 1)) .vexCore), (ramTrace (k + 1)).cache) (coreEnv (k + 1)) := by
  extract_lets eff st
  have hEx := quartzChipClosedRun_extract_vexStep q0 inputs ramTrace envTrace t hRun hPins k hk
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change qget((st (k + 1)) .vexCore) = _; rw [hCoup.coreStepEquiv k hk]; exact hEx.2.1
  · change CacheRams16Step _ _ _; rw [hCoup.coreStepEquiv k hk]; exact hEx.2.2.1
  · change Bao1xBusEnvStep _ _ _; rw [hCoup.coreStepEquiv k hk]; exact hCoup.coreEnvStep k hk

private theorem coreBusStep_commit_kraken_one
    {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {g g' : PipeGhost}
    {ks : MachineState 32} {kPref : LeakTrace 32} {mid : MachineStateCT 32 → Prop}
    (hM2 : InM2Aperture baseAddr img.size)
    (hP : PipeGhostInv img baseAddr s env g) (hP' : PipeGhostInv img baseAddr s' env' g')
    (hStep : CoreBusStep s env inp s' env')
    (hRst : qget(inp.rst) = 0#1) (hDbg : DebugMooreQuiescent qget(inp.dbgMoore))
    (hF1 : qget((coreWbCommit s.1) .fire) = 1#1)
    (hDec : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData))
    (hRng : AddrInRange baseAddr img.size (absPc s.1))
    (hR : Bao1xKrakenRel s env g ks)
    (hStCT : byteStepCT .rv32im .bao1x img baseAddr ⟨ks, kPref⟩ mid) :
    ∃ ks', mid ⟨ks', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks⟩ ∧
      (KrakenDmemInM2 ks → KrakenDmemInM2 ks') ∧ Bao1xKrakenRel s' env' g' ks' := by
  have hB := (byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks, kPref⟩ mid).mp hStCT
  by_cases hD : KrakenDmemInM2 ks
  · obtain ⟨ks', ⟨hM, hD'⟩, hR'⟩ := coreBusStep_commit_refines_kraken_byteStep1 img baseAddr
      s s' env env' inp g g' ks _ hM2 hP hP' hStep hRst hDbg hF1 hDec
      hP'.bareMMode.hadExcZero hP'.bareMMode.excValidsZero hRng hR
      (byteStep1_preserves_dmemInM2 hD hB)
    exact ⟨ks', hM, fun _ => hD', hR'⟩
  · obtain ⟨ks', hM, hR'⟩ := coreBusStep_commit_refines_kraken_byteStep1 img baseAddr
      s s' env env' inp g g' ks _ hM2 hP hP' hStep hRst hDbg hF1 hDec
      hP'.bareMMode.hadExcZero hP'.bareMMode.excValidsZero hRng hR hB
    exact ⟨ks', hM, fun h => absurd h hD, hR'⟩

private theorem coreBusStep_ct_pair_kraken_step
    {img : ByteArray} {baseAddr ra : BitVec 32} {pubLeak : LeakTrace 32}
    {Post₁ Post₂ : MachineState 32 → Prop}
    {s₁ s₁' s₂ s₂' : CoreBridge.CoreWithRams} {env₁ env₁' env₂ env₂' : Bao1xBusEnvState}
    {inp₁ inp₂ : Core.CpuAclkIn.interp} {g₁ g₁' g₂ g₂' : PipeGhost}
    {ks₁ ks₂ : MachineState 32} {kPref : LeakTrace 32}
    (hM2 : InM2Aperture baseAddr img.size)
    (hP₁ : PipeGhostInv img baseAddr s₁ env₁ g₁) (hP₁' : PipeGhostInv img baseAddr s₁' env₁' g₁')
    (hP₂ : PipeGhostInv img baseAddr s₂ env₂ g₂) (hP₂' : PipeGhostInv img baseAddr s₂' env₂' g₂')
    (hStep₁ : CoreBusStep s₁ env₁ inp₁ s₁' env₁') (hStep₂ : CoreBusStep s₂ env₂ inp₂ s₂' env₂')
    (hRst₁ : qget(inp₁.rst) = 0#1) (hRst₂ : qget(inp₂.rst) = 0#1)
    (hDbg₁ : DebugMooreQuiescent qget(inp₁.dbgMoore))
    (hDbg₂ : DebugMooreQuiescent qget(inp₂.dbgMoore))
    (hDec₁ : (Fetch.FetchStateRec.ofQ (cpuFetch s₁.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s₁.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s₁.1)) .fetchData))
    (hDec₂ : (Fetch.FetchStateRec.ofQ (cpuFetch s₂.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s₂.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s₂.1)) .fetchData))
    (hFireEq : qget((coreWbCommit s₁.1) .fire) = qget((coreWbCommit s₂.1) .fire))
    (hBefore₁ : absPc s₁.1 ≠ ra) (hBefore₂ : absPc s₂.1 ≠ ra)
    (hR₁ : Bao1xKrakenRel s₁ env₁ g₁ ks₁) (hR₂ : Bao1xKrakenRel s₂ env₂ g₂ ks₂)
    (hev₁ : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ Post₁ st.ms ∧ st.leak = pubLeak)
      ⟨ks₁, kPref⟩)
    (hev₂ : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ Post₂ st.ms ∧ st.leak = pubLeak)
      ⟨ks₂, kPref⟩) :
    ∃ ks₁' ks₂' kPref',
      Bao1xKrakenRel s₁' env₁' g₁' ks₁' ∧ Bao1xKrakenRel s₂' env₂' g₂' ks₂' ∧
      (KrakenDmemInM2 ks₁ → KrakenDmemInM2 ks₁') ∧ (KrakenDmemInM2 ks₂ → KrakenDmemInM2 ks₂') ∧
      Eventually (byteStepCT .rv32im .bao1x img baseAddr)
        (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ Post₁ st.ms ∧ st.leak = pubLeak)
        ⟨ks₁', kPref'⟩ ∧
      Eventually (byteStepCT .rv32im .bao1x img baseAddr)
        (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ Post₂ st.ms ∧ st.leak = pubLeak)
        ⟨ks₂', kPref'⟩ := by
  rcases bv1_cases qget((coreWbCommit s₁.1) .fire) with hF0 | hF1
  · exact ⟨ks₁, ks₂, kPref,
      coreBusStep_stutter_preserves_kraken_rel img baseAddr s₁ s₁' env₁ env₁' inp₁ g₁ g₁' ks₁
        hP₁ hP₁' hStep₁ hRst₁ hDbg₁ hF0 hDec₁ hP₁'.bareMMode.hadExcZero
        hP₁'.bareMMode.excValidsZero hR₁,
      coreBusStep_stutter_preserves_kraken_rel img baseAddr s₂ s₂' env₂ env₂' inp₂ g₂ g₂' ks₂
        hP₂ hP₂' hStep₂ hRst₂ hDbg₂ (hFireEq.symm.trans hF0) hDec₂ hP₂'.bareMMode.hadExcZero
        hP₂'.bareMMode.excValidsZero hR₂,
      id, id, hev₁, hev₂⟩
  · have hKs₁Ne : ks₁.pc ≠ Int64.ofBitVec (ra.zeroExtend 64) :=
      hR₁.pcEq ▸ int64_zeroExtend_ne_ct hBefore₁
    have hKs₂Ne : ks₂.pc ≠ Int64.ofBitVec (ra.zeroExtend 64) :=
      hR₂.pcEq ▸ int64_zeroExtend_ne_ct hBefore₂
    have hRng₁ : AddrInRange baseAddr img.size (absPc s₁.1) :=
      addrInRange_of_pcInImage_ct (hR₁.pcEq ▸ pcInImage_of_eventually_ct_ne hev₁ hKs₁Ne)
    have hRng₂ : AddrInRange baseAddr img.size (absPc s₂.1) :=
      addrInRange_of_pcInImage_ct (hR₂.pcEq ▸ pcInImage_of_eventually_ct_ne hev₂ hKs₂Ne)
    have hΔ := byteStepDelta_eq_of_eventually_ct hev₁ hev₂ hKs₁Ne
    obtain ⟨mid₁, hSt₁CT, hCont₁⟩ := step_of_eventually_ct_ne hev₁ hKs₁Ne
    obtain ⟨mid₂, hSt₂CT, hCont₂⟩ := step_of_eventually_ct_ne hev₂ hKs₂Ne
    obtain ⟨ks₁', hMid₁, hD₁', hR₁'⟩ := coreBusStep_commit_kraken_one hM2 hP₁ hP₁' hStep₁
      hRst₁ hDbg₁ hF1 hDec₁ hRng₁ hR₁ hSt₁CT
    obtain ⟨ks₂', hMid₂, hD₂', hR₂'⟩ := coreBusStep_commit_kraken_one hM2 hP₂ hP₂' hStep₂
      hRst₂ hDbg₂ (hFireEq.symm.trans hF1) hDec₂ hRng₂ hR₂ hSt₂CT
    have hev₂' := hCont₂ _ hMid₂
    rw [← hΔ] at hev₂'
    exact ⟨ks₁', ks₂', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁,
      hR₁', hR₂', hD₁', hD₂', hCont₁ _ hMid₁, hev₂'⟩

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
private structure QuartzLockstepInv
    (img padImg : ByteArray) (baseAddr : BitVec 32) (ra64 : Int64) (pubLeak : LeakTrace 32)
    (Post₁ Post₂ : MachineState 32 → Prop)
    (q0₁ q0₂ : Baochip1xState.interp)
    (eff₁ eff₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState)
    (k : Nat) where
  g₁      : PipeGhost
  g₂      : PipeGhost
  ks₁     : MachineState 32
  ks₂     : MachineState 32
  kPref   : LeakTrace 32
  id₁     : DebugAclkIdle qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.debugAclk)
  id₂     : DebugAclkIdle qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k) .vexCore.debugAclk)
  sy₁     : qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .soc.csrSubsys.debugResetSync) =
              (0#1, 0#1, ())
  sy₂     : qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k) .soc.csrSubsys.debugResetSync) =
              (0#1, 0#1, ())
  f₁      : FullCoreInv padImg baseAddr
      (qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.cpuAclk), (ramTrace₁ k).cache)
      (coreEnv₁ k) g₁
  f₂      : FullCoreInv padImg baseAddr
      (qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k) .vexCore.cpuAclk), (ramTrace₂ k).cache)
      (coreEnv₂ k) g₂
  exB₁    : ExBareInv
      (qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.cpuAclk), (ramTrace₁ k).cache)
  rsp0    :
      qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.cpuAclk.mmu.ptw.rsp.valid) = 0#1
  cb₁     : CrossbarChipInv
      qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.cpuAclk.dbusAxi)
      qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .soc.crossbar)
  pubK    : ChipPubStateEqNS (qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k, ramTrace₁ k)
      (envTrace₁ k) (coreEnv₁ k)
      (qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k, ramTrace₂ k)
      (envTrace₂ k) (coreEnv₂ k)
  rel₁    : Bao1xKrakenRel
      (qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.cpuAclk), (ramTrace₁ k).cache)
      (coreEnv₁ k) g₁ ks₁
  rel₂    : Bao1xKrakenRel
      (qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k) .vexCore.cpuAclk), (ramTrace₂ k).cache)
      (coreEnv₂ k) g₂ ks₂
  ev₁     : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
              (fun st => st.ms.pc = ra64 ∧ Post₁ st.ms ∧ st.leak = pubLeak) ⟨ks₁, kPref⟩
  ev₂     : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
              (fun st => st.ms.pc = ra64 ∧ Post₂ st.ms ∧ st.leak = pubLeak) ⟨ks₂, kPref⟩
  obsPrev : ∀ j < k,
              chipTimingObsOfChipOut (qBaochip1xSiliconWrap.outAt q0₁ eff₁ j) =
              chipTimingObsOfChipOut (qBaochip1xSiliconWrap.outAt q0₂ eff₂ j)

private theorem ct_chip_final_of_inv
    {img padImg : ByteArray} {baseAddr ra : BitVec 32} {pubLeak : LeakTrace 32}
    {Post₁ Post₂ : MachineState 32 → Prop}
    {q0₁ q0₂ : Baochip1xState.interp}
    {inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace₁ ramTrace₂ : Nat → ChipRams18}
    {envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState}
    {t₁ t₂ : Nat}
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hCoup₁ : ChipM2FabricCoupled q0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁)
    (hCoup₂ : ChipM2FabricCoupled q0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂)
    (hBefore₁ : ∀ k < t₁,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.cpuAclk) ≠ ra)
    (hat₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁) .vexCore.cpuAclk) = ra)
    (hBefore₂ : ∀ k < t₂,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k) .vexCore.cpuAclk) ≠ ra)
    (hat₂ :
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t₂) .vexCore.cpuAclk) = ra)
    (hInv : ∀ k ≤ min t₁ t₂,
      Nonempty (QuartzLockstepInv img padImg baseAddr (Int64.ofBitVec (ra.zeroExtend 64)) pubLeak
        Post₁ Post₂ q0₁ q0₂
        (fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j)))
        (fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j)))
        ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ k)) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let _st₁T := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁
    let _st₂T := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t₂
    t₁ = t₂ ∧
    DebugAclkIdle qget(_st₁T.vexCore.debugAclk) ∧
    DebugAclkIdle qget(_st₂T.vexCore.debugAclk) ∧
    qget(_st₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(_st₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    (∀ k ≤ t₁,
      ChipPubStateEqNS (qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k, ramTrace₁ k)
                       (envTrace₁ k) (coreEnv₁ k)
                       (qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k, ramTrace₂ k)
                       (envTrace₂ k) (coreEnv₂ k)) ∧
    quartzChipTimingTrace q0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      quartzChipTimingTrace q0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (∃ ks₁_f ks₂_f,
      Post₁ ks₁_f ∧ Post₂ ks₂_f ∧
      regsAgree32 (qvecGet (cpuRegFile qget(_st₁T.vexCore.cpuAclk)).2.2.1) ks₁_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(_st₁T.vexCore.cpuAclk)) (envTrace₁ t₁).extMem)
        ks₁_f.data.dmem ∧
      ks₁_f.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      regsAgree32 (qvecGet (cpuRegFile qget(_st₂T.vexCore.cpuAclk)).2.2.1) ks₂_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(_st₂T.vexCore.cpuAclk)) (envTrace₂ t₂).extMem)
        ks₂_f.data.dmem ∧
      ks₂_f.pc = Int64.ofBitVec (ra.zeroExtend 64)) := by
  extract_lets eff₁ eff₂ _st₁T _st₂T
  have hTeq : t₁ = t₂ :=
    Classical.byContradiction fun hne => by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨c⟩ := hInv t₁ (by omega)
        exact hBefore₂ t₁ hlt (c.pubK.vexPub.corePub.absPc_eq.symm.trans hat₁)
      · obtain ⟨c⟩ := hInv t₂ (by omega)
        exact hBefore₁ t₂ hgt (c.pubK.vexPub.corePub.absPc_eq.trans hat₂)
  subst hTeq
  obtain ⟨cT⟩ := hInv t₁ (by omega)
  have hPc₁F : cT.ks₁.pc = Int64.ofBitVec (ra.zeroExtend 64) := by rw [cT.rel₁.pcEq, hat₁]
  have hPc₂F : cT.ks₂.pc = Int64.ofBitVec (ra.zeroExtend 64) := by rw [cT.rel₂.pcEq, hat₂]
  have hOut := not_pcInImage_of_raOutside32_ct hRaOut
  have hPost₁ : Post₁ cT.ks₁ :=
    (byte_eventually_ct_sound_at_ra (cfg := .rv32im)
      (P := fun st => Post₁ st.ms ∧ st.leak = pubLeak) hOut cT.ev₁ (.refl _) hPc₁F).1
  have hPost₂ : Post₂ cT.ks₂ :=
    (byte_eventually_ct_sound_at_ra (cfg := .rv32im)
      (P := fun st => Post₂ st.ms ∧ st.leak = pubLeak) hOut cT.ev₂ (.refl _) hPc₂F).1
  have hMemChip₁ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(_st₁T.vexCore.cpuAclk)) (envTrace₁ t₁).extMem)
      cT.ks₁.data.dmem := by
    rw [← hCoup₁.finalMemEq]; exact cT.f₁.pipe.archMem0Eq ▸ cT.rel₁.memEq
  have hMemChip₂ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(_st₂T.vexCore.cpuAclk)) (envTrace₂ t₁).extMem)
      cT.ks₂.data.dmem := by
    rw [← hCoup₂.finalMemEq]; exact cT.f₂.pipe.archMem0Eq ▸ cT.rel₂.memEq
  exact ⟨rfl, cT.id₁, cT.id₂, cT.sy₁, cT.sy₂,
    fun k hk => by obtain ⟨c⟩ := hInv k (by omega); exact c.pubK,
    quartzChipTimingTrace_eq_of_pointwise cT.obsPrev,
    ⟨cT.ks₁, cT.ks₂, hPost₁, hPost₂,
     cT.f₁.pipe.archReg0Eq ▸ cT.rel₁.regsEq, hMemChip₁, hPc₁F,
     cT.f₂.pipe.archReg0Eq ▸ cT.rel₂.regsEq, hMemChip₂, hPc₂F⟩⟩

public section

/-! ## 2. Whole-Chip `11,548`-FF `QuartzChipClosedRun` CT Lockstep & `Zkt` Refinement -/

/-- **Whole-Chip `11,548`-FF `QuartzChipClosedRun` Constant-Time Lockstep
(`baochip1xQuartz_ct_lockstep_of_kraken`):**
Glues `quartzChipStep_pubStateEq_lockstep_2k`
(mirroring `Bao1xCtChipLockstep.quartzChipStep_pubStateEq_lockstep`
across independent trace horizons `t₁, t₂`), `exLeakNS_of_ct_pipeline`, and `Baochip1xRefinesKraken`
across two live `11,548`-FF `QuartzChipClosedRun` executions starting from `Bao1xCleanChipEntry`,
`ICacheNoTagError`, `Bao1xCtChipPubInit`, `Bao1xCtChipPubInputsEq`, and `ChipM2FabricCoupled` under
`Kraken.RISCV.CT.ByteIsConstantTimeAt .rv32im prof` for any capability profile `prof.Refines .bao1x`
(including `.zkt` and `.bao1x`), proving:
1. **`t₁ = t₂`** (exact equal cycle count to first arrival at `ra pub`),
2. `DebugAclkIdle` and `debugResetSync = (0#1, 0#1, ())` preserved on BOTH final chip states,
3. `ChipPubStateEqNS` preserved at every cycle `k ≤ t₁`,
4. **`quartzChipTimingTrace₁ = quartzChipTimingTrace₂`** (bit-for-bit identical external
   bus/address/timing pin output at every cycle `0 .. t - 1`), and
5. Functional postcondition `funcPost` on BOTH final live chip architectural states! -/
theorem baochip1xQuartz_ct_lockstep_of_kraken
    {Pub Sec : Type} {prof : CtProfile} (hRef : prof.Refines .bao1x)
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (hCt : ByteIsConstantTimeAt .rv32im prof img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (pub : Pub) (sec₁ sec₂ : Sec) (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (q0₁ q0₂ : Baochip1xState.interp)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState)
    (t₁ t₂ : Nat)
    (hClean₁ : Bao1xCleanChipEntry img baseAddr (q0₁, ramTrace₁ 0) (envTrace₁ 0) (pc0 pub))
    (hClean₂ : Bao1xCleanChipEntry img baseAddr (q0₂, ramTrace₂ 0) (envTrace₂ 0) (pc0 pub))
    (hIcNoErr₁ : ICacheNoTagError (qget(q0₁.vexCore.cpuAclk), (ramTrace₁ 0).cache))
    (hIcNoErr₂ : ICacheNoTagError (qget(q0₂.vexCore.cpuAclk), (ramTrace₂ 0).cache))
    (hPub0 : Bao1xCtChipPubInit (q0₁, ramTrace₁ 0) (q0₂, ramTrace₂ 0) (envTrace₁ 0) (envTrace₂ 0))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size (ra pub))
    (hPins₁ : Bao1xCleanPinSchedule inputs₁ t₁)
    (hPins₂ : Bao1xCleanPinSchedule inputs₂ t₂)
    (hRun₁ : QuartzChipClosedRun q0₁ inputs₁ ramTrace₁ envTrace₁ t₁)
    (hRun₂ : QuartzChipClosedRun q0₂ inputs₂ ramTrace₂ envTrace₂ t₂)
    (hCoup₁ : ChipM2FabricCoupled q0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁)
    (hCoup₂ : ChipM2FabricCoupled q0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂)
    (hPubIn : Bao1xCtChipPubInputsEq q0₁ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂))
    (hFcc₁ : ∀ k < t₁,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hFcc₂ : ∀ k < t₂,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      let _st := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hGuard₁ : ∀ k < t₁, ∀ g,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k
      FullCoreInv img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace₁ k).cache) (coreEnv₁ k) g →
      CoreStepGuard img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace₁ k).cache) (coreEnv₁ k) g)
    (hGuard₂ : ∀ k < t₂, ∀ g,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      let _st := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k
      FullCoreInv img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace₂ k).cache) (coreEnv₂ k) g →
      CoreStepGuard img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace₂ k).cache) (coreEnv₂ k) g)
    (hSpecEx : ∀ k < min t₁ t₂,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      SpecExLeakAgree img baseAddr (ra pub)
        (qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.cpuAclk), (ramTrace₁ k).cache)
        (qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k) .vexCore.cpuAclk), (ramTrace₂ k).cache))
    (hRegs₁ : regsAgree32 (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1)
      (mkInit pub sec₁).data.regs)
    (hMem₁ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₁.vexCore.cpuAclk)) (envTrace₁ 0).extMem)
      (mkInit pub sec₁).data.dmem)
    (hPc₁ : (mkInit pub sec₁).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hRegs₂ : regsAgree32 (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1)
      (mkInit pub sec₂).data.regs)
    (hMem₂ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₂.vexCore.cpuAclk)) (envTrace₂ 0).extMem)
      (mkInit pub sec₂).data.dmem)
    (hPc₂ : (mkInit pub sec₂).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hBefore₁ : ∀ k < t₁,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.cpuAclk) ≠ ra pub)
    (hat₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁) .vexCore.cpuAclk) = ra pub)
    (hBefore₂ : ∀ k < t₂,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k) .vexCore.cpuAclk) ≠ ra pub)
    (hat₂ :
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t₂) .vexCore.cpuAclk) = ra pub) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let _st₁T := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁
    let _st₂T := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t₂
    t₁ = t₂ ∧
    DebugAclkIdle qget(_st₁T.vexCore.debugAclk) ∧
    DebugAclkIdle qget(_st₂T.vexCore.debugAclk) ∧
    qget(_st₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(_st₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    (∀ k ≤ t₁,
      ChipPubStateEqNS (qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k, ramTrace₁ k)
                       (envTrace₁ k) (coreEnv₁ k)
                       (qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k, ramTrace₂ k)
                       (envTrace₂ k) (coreEnv₂ k)) ∧
    quartzChipTimingTrace q0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      quartzChipTimingTrace q0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (∃ ks₁_f ks₂_f,
      funcPost pub sec₁ ks₁_f ∧ funcPost pub sec₂ ks₂_f ∧
      regsAgree32 (qvecGet (cpuRegFile qget(_st₁T.vexCore.cpuAclk)).2.2.1) ks₁_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(_st₁T.vexCore.cpuAclk)) (envTrace₁ t₁).extMem)
        ks₁_f.data.dmem ∧
      ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧
      regsAgree32 (qvecGet (cpuRegFile qget(_st₂T.vexCore.cpuAclk)).2.2.1) ks₂_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(_st₂T.vexCore.cpuAclk)) (envTrace₂ t₂).extMem)
        ks₂_f.data.dmem ∧
      ks₂_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) := by
  extract_lets eff₁ eff₂ _st₁T _st₂T
  let ra64 : Int64 := Int64.ofBitVec ((ra pub).zeroExtend 64)
  have hCtBao := ByteIsConstantTimeAt.of_refines hRef hCt
  obtain ⟨pubLeak, _, hPubLeak⟩ := hCtBao
  have hev₁₀ := hPubLeak pub sec₁ [] hv₁
  have hev₂₀ := hPubLeak pub sec₂ [] hv₂
  simp only [List.nil_append] at hev₁₀ hev₂₀
  let st₁ : Nat → Baochip1xState.interp := fun j => qBaochip1xSiliconWrap.stateAt q0₁ eff₁ j
  let st₂ : Nat → Baochip1xState.interp := fun j => qBaochip1xSiliconWrap.stateAt q0₂ eff₂ j
  let vs₁ : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp :=
    fun j => (qget((st₁ j) .vexCore), (ramTrace₁ j).cache)
  let vs₂ : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp :=
    fun j => (qget((st₂ j) .vexCore), (ramTrace₂ j).cache)
  let s₁ : Nat → CoreBridge.CoreWithRams := fun j => (qget((vs₁ j).1 .cpuAclk), (vs₁ j).2)
  let s₂ : Nat → CoreBridge.CoreWithRams := fun j => (qget((vs₂ j).1 .cpuAclk), (vs₂ j).2)
  let vexIn₁ : Nat → Core.VexCoreIn.interp := fun j => vexInOfBaochip1x (st₁ j) (eff₁ j)
  let vexIn₂ : Nat → Core.VexCoreIn.interp := fun j => vexInOfBaochip1x (st₂ j) (eff₂ j)
  let cpuInps₁ : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₁ k).1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := vexIn₁ k
    (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₁ k).1 .jtagTckNeg.tdoReg), ())
  let cpuInps₂ : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₂ k).1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := vexIn₂ k
    (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₂ k).1 .jtagTckNeg.tdoReg), ())
  have hVexStep₁ : ∀ k < t₁,
      VexCoreBusStep (vs₁ k) (coreEnv₁ k) (vexIn₁ k) (vs₁ (k + 1)) (coreEnv₁ (k + 1)) :=
    fun _ hk => quartzChipClosedRun_extract_vexBusStep hRun₁ hPins₁ hCoup₁ hk
  have hVexStep₂ : ∀ k < t₂,
      VexCoreBusStep (vs₂ k) (coreEnv₂ k) (vexIn₂ k) (vs₂ (k + 1)) (coreEnv₂ (k + 1)) :=
    fun _ hk => quartzChipClosedRun_extract_vexBusStep hRun₂ hPins₂ hCoup₂ hk
  let m := min t₁ t₂
  have hInv : ∀ k ≤ m,
      Nonempty (QuartzLockstepInv img img baseAddr ra64 (pubLeak pub)
        (funcPost pub sec₁) (funcPost pub sec₂)
        q0₁ q0₂ eff₁ eff₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hCleanCore₁ : Bao1xCleanCoreEntry img baseAddr (s₁ 0) (coreEnv₁ 0) (pc0 pub) := by
        rw [hCoup₁.initEq]; exact hClean₁.vexClean.coreClean
      have hCleanCore₂ : Bao1xCleanCoreEntry img baseAddr (s₂ 0) (coreEnv₂ 0) (pc0 pub) := by
        rw [hCoup₂.initEq]; exact hClean₂.vexClean.coreClean
      obtain ⟨g₁₀, hF₁₀, _, _, _, hA₁₀⟩ :=
        fullCoreInv_of_cleanEntry img baseAddr (s₁ 0) (coreEnv₁ 0) (pc0 pub) hCleanCore₁ hIcNoErr₁
      obtain ⟨g₂₀, hF₂₀, _, _, _, hA₂₀⟩ :=
        fullCoreInv_of_cleanEntry img baseAddr (s₂ 0) (coreEnv₂ 0) (pc0 pub) hCleanCore₂ hIcNoErr₂
      have hMemCore₁ : memAgrees32
          (applyPendingDbusWrites (cpuDbusAxi (s₁ 0).1) (coreEnv₁ 0).extMem)
          (mkInit pub sec₁).data.dmem := by rw [hCoup₁.initEq]; exact hMem₁
      have hMemCore₂ : memAgrees32
          (applyPendingDbusWrites (cpuDbusAxi (s₂ 0).1) (coreEnv₂ 0).extMem)
          (mkInit pub sec₂).data.dmem := by rw [hCoup₂.initEq]; exact hMem₂
      have hPub0NS : ChipPubStateEqNS (st₁ 0, ramTrace₁ 0) (envTrace₁ 0) (coreEnv₁ 0)
                                      (st₂ 0, ramTrace₂ 0) (envTrace₂ 0) (coreEnv₂ 0) := by
        rw [hCoup₁.initEq, hCoup₂.initEq]; exact hPub0.toNS
      exact ⟨{
        g₁ := g₁₀, g₂ := g₂₀, ks₁ := mkInit pub sec₁, ks₂ := mkInit pub sec₂, kPref := []
        id₁ := hClean₁.vexClean.debugIdle, id₂ := hClean₂.vexClean.debugIdle
        sy₁ := hClean₁.debugResetSyncIdle, sy₂ := hClean₂.debugResetSyncIdle
        f₁ := hF₁₀, f₂ := hF₂₀, exB₁ := exBareInv_of_cleanEntry hCleanCore₁
        rsp0 := hPub0.ptwRsp0, cb₁ := hPub0.cbInv₁, pubK := hPub0NS
        rel₁ := { regsEq := hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁
                  memEq  := hF₁₀.pipe.archMem0Eq.symm ▸ hMemCore₁
                  pcEq   := hA₁₀.symm ▸ hPc₁
                  x0Zero := regsAgree32_x0_ct (hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁) }
        rel₂ := { regsEq := hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂
                  memEq  := hF₂₀.pipe.archMem0Eq.symm ▸ hMemCore₂
                  pcEq   := hA₂₀.symm ▸ hPc₂
                  x0Zero := regsAgree32_x0_ct (hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂) }
        ev₁ := hev₁₀, ev₂ := hev₂₀, obsPrev := fun _ hj => absurd hj (Nat.not_lt_zero _)
      }⟩
    | succ k ih =>
      intro hle
      have hlt : k < m := Nat.lt_of_succ_le hle
      have hlt₁ : k < t₁ := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
      have hlt₂ : k < t₂ := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
      obtain ⟨c⟩ := ih (Nat.le_of_lt hlt)
      have hEx₁ := quartzChipClosedRun_extract_vexStep q0₁ inputs₁ ramTrace₁ envTrace₁ t₁
        hRun₁ hPins₁ k hlt₁
      have hEx₂ := quartzChipClosedRun_extract_vexStep q0₂ inputs₂ ramTrace₂ envTrace₂ t₂
        hRun₂ hPins₂ k hlt₂
      obtain ⟨hRst₁K, _⟩ := hEx₁.2.2.2.2.2.2.2.2 c.sy₁ c.id₁
      obtain ⟨hRst₂K, _⟩ := hEx₂.2.2.2.2.2.2.2.2 c.sy₂ c.id₂
      have hDec₁ := vexCoreBusStep_to_coreBusStep_noEbOn (vs₁ k) (vs₁ (k + 1)) (coreEnv₁ k)
        (coreEnv₁ (k + 1)) (vexIn₁ k) c.id₁ hEx₁.2.2.2.2.1 (hFcc₁ k hlt₁)
        c.f₁.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (hVexStep₁ k hlt₁)
      have hDec₂ := vexCoreBusStep_to_coreBusStep_noEbOn (vs₂ k) (vs₂ (k + 1)) (coreEnv₂ k)
        (coreEnv₂ (k + 1)) (vexIn₂ k) c.id₂ hEx₂.2.2.2.2.1 (hFcc₂ k hlt₂)
        c.f₂.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (hVexStep₂ k hlt₂)
      have hG₁ := hGuard₁ k hlt₁ c.g₁ c.f₁
      have hG₂ := hGuard₂ k hlt₂ c.g₂ c.f₂
      obtain ⟨g₁', hF₁', _, _⟩ := fullCoreInv_preserve_core img baseAddr (s₁ k) (s₁ (k + 1))
        (coreEnv₁ k) (coreEnv₁ (k + 1)) (cpuInps₁ k) c.g₁ c.f₁ hDec₁.2.2 hRst₁K hDec₁.2.1
        hG₁.decInImg hG₁.decAccessOk hG₁.fullWord hG₁.btfnAligned
      obtain ⟨g₂', hF₂', _, _⟩ := fullCoreInv_preserve_core img baseAddr (s₂ k) (s₂ (k + 1))
        (coreEnv₂ k) (coreEnv₂ (k + 1)) (cpuInps₂ k) c.g₂ c.f₂ hDec₂.2.2 hRst₂K hDec₂.2.1
        hG₂.decInImg hG₂.decAccessOk hG₂.fullWord hG₂.btfnAligned
      have hExB₁' := exBareInv_preserve c.exB₁ c.f₁.pipe.bareMMode hDec₁.2.2 hRst₁K hDec₁.2.1
        (fun h1 h2 => (hG₁.decInImg h1 h2).2.2)
      have hExLeakNS := exLeakNS_of_ct_pipeline hM2 hRaOut c.pubK.vexPub.corePub
        c.f₁.pipe c.f₂.pipe c.rel₁ c.rel₂ c.ev₁ c.ev₂ (hBefore₁ k hlt₁) (hSpecEx k hlt)
      obtain ⟨hPubNext, hCbNext, hId₁', hId₂', hSy₁', hSy₂', hRsp0', hObsK, hFireEq⟩ :=
        quartzChipStep_pubStateEq_lockstep_2k hlt₁ hlt₂ hRun₁ hRun₂ hPins₁ hPins₂ hCoup₁ hCoup₂
          c.pubK c.cb₁ c.id₁ c.sy₁ c.sy₂ c.f₁.pipe.bareMMode c.f₂.pipe.bareMMode c.rsp0
          (hPubIn.pinsEq k hlt) (hPubIn.rdwEq k hlt) (hFcc₁ k hlt₁)
          c.f₁.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (awInM2_of_fullCoreInv c.f₁)
          c.exB₁ (memBare_of_fullCoreInv c.f₁) hExLeakNS
      obtain ⟨ks₁', ks₂', kPref', hR₁', hR₂', _, _, hev₁', hev₂'⟩ :=
        coreBusStep_ct_pair_kraken_step hM2 c.f₁.pipe hF₁'.pipe c.f₂.pipe hF₂'.pipe
          hDec₁.2.2 hDec₂.2.2 hRst₁K hRst₂K hDec₁.2.1 hDec₂.2.1
          (fun h1 h2 => (hG₁.decInImg h1 h2).2.2) (fun h1 h2 => (hG₂.decInImg h1 h2).2.2)
          hFireEq (hBefore₁ k hlt₁) (hBefore₂ k hlt₂) c.rel₁ c.rel₂ c.ev₁ c.ev₂
      exact ⟨{
        g₁ := g₁', g₂ := g₂', ks₁ := ks₁', ks₂ := ks₂', kPref := kPref'
        id₁ := hId₁', id₂ := hId₂', sy₁ := hSy₁', sy₂ := hSy₂'
        f₁ := hF₁', f₂ := hF₂', exB₁ := hExB₁', rsp0 := hRsp0', cb₁ := hCbNext, pubK := hPubNext
        rel₁ := hR₁', rel₂ := hR₂', ev₁ := hev₁', ev₂ := hev₂'
        obsPrev := fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
          · exact c.obsPrev j hjlt
          · exact hObsK
      }⟩
  exact ct_chip_final_of_inv hRaOut hCoup₁ hCoup₂ hBefore₁ hat₁ hBefore₂ hat₂ hInv

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Bundled live whole-chip `11,548`-FF `QuartzChipClosedRun` execution record for single-copy
`ct.pdf` hardware timing prediction. -/
structure ValidQuartzChipCtRun {Pub Sec : Type}
    (img : ByteArray) (baseAddr : BitVec 32) (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (qPub0 : Pub → Baochip1xState.interp) (ramsPub0 : Pub → ChipRams18)
    (envPub0 : Pub → Bao1xBusEnvState)
    (pub : Pub) (sec : Sec)
    (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat) : Prop where
  clean0   : Bao1xCleanChipEntry img baseAddr (q0, ramTrace 0) (envTrace 0) (pc0 pub)
  icNoErr0 : ICacheNoTagError (qget(q0.vexCore.cpuAclk), (ramTrace 0).cache)
  pubInit0 : Bao1xCtChipPubInit (q0, ramTrace 0) (qPub0 pub, ramsPub0 pub)
               (envTrace 0) (envPub0 pub)
  pinsAll  : Bao1xCleanPinSchedule inputs t
  runAll   : QuartzChipClosedRun q0 inputs ramTrace envTrace t
  coupAll  : ChipM2FabricCoupled q0 inputs ramTrace envTrace coreEnv t
  fccAll   : ∀ k < t,
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let _st := qBaochip1xSiliconWrap.stateAt q0 effIn k
    qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
      qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0)
  guardAll : ∀ k < t, ∀ g,
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let _st := qBaochip1xSiliconWrap.stateAt q0 effIn k
    FullCoreInv img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g →
    CoreStepGuard img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g
  specSafe : ∀ k < t,
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    SpecExCtSafe img baseAddr (ra pub)
      (qget((qBaochip1xSiliconWrap.stateAt q0 effIn k) .vexCore.cpuAclk), (ramTrace k).cache)
  regs0    : regsAgree32 (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1)
               (mkInit pub sec).data.regs
  mem0     : memAgrees32
               (applyPendingDbusWrites (cpuDbusAxi qget(q0.vexCore.cpuAclk)) (envTrace 0).extMem)
               (mkInit pub sec).data.dmem
  pc0Eq    : (mkInit pub sec).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64)
  beforeRa : ∀ k < t,
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn k) .vexCore.cpuAclk) ≠ ra pub
  atRa     :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn t) .vexCore.cpuAclk) = ra pub

/-- **Single-Copy `ct.pdf` Hardware Timing Predictor + Two-Run Hardware Timing Noninterference on
Whole-Chip `11,548`-FF `QuartzChipClosedRun` (`baochip1xQuartz_ct_refines_kraken_zkt`):**
From `Kraken.RISCV.CT.ByteIsConstantTimeAt .rv32im .zkt`, yields purely public hardware predictors
`(hwCycles : Pub → Nat, hwObs : Pub → List ChipTimingObs)` predicting the exact cycle count and
bit-for-bit external bus/address/timing pin trace of EVERY valid `11,548`-FF whole-chip run,
together with functional correctness `funcPost` AND two-run noninterference! -/
theorem baochip1xQuartz_ct_refines_kraken_zkt
    {Pub Sec : Type}
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (qPub0 : Pub → Baochip1xState.interp) (ramsPub0 : Pub → ChipRams18)
    (envPub0 : Pub → Bao1xBusEnvState)
    (pubInputs : Pub → Nat → Baochip1xSiliconWrapIn.interp)
    (hCt : ByteIsConstantTimeAt .rv32im .zkt img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : ∀ pub, RaOutside32 baseAddr img.size (ra pub))
    (hRdwAll : ∀ pub sec₁ sec₂ q0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁
        q0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂,
      ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
        pub sec₁ q0₁ (pubInputs pub) ramTrace₁ envTrace₁ coreEnv₁ t₁ →
      ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
        pub sec₂ q0₂ (pubInputs pub) ramTrace₂ envTrace₂ coreEnv₂ t₂ →
      ∀ k < min t₁ t₂,
        let eff₁ := fun j => feedChipRams18 (ramTrace₁ j)
          (feedChipBusEnv (envTrace₁ j) (pubInputs pub j))
        let out₁ := qBaochip1xSiliconWrap.outAt q0₁ eff₁ k
        PublicChipSramRdwAgree (ramTrace₁ (k + 1)) (ramTrace₂ (k + 1)) (projChipRams18Cmd out₁)) :
    ∃ (hwCycles : Pub → Nat) (hwObs : Pub → List ChipTimingObs),
      (∀ pub sec q0 ramTrace envTrace coreEnv t, valid pub sec →
        ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
          pub sec q0 (pubInputs pub) ramTrace envTrace coreEnv t →
        let effIn := fun j => feedChipRams18 (ramTrace j)
          (feedChipBusEnv (envTrace j) (pubInputs pub j))
        let _stT := qBaochip1xSiliconWrap.stateAt q0 effIn t
        t = hwCycles pub ∧
        DebugAclkIdle qget(_stT.vexCore.debugAclk) ∧
        qget(_stT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
        quartzChipTimingTrace q0 (pubInputs pub) ramTrace envTrace t = hwObs pub ∧
        ∃ ks_f, funcPost pub sec ks_f ∧
          regsAgree32 (qvecGet (cpuRegFile qget(_stT.vexCore.cpuAclk)).2.2.1) ks_f.data.regs ∧
          memAgrees32
            (applyPendingDbusWrites (cpuDbusAxi qget(_stT.vexCore.cpuAclk)) (envTrace t).extMem)
            ks_f.data.dmem ∧
          ks_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) ∧
      (∀ pub sec₁ sec₂ q0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ q0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂,
        valid pub sec₁ → valid pub sec₂ →
        ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
          pub sec₁ q0₁ (pubInputs pub) ramTrace₁ envTrace₁ coreEnv₁ t₁ →
        ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
          pub sec₂ q0₂ (pubInputs pub) ramTrace₂ envTrace₂ coreEnv₂ t₂ →
        t₁ = t₂ ∧
        quartzChipTimingTrace q0₁ (pubInputs pub) ramTrace₁ envTrace₁ t₁ =
          quartzChipTimingTrace q0₂ (pubInputs pub) ramTrace₂ envTrace₂ t₂) := by
  classical
  let HasRun (pub : Pub) : Prop :=
    ∃ sec q0 ramTrace envTrace coreEnv t, valid pub sec ∧
      ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
        pub sec q0 (pubInputs pub) ramTrace envTrace coreEnv t
  let hwCycles : Pub → Nat := fun pub =>
    if h : HasRun pub then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec h)))))
    else 0
  let hwObs : Pub → List ChipTimingObs := fun pub =>
    if h : HasRun pub then
      let h1 := Classical.choose_spec h
      let q0 := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let ramTrace := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let envTrace := Classical.choose h3
      let h4 := Classical.choose_spec h3
      let h5 := Classical.choose_spec h4
      let t0 := Classical.choose h5
      quartzChipTimingTrace q0 (pubInputs pub) ramTrace envTrace t0
    else []
  have hTwo : ∀ pub sec₁ sec₂ q0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁
      q0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂,
      valid pub sec₁ → valid pub sec₂ →
      ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
        pub sec₁ q0₁ (pubInputs pub) ramTrace₁ envTrace₁ coreEnv₁ t₁ →
      ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
        pub sec₂ q0₂ (pubInputs pub) ramTrace₂ envTrace₂ coreEnv₂ t₂ →
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j)
        (feedChipBusEnv (envTrace₁ j) (pubInputs pub j))
      let _st₁T := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁
      t₁ = t₂ ∧
      DebugAclkIdle qget(_st₁T.vexCore.debugAclk) ∧
      qget(_st₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
      quartzChipTimingTrace q0₁ (pubInputs pub) ramTrace₁ envTrace₁ t₁ =
        quartzChipTimingTrace q0₂ (pubInputs pub) ramTrace₂ envTrace₂ t₂ ∧
      ∃ ks₁_f, funcPost pub sec₁ ks₁_f ∧
        regsAgree32 (qvecGet (cpuRegFile qget(_st₁T.vexCore.cpuAclk)).2.2.1) ks₁_f.data.regs ∧
        memAgrees32
          (applyPendingDbusWrites (cpuDbusAxi qget(_st₁T.vexCore.cpuAclk)) (envTrace₁ t₁).extMem)
          ks₁_f.data.dmem ∧
        ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) := by
    intro pub sec₁ sec₂ q0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ q0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂
      hv₁ hv₂ r₁ r₂
    have hLock := baochip1xQuartz_ct_lockstep_of_kraken CtProfile.zkt_refines_bao1x
      img baseAddr pc0 ra mkInit valid funcPost hCt pub sec₁ sec₂ hv₁ hv₂
      q0₁ q0₂ (pubInputs pub) (pubInputs pub) ramTrace₁ ramTrace₂ envTrace₁ envTrace₂
      coreEnv₁ coreEnv₂ t₁ t₂
      r₁.clean0 r₂.clean0 r₁.icNoErr0 r₂.icNoErr0
      (bao1xCtChipPubInit_symm_trans r₁.pubInit0 r₂.pubInit0) hM2 (hRaOut pub)
      r₁.pinsAll r₂.pinsAll r₁.runAll r₂.runAll r₁.coupAll r₂.coupAll
      ⟨fun k _ => chipPubPinsEq_refl (pubInputs pub k),
       hRdwAll pub sec₁ sec₂ q0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁
         q0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂ r₁ r₂⟩
      r₁.fccAll r₂.fccAll r₁.guardAll r₂.guardAll
      (fun k hk => specExLeakAgree_of_ctSafe
        (r₁.specSafe k (Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _))))
      r₁.regs0 r₁.mem0 r₁.pc0Eq r₂.regs0 r₂.mem0 r₂.pc0Eq
      r₁.beforeRa r₁.atRa r₂.beforeRa r₂.atRa
    rcases hLock with
      ⟨htEq, hId₁, _, hSy₁, _, _, hTrEq, ks₁_f, _, hP1, _, hRg1, hMm1, hPc1, _, _, _⟩
    exact ⟨htEq, hId₁, hSy₁, hTrEq, ks₁_f, hP1, hRg1, hMm1, hPc1⟩
  refine ⟨hwCycles, hwObs, fun pub sec q0 ramTrace envTrace coreEnv t hv hr => ?_,
    fun pub sec₁ sec₂ q0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ q0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂
        hv₁ hv₂ r₁ r₂ =>
      let h := hTwo pub sec₁ sec₂ q0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁
        q0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂ hv₁ hv₂ r₁ r₂
      ⟨h.1, h.2.2.2.1⟩⟩
  have hEx : HasRun pub := ⟨sec, q0, ramTrace, envTrace, coreEnv, t, hv, hr⟩
  dsimp only [hwCycles, hwObs]
  simp only [hEx, ↓reduceDIte]
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx)))))
  exact hTwo pub sec _ q0 ramTrace envTrace coreEnv t _ _ _ _ _ hv hSpec.1 hr hSpec.2

/-! ## 3. Gate-Level Silicon Netlist CT Refinement & `Baochip1xSiliconCorrectness` Corollary -/

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Bundled live `11,548`-FF gate-level silicon netlist execution record for single-copy `ct.pdf`
hardware timing prediction. -/
structure ValidSiliconChipCtRun {Pub Sec : Type}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool)
    (img : ByteArray) (baseAddr : BitVec 32) (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (qPub0 : Pub → Baochip1xState.interp) (ramsPub0 : Pub → ChipRams18)
    (envPub0 : Pub → Bao1xBusEnvState)
    (pub : Pub) (sec : Sec)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace coreEnv : Nat → Bao1xBusEnvState) (t : Nat) : Prop where
  clean0   : Bao1xCleanChipEntry img baseAddr
               (unpackSiliconState hBij invBit a0, ramTrace 0) (envTrace 0) (pc0 pub)
  icNoErr0 : ICacheNoTagError
               (qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk), (ramTrace 0).cache)
  pubInit0 : Bao1xCtChipPubInit
               (unpackSiliconState hBij invBit a0, ramTrace 0) (qPub0 pub, ramsPub0 pub)
               (envTrace 0) (envPub0 pub)
  pinsAll  : Bao1xCleanPinSchedule inputs t
  siRunAll : SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace t
  coupAll  : ChipM2FabricCoupled
               (unpackSiliconState hBij invBit a0) inputs ramTrace envTrace coreEnv t
  fccAll   : ∀ k < t,
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
    qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
      qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0)
  guardAll : ∀ k < t, ∀ g,
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
    FullCoreInv img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g →
    CoreStepGuard img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g
  specSafe : ∀ k < t,
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
    SpecExCtSafe img baseAddr (ra pub) (qget(_st.vexCore.cpuAclk), (ramTrace k).cache)
  regs0    : regsAgree32 (siliconAbsReg hBij invBit a0) (mkInit pub sec).data.regs
  mem0     : memAgrees32
               (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem)
               (mkInit pub sec).data.dmem
  pc0Eq    : (mkInit pub sec).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64)
  beforeRa : ∀ k < t,
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    siliconAbsPc hBij invBit (siliconStateAt siliconStep a0 effIn k) ≠ ra pub
  atRa     :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    siliconAbsPc hBij invBit (siliconStateAt siliconStep a0 effIn t) = ra pub

private theorem validSiliconChipCtRun_to_quartz {Pub Sec : Type}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {hBij : BijectiveRMap Baochip1xState.size rmap} {invBit : Fin Baochip1xState.size → Bool}
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    {img : ByteArray} {baseAddr : BitVec 32} {pc0 ra : Pub → BitVec 32}
    {mkInit : Pub → Sec → MachineState 32}
    {qPub0 : Pub → Baochip1xState.interp} {ramsPub0 : Pub → ChipRams18}
    {envPub0 : Pub → Bao1xBusEnvState} {pub : Pub} {sec : Sec}
    {a0 : BitVec Baochip1xState.size} {inputs : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace : Nat → ChipRams18} {envTrace coreEnv : Nat → Bao1xBusEnvState} {t : Nat}
    (r : ValidSiliconChipCtRun (siliconStep := siliconStep) hBij invBit
      img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0 pub sec a0 inputs ramTrace envTrace
      coreEnv t) :
    ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
      pub sec (unpackSiliconState hBij invBit a0) inputs ramTrace envTrace coreEnv t ∧
    (∀ j ≤ t,
      let effIn := fun i => feedChipRams18 (ramTrace i) (feedChipBusEnv (envTrace i) (inputs i))
      qBaochip1xSiliconWrap.stateAt (unpackSiliconState hBij invBit a0) effIn j =
        unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn j)) := by
  let effIn := fun i => feedChipRams18 (ramTrace i) (feedChipBusEnv (envTrace i) (inputs i))
  obtain ⟨hIff, hSt, _, _⟩ := siliconChipClosedRun_iff_quartz hStep
    (statesRelated_unpackSiliconState hBij invBit a0) inputs ramTrace envTrace t
    (fun j hj => (r.pinsAll j hj).1)
  have hQEq : ∀ j ≤ t,
      qBaochip1xSiliconWrap.stateAt (unpackSiliconState hBij invBit a0) effIn j =
        unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn j) :=
    fun j hj => (unpack_unapplyRMap_of_statesRelated hBij invBit (hSt j hj)).symm
  refine ⟨⟨r.clean0, r.icNoErr0, r.pubInit0, r.pinsAll, hIff.mp r.siRunAll, r.coupAll,
    fun k hk => by dsimp only; rw [hQEq k (Nat.le_of_lt hk)]; exact r.fccAll k hk,
    fun k hk g => by dsimp only; rw [hQEq k (Nat.le_of_lt hk)]; exact r.guardAll k hk g,
    fun k hk => by dsimp only; rw [hQEq k (Nat.le_of_lt hk)]; exact r.specSafe k hk,
    r.regs0, r.mem0, r.pc0Eq,
    fun k hk => by dsimp only; rw [hQEq k (Nat.le_of_lt hk)]; exact r.beforeRa k hk,
    by dsimp only; rw [hQEq t (Nat.le_refl t)]; exact r.atRa⟩, hQEq⟩

/-- **Gate-Level `11,548`-FF Silicon Netlist Constant-Time Refinement of `Kraken.RISCV.CT`
(`baochip1xSilicon_ct_refines_kraken_zkt`):**
Lifts `baochip1xQuartz_ct_refines_kraken_zkt` via `siliconChipClosedRun_iff_quartz` and
`siliconChipTimingTrace_eq_quartz` to ANY CEC-verified `11,548`-FF gate-level silicon netlist
`(siliconStep, rmap, invBit)` given `(hBij, hStep)`, proving BOTH:
1. Single-copy `ct.pdf` public hardware predictors
   `(hwCycles : Pub → Nat, hwObs : Pub → List ChipTimingObs)`
   matching `t` and `siliconChipTimingTrace`, plus `DebugAclkIdle`, `debugResetSync`, and `funcPost`
   on live `siliconAbsReg` and `siliconDbusAxiState`, AND
2. Two-run hardware timing noninterference
   `t₁ = t₂ ∧ siliconChipTimingTrace₁ = siliconChipTimingTrace₂`! -/
theorem baochip1xSilicon_ct_refines_kraken_zkt
    {Pub Sec : Type}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (qPub0 : Pub → Baochip1xState.interp) (ramsPub0 : Pub → ChipRams18)
    (envPub0 : Pub → Bao1xBusEnvState)
    (pubInputs : Pub → Nat → Baochip1xSiliconWrapIn.interp)
    (hCt : ByteIsConstantTimeAt .rv32im .zkt img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : ∀ pub, RaOutside32 baseAddr img.size (ra pub))
    (hRdwAll : ∀ pub sec₁ sec₂ q0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁
        q0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂,
      ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
        pub sec₁ q0₁ (pubInputs pub) ramTrace₁ envTrace₁ coreEnv₁ t₁ →
      ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
        pub sec₂ q0₂ (pubInputs pub) ramTrace₂ envTrace₂ coreEnv₂ t₂ →
      ∀ k < min t₁ t₂,
        let eff₁ := fun j => feedChipRams18 (ramTrace₁ j)
          (feedChipBusEnv (envTrace₁ j) (pubInputs pub j))
        let out₁ := qBaochip1xSiliconWrap.outAt q0₁ eff₁ k
        PublicChipSramRdwAgree (ramTrace₁ (k + 1)) (ramTrace₂ (k + 1)) (projChipRams18Cmd out₁)) :
    ∃ (hwCycles : Pub → Nat) (hwObs : Pub → List ChipTimingObs),
      (∀ pub sec a0 ramTrace envTrace coreEnv t, valid pub sec →
        ValidSiliconChipCtRun (siliconStep := siliconStep) hBij invBit
          img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
          pub sec a0 (pubInputs pub) ramTrace envTrace coreEnv t →
        let effIn := fun j => feedChipRams18 (ramTrace j)
          (feedChipBusEnv (envTrace j) (pubInputs pub j))
        let aT := siliconStateAt siliconStep a0 effIn t
        let _qT := unpackSiliconState hBij invBit aT
        t = hwCycles pub ∧
        DebugAclkIdle qget(_qT.vexCore.debugAclk) ∧
        qget(_qT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
        siliconChipTimingTrace siliconStep a0 (pubInputs pub) ramTrace envTrace t = hwObs pub ∧
        ∃ ks_f, funcPost pub sec ks_f ∧
          regsAgree32 (siliconAbsReg hBij invBit aT) ks_f.data.regs ∧
          memAgrees32
            (applyPendingDbusWrites (siliconDbusAxiState hBij invBit aT) (envTrace t).extMem)
            ks_f.data.dmem ∧
          ks_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) ∧
      (∀ pub sec₁ sec₂ a0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ a0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂,
        valid pub sec₁ → valid pub sec₂ →
        ValidSiliconChipCtRun (siliconStep := siliconStep) hBij invBit
          img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
          pub sec₁ a0₁ (pubInputs pub) ramTrace₁ envTrace₁ coreEnv₁ t₁ →
        ValidSiliconChipCtRun (siliconStep := siliconStep) hBij invBit
          img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
          pub sec₂ a0₂ (pubInputs pub) ramTrace₂ envTrace₂ coreEnv₂ t₂ →
        t₁ = t₂ ∧
        siliconChipTimingTrace siliconStep a0₁ (pubInputs pub) ramTrace₁ envTrace₁ t₁ =
          siliconChipTimingTrace siliconStep a0₂ (pubInputs pub) ramTrace₂ envTrace₂ t₂) := by
  obtain ⟨hwCycles, hwObs, hSingle, hTwo⟩ :=
    baochip1xQuartz_ct_refines_kraken_zkt img baseAddr pc0 ra mkInit valid funcPost
      qPub0 ramsPub0 envPub0 pubInputs hCt hM2 hRaOut hRdwAll
  refine ⟨hwCycles, hwObs, fun pub sec a0 ramTrace envTrace coreEnv t hv r => ?_,
    fun pub sec₁ sec₂ a0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ a0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂
        hv₁ hv₂ r₁ r₂ => ?_⟩
  · obtain ⟨rQ, hQEq⟩ := validSiliconChipCtRun_to_quartz hStep r
    have hRes := hSingle pub sec (unpackSiliconState hBij invBit a0) ramTrace envTrace coreEnv t
      hv rQ
    dsimp only at hRes ⊢
    rw [hQEq t (Nat.le_refl t)] at hRes
    rw [siliconChipTimingTrace_eq_quartz hStep (statesRelated_unpackSiliconState hBij invBit a0)
      (pubInputs pub) ramTrace envTrace t (fun j hj => (r.pinsAll j hj).1)]
    exact hRes
  · obtain ⟨rQ₁, _⟩ := validSiliconChipCtRun_to_quartz hStep r₁
    obtain ⟨rQ₂, _⟩ := validSiliconChipCtRun_to_quartz hStep r₂
    have hRes := hTwo pub sec₁ sec₂ _ ramTrace₁ envTrace₁ coreEnv₁ t₁ _ ramTrace₂ envTrace₂
      coreEnv₂ t₂ hv₁ hv₂ rQ₁ rQ₂
    rw [siliconChipTimingTrace_eq_quartz hStep (statesRelated_unpackSiliconState hBij invBit a0₁)
        (pubInputs pub) ramTrace₁ envTrace₁ t₁ (fun j hj => (r₁.pinsAll j hj).1),
      siliconChipTimingTrace_eq_quartz hStep (statesRelated_unpackSiliconState hBij invBit a0₂)
        (pubInputs pub) ramTrace₂ envTrace₂ t₂ (fun j hj => (r₂.pinsAll j hj).1)]
    exact hRes

/-- **1-Line Certificate Corollary (`baochip1xSilicon_ct_of_cert`):**
Instantiates `(hBij, hStep)` directly from `Baochip1xSiliconCorrectness` via
`FabricM2.siliconStepEquiv_of_cert`, yielding single-copy `ct.pdf` public hardware predictors
`(hwCycles, hwObs)` + two-run hardware timing noninterference + functional correctness on ANY
certified `11,548`-FF silicon netlist! -/
theorem baochip1xSilicon_ct_of_cert
    {Pub Sec : Type} {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (qPub0 : Pub → Baochip1xState.interp) (ramsPub0 : Pub → ChipRams18)
    (envPub0 : Pub → Bao1xBusEnvState)
    (pubInputs : Pub → Nat → Baochip1xSiliconWrapIn.interp) :
    let hBij := Classical.choice hCert.bijection.2.2
    ByteIsConstantTimeAt .rv32im .zkt img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost →
    InM2Aperture baseAddr img.size →
    (∀ pub, RaOutside32 baseAddr img.size (ra pub)) →
    (∀ pub sec₁ sec₂ q0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ q0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂,
      ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
        pub sec₁ q0₁ (pubInputs pub) ramTrace₁ envTrace₁ coreEnv₁ t₁ →
      ValidQuartzChipCtRun img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
        pub sec₂ q0₂ (pubInputs pub) ramTrace₂ envTrace₂ coreEnv₂ t₂ →
      ∀ k < min t₁ t₂,
        let eff₁ := fun j => feedChipRams18 (ramTrace₁ j)
          (feedChipBusEnv (envTrace₁ j) (pubInputs pub j))
        let out₁ := qBaochip1xSiliconWrap.outAt q0₁ eff₁ k
        PublicChipSramRdwAgree (ramTrace₁ (k + 1)) (ramTrace₂ (k + 1)) (projChipRams18Cmd out₁)) →
    ∃ (hwCycles : Pub → Nat) (hwObs : Pub → List ChipTimingObs),
      (∀ pub sec a0 ramTrace envTrace coreEnv t, valid pub sec →
        ValidSiliconChipCtRun (siliconStep := siliconStep) hBij invBit
          img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
          pub sec a0 (pubInputs pub) ramTrace envTrace coreEnv t →
        let effIn := fun j => feedChipRams18 (ramTrace j)
          (feedChipBusEnv (envTrace j) (pubInputs pub j))
        let aT := siliconStateAt siliconStep a0 effIn t
        let _qT := unpackSiliconState hBij invBit aT
        t = hwCycles pub ∧
        DebugAclkIdle qget(_qT.vexCore.debugAclk) ∧
        qget(_qT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
        siliconChipTimingTrace siliconStep a0 (pubInputs pub) ramTrace envTrace t = hwObs pub ∧
        ∃ ks_f, funcPost pub sec ks_f ∧
          regsAgree32 (siliconAbsReg hBij invBit aT) ks_f.data.regs ∧
          memAgrees32
            (applyPendingDbusWrites (siliconDbusAxiState hBij invBit aT) (envTrace t).extMem)
            ks_f.data.dmem ∧
          ks_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) ∧
      (∀ pub sec₁ sec₂ a0₁ ramTrace₁ envTrace₁ coreEnv₁ t₁ a0₂ ramTrace₂ envTrace₂ coreEnv₂ t₂,
        valid pub sec₁ → valid pub sec₂ →
        ValidSiliconChipCtRun (siliconStep := siliconStep) hBij invBit
          img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
          pub sec₁ a0₁ (pubInputs pub) ramTrace₁ envTrace₁ coreEnv₁ t₁ →
        ValidSiliconChipCtRun (siliconStep := siliconStep) hBij invBit
          img baseAddr pc0 ra mkInit qPub0 ramsPub0 envPub0
          pub sec₂ a0₂ (pubInputs pub) ramTrace₂ envTrace₂ coreEnv₂ t₂ →
        t₁ = t₂ ∧
        siliconChipTimingTrace siliconStep a0₁ (pubInputs pub) ramTrace₁ envTrace₁ t₁ =
          siliconChipTimingTrace siliconStep a0₂ (pubInputs pub) ramTrace₂ envTrace₂ t₂) :=
  baochip1xSilicon_ct_refines_kraken_zkt (Classical.choice hCert.bijection.2.2) invBit
    (siliconStepEquiv_of_cert hCert) img baseAddr pc0 ra mkInit valid funcPost
    qPub0 ramsPub0 envPub0 pubInputs

/-! ## 4. Joint-Induction Whole-Chip & Silicon CT Drivers for CT-3 (`Bao1xProgGuardPolicy`) -/

private theorem quartzJoint_advance_one
    {img : ByteArray} {baseAddr pc0 ra : BitVec 32} {mkInit : MachineState 32}
    {Post : MachineState 32 → Prop} {pubLeak kPref : LeakTrace 32}
    {pol : Bao1xProgGuardPolicy img baseAddr pc0 ra mkInit Post}
    {q0 : Baochip1xState.interp} {inputs : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace : Nat → ChipRams18} {envTrace coreEnv : Nat → Bao1xBusEnvState} {t k : Nat}
    {g : PipeGhost} {ks : MachineState 32}
    (hk : k < t)
    (hRun : QuartzChipClosedRun q0 inputs ramTrace envTrace t)
    (hPins : Bao1xCleanPinSchedule inputs t)
    (hCoup : ChipM2FabricCoupled q0 inputs ramTrace envTrace coreEnv t)
    (hFcc :
      let eff := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let _st := qBaochip1xSiliconWrap.stateAt q0 eff k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hBefore : ∀ j < t,
      let eff := fun i => feedChipRams18 (ramTrace i) (feedChipBusEnv (envTrace i) (inputs i))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0 eff j) .vexCore.cpuAclk) ≠ ra)
    (hId :
      let eff := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      DebugAclkIdle qget((qBaochip1xSiliconWrap.stateAt q0 eff k) .vexCore.debugAclk))
    (hSy :
      let eff := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      qget((qBaochip1xSiliconWrap.stateAt q0 eff k) .soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()))
    (hF :
      let eff := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      FullCoreInv (img ++ nopPad16) baseAddr
        (qget((qBaochip1xSiliconWrap.stateAt q0 eff k) .vexCore.cpuAclk), (ramTrace k).cache)
        (coreEnv k) g)
    (hLk :
      let eff := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      FetchPcLockstepInv
        (qget((qBaochip1xSiliconWrap.stateAt q0 eff k) .vexCore.cpuAclk), (ramTrace k).cache))
    (hSp :
      let eff := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      SpecDecodeBoundInv
        (qget((qBaochip1xSiliconWrap.stateAt q0 eff k) .vexCore.cpuAclk), (ramTrace k).cache) g)
    (hExt :
      let eff := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      pol.ExtraInv
        (qget((qBaochip1xSiliconWrap.stateAt q0 eff k) .vexCore.cpuAclk), (ramTrace k).cache)
        (coreEnv k) g)
    (hR :
      let eff := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      Bao1xKrakenRel
        (qget((qBaochip1xSiliconWrap.stateAt q0 eff k) .vexCore.cpuAclk), (ramTrace k).cache)
        (coreEnv k) g ks)
    (hD : KrakenDmemInM2 ks)
    (hev : Eventually (byteStepCT .rv32im .bao1x img baseAddr)
      (fun st => st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ Post st.ms ∧ st.leak = pubLeak)
      ⟨ks, kPref⟩) :
    let eff := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let st := fun j => qBaochip1xSiliconWrap.stateAt q0 eff j
    let s := fun j => (qget((st j) .vexCore.cpuAclk), (ramTrace j).cache)
    let vexIn := vexInOfBaochip1x (st k) (eff k)
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((st k) .vexCore.debugAclk)
    let cpuInp : Core.CpuAclkIn.interp :=
      let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := vexIn
      (rst, rv, irq, ib, db, sr, dbgMoore, qget((st k) .vexCore.jtagTckNeg.tdoReg), ())
    ∃ g',
      CoreBusStep (s k) (coreEnv k) cpuInp (s (k + 1)) (coreEnv (k + 1)) ∧
      qget(cpuInp.rst) = 0#1 ∧
      DebugMooreQuiescent qget(cpuInp.dbgMoore) ∧
      ((Fetch.FetchStateRec.ofQ (cpuFetch (s k).1)).s2Valid = 1#1 →
        qget((icDecode (cpuICache (s k).1)) .hitValid) = 1#1 →
        IsBareMModeRv32imInst qget((icDecode (cpuICache (s k).1)) .fetchData)) ∧
      FullCoreInv (img ++ nopPad16) baseAddr (s (k + 1)) (coreEnv (k + 1)) g' ∧
      FetchPcLockstepInv (s (k + 1)) ∧
      SpecDecodeBoundInv (s (k + 1)) g' ∧
      (k + 1 < t → pol.ExtraInv (s (k + 1)) (coreEnv (k + 1)) g') := by
  extract_lets eff st s vexIn dbgMoore cpuInp
  have hEx := quartzChipClosedRun_extract_vexStep q0 inputs ramTrace envTrace t hRun hPins k hk
  obtain ⟨hRstK, _⟩ := hEx.2.2.2.2.2.2.2.2 hSy hId
  have hVexStep := quartzChipClosedRun_extract_vexBusStep hRun hPins hCoup hk
  have hDec := vexCoreBusStep_to_coreBusStep_noEbOn (qget((st k) .vexCore), (ramTrace k).cache)
    (qget((st (k + 1)) .vexCore), (ramTrace (k + 1)).cache) (coreEnv k) (coreEnv (k + 1)) vexIn
    hId hEx.2.2.2.2.1 hFcc hF.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 hVexStep
  have hev1 : Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ Post st) ks := by
    rw [← eventually_byteStepCT_erasure_iff .rv32im .bao1x img baseAddr ks kPref]
    exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩) hev
  have hG := pol.guard_of_inv (s k) (coreEnv k) g ks hF hLk hSp hExt hR hD hev1 (hBefore k hk)
  obtain ⟨g', hF', hCm, hSt⟩ := fullCoreInv_preserve_core (img ++ nopPad16) baseAddr
    (s k) (s (k + 1)) (coreEnv k) (coreEnv (k + 1)) cpuInp g hF hDec.2.2
    hRstK hDec.2.1 hG.decInImg hG.decAccessOk hG.fullWord hG.btfnAligned
  have hLS := fetchLockstep_and_specBound_preserve hF hF' hLk hDec.2.2
    hRstK hDec.2.1 hG.decInImg hG.btfnAligned
  exact ⟨g', hDec.2.2, hRstK, hDec.2.1, fun h1 h2 => (hG.decInImg h1 h2).2.2,
    hF', hLS.1, hLS.2.1, fun hlt' =>
      pol.preserve_extra (s k) (s (k + 1)) (coreEnv k) (coreEnv (k + 1)) cpuInp g g' ks
        hF hF' hLk hLS.1 hSp hLS.2.1 hExt hR hD hev1 hDec.2.2 hRstK hDec.2.1 hG
        (hBefore k hk) (hBefore (k + 1) hlt') hCm hSt⟩

/-- **Joint-Induction Whole-Chip `11,548`-FF `QuartzChipClosedRun` Constant-Time Lockstep Driver
(`baochip1xQuartz_ct_joint_lockstep`):**
Parameterized by `Bao1xProgGuardPolicy` from `Bao1xEndToEndCore.lean` — eliminates ALL
`CoreStepGuard`, ALL `PipeGhost`, and ALL `hNoEbreakAll` hypotheses for CT-3! -/
theorem baochip1xQuartz_ct_joint_lockstep
    {Pub Sec : Type} {prof : CtProfile} (hRef : prof.Refines .bao1x)
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (hCt : ByteIsConstantTimeAt .rv32im prof img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (pub : Pub) (sec₁ sec₂ : Sec) (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (pol₁ : Bao1xProgGuardPolicy img baseAddr (pc0 pub) (ra pub) (mkInit pub sec₁)
      (funcPost pub sec₁))
    (pol₂ : Bao1xProgGuardPolicy img baseAddr (pc0 pub) (ra pub) (mkInit pub sec₂)
      (funcPost pub sec₂))
    (q0₁ q0₂ : Baochip1xState.interp)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState)
    (t₁ t₂ : Nat)
    (hClean₁ : Bao1xCleanChipEntry (img ++ nopPad16) baseAddr
      (q0₁, ramTrace₁ 0) (envTrace₁ 0) (pc0 pub))
    (hClean₂ : Bao1xCleanChipEntry (img ++ nopPad16) baseAddr
      (q0₂, ramTrace₂ 0) (envTrace₂ 0) (pc0 pub))
    (hInc₁ : (Fetch.FetchStateRec.ofQ (cpuFetch qget(q0₁.vexCore.cpuAclk))).inc = 0#1)
    (hInc₂ : (Fetch.FetchStateRec.ofQ (cpuFetch qget(q0₂.vexCore.cpuAclk))).inc = 0#1)
    (hIcNoErr₁ : ICacheNoTagError (qget(q0₁.vexCore.cpuAclk), (ramTrace₁ 0).cache))
    (hIcNoErr₂ : ICacheNoTagError (qget(q0₂.vexCore.cpuAclk), (ramTrace₂ 0).cache))
    (hPub0 : Bao1xCtChipPubInit (q0₁, ramTrace₁ 0) (q0₂, ramTrace₂ 0) (envTrace₁ 0) (envTrace₂ 0))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size (ra pub))
    (hPins₁ : Bao1xCleanPinSchedule inputs₁ t₁)
    (hPins₂ : Bao1xCleanPinSchedule inputs₂ t₂)
    (hRun₁ : QuartzChipClosedRun q0₁ inputs₁ ramTrace₁ envTrace₁ t₁)
    (hRun₂ : QuartzChipClosedRun q0₂ inputs₂ ramTrace₂ envTrace₂ t₂)
    (hCoup₁ : ChipM2FabricCoupled q0₁ inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁)
    (hCoup₂ : ChipM2FabricCoupled q0₂ inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂)
    (hPubIn : Bao1xCtChipPubInputsEq q0₁ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂))
    (hFcc₁ : ∀ k < t₁,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hFcc₂ : ∀ k < t₂,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      let _st := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hSpecEx : ∀ k < min t₁ t₂,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      SpecExLeakAgree img baseAddr (ra pub)
        (qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.cpuAclk), (ramTrace₁ k).cache)
        (qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k) .vexCore.cpuAclk), (ramTrace₂ k).cache))
    (hRegs₁ : regsAgree32 (qvecGet (cpuRegFile qget(q0₁.vexCore.cpuAclk)).2.2.1)
      (mkInit pub sec₁).data.regs)
    (hMem₁ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₁.vexCore.cpuAclk)) (envTrace₁ 0).extMem)
      (mkInit pub sec₁).data.dmem)
    (hPc₁ : (mkInit pub sec₁).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₁ : KrakenDmemInM2 (mkInit pub sec₁))
    (hRegs₂ : regsAgree32 (qvecGet (cpuRegFile qget(q0₂.vexCore.cpuAclk)).2.2.1)
      (mkInit pub sec₂).data.regs)
    (hMem₂ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0₂.vexCore.cpuAclk)) (envTrace₂ 0).extMem)
      (mkInit pub sec₂).data.dmem)
    (hPc₂ : (mkInit pub sec₂).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₂ : KrakenDmemInM2 (mkInit pub sec₂))
    (hBefore₁ : ∀ k < t₁,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k) .vexCore.cpuAclk) ≠ ra pub)
    (hat₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁) .vexCore.cpuAclk) = ra pub)
    (hBefore₂ : ∀ k < t₂,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k) .vexCore.cpuAclk) ≠ ra pub)
    (hat₂ :
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t₂) .vexCore.cpuAclk) = ra pub) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let _st₁T := qBaochip1xSiliconWrap.stateAt q0₁ eff₁ t₁
    let _st₂T := qBaochip1xSiliconWrap.stateAt q0₂ eff₂ t₂
    t₁ = t₂ ∧
    DebugAclkIdle qget(_st₁T.vexCore.debugAclk) ∧
    DebugAclkIdle qget(_st₂T.vexCore.debugAclk) ∧
    qget(_st₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(_st₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    (∀ k ≤ t₁,
      ChipPubStateEqNS (qBaochip1xSiliconWrap.stateAt q0₁ eff₁ k, ramTrace₁ k)
                       (envTrace₁ k) (coreEnv₁ k)
                       (qBaochip1xSiliconWrap.stateAt q0₂ eff₂ k, ramTrace₂ k)
                       (envTrace₂ k) (coreEnv₂ k)) ∧
    quartzChipTimingTrace q0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      quartzChipTimingTrace q0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (∃ ks₁_f ks₂_f,
      funcPost pub sec₁ ks₁_f ∧ funcPost pub sec₂ ks₂_f ∧
      regsAgree32 (qvecGet (cpuRegFile qget(_st₁T.vexCore.cpuAclk)).2.2.1) ks₁_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(_st₁T.vexCore.cpuAclk)) (envTrace₁ t₁).extMem)
        ks₁_f.data.dmem ∧
      ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧
      regsAgree32 (qvecGet (cpuRegFile qget(_st₂T.vexCore.cpuAclk)).2.2.1) ks₂_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(_st₂T.vexCore.cpuAclk)) (envTrace₂ t₂).extMem)
        ks₂_f.data.dmem ∧
      ks₂_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) := by
  extract_lets eff₁ eff₂ _st₁T _st₂T
  let ra64 : Int64 := Int64.ofBitVec ((ra pub).zeroExtend 64)
  have hCtBao := ByteIsConstantTimeAt.of_refines hRef hCt
  obtain ⟨pubLeak, _, hPubLeak⟩ := hCtBao
  have hev₁₀ := hPubLeak pub sec₁ [] hv₁
  have hev₂₀ := hPubLeak pub sec₂ [] hv₂
  simp only [List.nil_append] at hev₁₀ hev₂₀
  let st₁ : Nat → Baochip1xState.interp := fun j => qBaochip1xSiliconWrap.stateAt q0₁ eff₁ j
  let st₂ : Nat → Baochip1xState.interp := fun j => qBaochip1xSiliconWrap.stateAt q0₂ eff₂ j
  let s₁ : Nat → CoreBridge.CoreWithRams :=
    fun j => (qget((st₁ j) .vexCore.cpuAclk), (ramTrace₁ j).cache)
  let s₂ : Nat → CoreBridge.CoreWithRams :=
    fun j => (qget((st₂ j) .vexCore.cpuAclk), (ramTrace₂ j).cache)
  let m := min t₁ t₂
  have hInv : ∀ k ≤ m,
      ∃ base : QuartzLockstepInv img (img ++ nopPad16) baseAddr ra64 (pubLeak pub)
          (funcPost pub sec₁) (funcPost pub sec₂)
          q0₁ q0₂ eff₁ eff₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ k,
        FetchPcLockstepInv (s₁ k) ∧ FetchPcLockstepInv (s₂ k) ∧
        SpecDecodeBoundInv (s₁ k) base.g₁ ∧ SpecDecodeBoundInv (s₂ k) base.g₂ ∧
        (k < t₁ → pol₁.ExtraInv (s₁ k) (coreEnv₁ k) base.g₁) ∧
        (k < t₂ → pol₂.ExtraInv (s₂ k) (coreEnv₂ k) base.g₂) ∧
        KrakenDmemInM2 base.ks₁ ∧ KrakenDmemInM2 base.ks₂ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hCleanCore₁ :
          Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr (s₁ 0) (coreEnv₁ 0) (pc0 pub) := by
        rw [hCoup₁.initEq]; exact hClean₁.vexClean.coreClean
      have hCleanCore₂ :
          Bao1xCleanCoreEntry (img ++ nopPad16) baseAddr (s₂ 0) (coreEnv₂ 0) (pc0 pub) := by
        rw [hCoup₂.initEq]; exact hClean₂.vexClean.coreClean
      obtain ⟨g₁₀, hF₁₀, hWb₁, hMm₁, hEx₁, hA₁₀⟩ :=
        fullCoreInv_of_cleanEntry (img ++ nopPad16) baseAddr (s₁ 0) (coreEnv₁ 0) (pc0 pub)
          hCleanCore₁ hIcNoErr₁
      obtain ⟨g₂₀, hF₂₀, hWb₂, hMm₂, hEx₂, hA₂₀⟩ :=
        fullCoreInv_of_cleanEntry (img ++ nopPad16) baseAddr (s₂ 0) (coreEnv₂ 0) (pc0 pub)
          hCleanCore₂ hIcNoErr₂
      have hMemCore₁ : memAgrees32
          (applyPendingDbusWrites (cpuDbusAxi (s₁ 0).1) (coreEnv₁ 0).extMem)
          (mkInit pub sec₁).data.dmem := by rw [hCoup₁.initEq]; exact hMem₁
      have hMemCore₂ : memAgrees32
          (applyPendingDbusWrites (cpuDbusAxi (s₂ 0).1) (coreEnv₂ 0).extMem)
          (mkInit pub sec₂).data.dmem := by rw [hCoup₂.initEq]; exact hMem₂
      have hR₁₀ : Bao1xKrakenRel (s₁ 0) (coreEnv₁ 0) g₁₀ (mkInit pub sec₁) :=
        { regsEq := hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁
          memEq  := hF₁₀.pipe.archMem0Eq.symm ▸ hMemCore₁
          pcEq   := hA₁₀.symm ▸ hPc₁
          x0Zero := regsAgree32_x0_ct (hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁) }
      have hR₂₀ : Bao1xKrakenRel (s₂ 0) (coreEnv₂ 0) g₂₀ (mkInit pub sec₂) :=
        { regsEq := hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂
          memEq  := hF₂₀.pipe.archMem0Eq.symm ▸ hMemCore₂
          pcEq   := hA₂₀.symm ▸ hPc₂
          x0Zero := regsAgree32_x0_ct (hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂) }
      have hPub0NS : ChipPubStateEqNS (st₁ 0, ramTrace₁ 0) (envTrace₁ 0) (coreEnv₁ 0)
                                      (st₂ 0, ramTrace₂ 0) (envTrace₂ 0) (coreEnv₂ 0) := by
        rw [hCoup₁.initEq, hCoup₂.initEq]; exact hPub0.toNS
      exact ⟨{
        g₁ := g₁₀, g₂ := g₂₀, ks₁ := mkInit pub sec₁, ks₂ := mkInit pub sec₂, kPref := []
        id₁ := hClean₁.vexClean.debugIdle, id₂ := hClean₂.vexClean.debugIdle
        sy₁ := hClean₁.debugResetSyncIdle, sy₂ := hClean₂.debugResetSyncIdle
        f₁ := hF₁₀, f₂ := hF₂₀, exB₁ := exBareInv_of_cleanEntry hCleanCore₁
        rsp0 := hPub0.ptwRsp0, cb₁ := hPub0.cbInv₁, pubK := hPub0NS
        rel₁ := hR₁₀, rel₂ := hR₂₀, ev₁ := hev₁₀, ev₂ := hev₂₀
        obsPrev := fun _ hj => absurd hj (Nat.not_lt_zero _)
      }, fetchPcLockstepInv_of_cleanEntry hCleanCore₁ hInc₁,
        fetchPcLockstepInv_of_cleanEntry hCleanCore₂ hInc₂,
        specDecodeBoundInv_of_cleanEntry hMm₁, specDecodeBoundInv_of_cleanEntry hMm₂,
        fun _ => pol₁.init_extra (s₁ 0) (coreEnv₁ 0) g₁₀ hCleanCore₁ hInc₁ hF₁₀
          hWb₁ hMm₁ hEx₁ hA₁₀ hR₁₀,
        fun _ => pol₂.init_extra (s₂ 0) (coreEnv₂ 0) g₂₀ hCleanCore₂ hInc₂ hF₂₀
          hWb₂ hMm₂ hEx₂ hA₂₀ hR₂₀,
        hDom₁, hDom₂⟩
    | succ k ih =>
      intro hle
      have hlt : k < m := Nat.lt_of_succ_le hle
      have hlt₁ : k < t₁ := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
      have hlt₂ : k < t₂ := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
      obtain ⟨c, hLk₁, hLk₂, hSp₁, hSp₂, hExt₁, hExt₂, hD₁, hD₂⟩ := ih (Nat.le_of_lt hlt)
      obtain ⟨g₁', hStep₁, hRst₁K, hDbg₁, hDecNoExc₁, hF₁', hLk₁', hSp₁', hExt₁'⟩ :=
        quartzJoint_advance_one hlt₁ hRun₁ hPins₁ hCoup₁ (hFcc₁ k hlt₁) hBefore₁
          c.id₁ c.sy₁ c.f₁ hLk₁ hSp₁ (hExt₁ hlt₁) c.rel₁ hD₁ c.ev₁
      obtain ⟨g₂', hStep₂, hRst₂K, hDbg₂, hDecNoExc₂, hF₂', hLk₂', hSp₂', hExt₂'⟩ :=
        quartzJoint_advance_one hlt₂ hRun₂ hPins₂ hCoup₂ (hFcc₂ k hlt₂) hBefore₂
          c.id₂ c.sy₂ c.f₂ hLk₂ hSp₂ (hExt₂ hlt₂) c.rel₂ hD₂ c.ev₂
      have hExB₁' := exBareInv_preserve c.exB₁ c.f₁.pipe.bareMMode hStep₁ hRst₁K hDbg₁ hDecNoExc₁
      have hExLeakNS := exLeakNS_of_ct_pipeline hM2 hRaOut c.pubK.vexPub.corePub
        (pipeGhostInv_append_left c.f₁.pipe) (pipeGhostInv_append_left c.f₂.pipe)
        c.rel₁ c.rel₂ c.ev₁ c.ev₂ (hBefore₁ k hlt₁) (hSpecEx k hlt)
      obtain ⟨hPubNext, hCbNext, hId₁', hId₂', hSy₁', hSy₂', hRsp0', hObsK, hFireEq⟩ :=
        quartzChipStep_pubStateEq_lockstep_2k hlt₁ hlt₂ hRun₁ hRun₂ hPins₁ hPins₂ hCoup₁ hCoup₂
          c.pubK c.cb₁ c.id₁ c.sy₁ c.sy₂ c.f₁.pipe.bareMMode c.f₂.pipe.bareMMode c.rsp0
          (hPubIn.pinsEq k hlt) (hPubIn.rdwEq k hlt) (hFcc₁ k hlt₁)
          c.f₁.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (awInM2_of_fullCoreInv c.f₁)
          c.exB₁ (memBare_of_fullCoreInv c.f₁) hExLeakNS
      obtain ⟨ks₁', ks₂', kPref', hR₁', hR₂', hD₁', hD₂', hev₁', hev₂'⟩ :=
        coreBusStep_ct_pair_kraken_step hM2
          (pipeGhostInv_append_left c.f₁.pipe) (pipeGhostInv_append_left hF₁'.pipe)
          (pipeGhostInv_append_left c.f₂.pipe) (pipeGhostInv_append_left hF₂'.pipe)
          hStep₁ hStep₂ hRst₁K hRst₂K hDbg₁ hDbg₂ hDecNoExc₁ hDecNoExc₂
          hFireEq (hBefore₁ k hlt₁) (hBefore₂ k hlt₂) c.rel₁ c.rel₂ c.ev₁ c.ev₂
      exact ⟨{
        g₁ := g₁', g₂ := g₂', ks₁ := ks₁', ks₂ := ks₂', kPref := kPref'
        id₁ := hId₁', id₂ := hId₂', sy₁ := hSy₁', sy₂ := hSy₂'
        f₁ := hF₁', f₂ := hF₂', exB₁ := hExB₁', rsp0 := hRsp0', cb₁ := hCbNext, pubK := hPubNext
        rel₁ := hR₁', rel₂ := hR₂', ev₁ := hev₁', ev₂ := hev₂'
        obsPrev := fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
          · exact c.obsPrev j hjlt
          · exact hObsK
      }, hLk₁', hLk₂', hSp₁', hSp₂', hExt₁', hExt₂', hD₁' hD₁, hD₂' hD₂⟩
  exact ct_chip_final_of_inv hRaOut hCoup₁ hCoup₂ hBefore₁ hat₁ hBefore₂ hat₂
    (fun k hk => (hInv k hk).elim fun base _ => ⟨base⟩)

/-- **Joint-Induction Gate-Level `11,548`-FF Silicon Netlist Constant-Time Lockstep Driver
(`baochip1xSilicon_ct_joint_lockstep`):**
Lifts `baochip1xQuartz_ct_joint_lockstep` via `siliconChipClosedRun_iff_quartz` and
`siliconChipTimingTrace_eq_quartz` to ANY CEC-verified `11,548`-FF gate-level silicon netlist
`(siliconStep, rmap, invBit)` with **ZERO `CoreStepGuard`, ZERO `PipeGhost`, and
ZERO `hNoEbreakAll`**
hypotheses for CT-3! -/
theorem baochip1xSilicon_ct_joint_lockstep
    {Pub Sec : Type} {prof : CtProfile} (hRef : prof.Refines .bao1x)
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (hCt : ByteIsConstantTimeAt .rv32im prof img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (pub : Pub) (sec₁ sec₂ : Sec) (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (pol₁ : Bao1xProgGuardPolicy img baseAddr (pc0 pub) (ra pub) (mkInit pub sec₁)
      (funcPost pub sec₁))
    (pol₂ : Bao1xProgGuardPolicy img baseAddr (pc0 pub) (ra pub) (mkInit pub sec₂)
      (funcPost pub sec₂))
    (a0₁ a0₂ : BitVec Baochip1xState.size)
    (inputs₁ inputs₂ : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace₁ ramTrace₂ : Nat → ChipRams18)
    (envTrace₁ envTrace₂ coreEnv₁ coreEnv₂ : Nat → Bao1xBusEnvState)
    (t₁ t₂ : Nat)
    (hClean₁ : Bao1xCleanChipEntry (img ++ nopPad16) baseAddr
      (unpackSiliconState hBij invBit a0₁, ramTrace₁ 0) (envTrace₁ 0) (pc0 pub))
    (hClean₂ : Bao1xCleanChipEntry (img ++ nopPad16) baseAddr
      (unpackSiliconState hBij invBit a0₂, ramTrace₂ 0) (envTrace₂ 0) (pc0 pub))
    (hInc₁ : (Fetch.FetchStateRec.ofQ
      (cpuFetch qget((unpackSiliconState hBij invBit a0₁) .vexCore.cpuAclk))).inc = 0#1)
    (hInc₂ : (Fetch.FetchStateRec.ofQ
      (cpuFetch qget((unpackSiliconState hBij invBit a0₂) .vexCore.cpuAclk))).inc = 0#1)
    (hIcNoErr₁ : ICacheNoTagError
      (qget((unpackSiliconState hBij invBit a0₁) .vexCore.cpuAclk), (ramTrace₁ 0).cache))
    (hIcNoErr₂ : ICacheNoTagError
      (qget((unpackSiliconState hBij invBit a0₂) .vexCore.cpuAclk), (ramTrace₂ 0).cache))
    (hPub0 : Bao1xCtSiliconPubInit hBij invBit a0₁ a0₂ (ramTrace₁ 0) (ramTrace₂ 0)
      (envTrace₁ 0) (envTrace₂ 0))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size (ra pub))
    (hPins₁ : Bao1xCleanPinSchedule inputs₁ t₁)
    (hPins₂ : Bao1xCleanPinSchedule inputs₂ t₂)
    (hSiRun₁ : SiliconChipClosedRun siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁)
    (hSiRun₂ : SiliconChipClosedRun siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂)
    (hCoup₁ : ChipM2FabricCoupled
      (unpackSiliconState hBij invBit a0₁) inputs₁ ramTrace₁ envTrace₁ coreEnv₁ t₁)
    (hCoup₂ : ChipM2FabricCoupled
      (unpackSiliconState hBij invBit a0₂) inputs₂ ramTrace₂ envTrace₂ coreEnv₂ t₂)
    (hPubIn : Bao1xCtChipPubInputsEq (unpackSiliconState hBij invBit a0₁)
      inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ (min t₁ t₂))
    (hFcc₁ : ∀ k < t₁,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0₁ eff₁ k)
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hFcc₂ : ∀ k < t₂,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0₂ eff₂ k)
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hSpecEx : ∀ k < min t₁ t₂,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      let _st₁ := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0₁ eff₁ k)
      let _st₂ := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0₂ eff₂ k)
      SpecExLeakAgree img baseAddr (ra pub)
        (qget(_st₁.vexCore.cpuAclk), (ramTrace₁ k).cache)
        (qget(_st₂.vexCore.cpuAclk), (ramTrace₂ k).cache))
    (hRegs₁ : regsAgree32 (siliconAbsReg hBij invBit a0₁) (mkInit pub sec₁).data.regs)
    (hMem₁ : memAgrees32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₁) (envTrace₁ 0).extMem)
      (mkInit pub sec₁).data.dmem)
    (hPc₁ : (mkInit pub sec₁).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₁ : KrakenDmemInM2 (mkInit pub sec₁))
    (hRegs₂ : regsAgree32 (siliconAbsReg hBij invBit a0₂) (mkInit pub sec₂).data.regs)
    (hMem₂ : memAgrees32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0₂) (envTrace₂ 0).extMem)
      (mkInit pub sec₂).data.dmem)
    (hPc₂ : (mkInit pub sec₂).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₂ : KrakenDmemInM2 (mkInit pub sec₂))
    (hBefore₁ : ∀ k < t₁,
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0₁ eff₁ k) ≠ ra pub)
    (hat₁ :
      let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0₁ eff₁ t₁) = ra pub)
    (hBefore₂ : ∀ k < t₂,
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0₂ eff₂ k) ≠ ra pub)
    (hat₂ :
      let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0₂ eff₂ t₂) = ra pub) :
    let eff₁ := fun j => feedChipRams18 (ramTrace₁ j) (feedChipBusEnv (envTrace₁ j) (inputs₁ j))
    let eff₂ := fun j => feedChipRams18 (ramTrace₂ j) (feedChipBusEnv (envTrace₂ j) (inputs₂ j))
    let a₁T := siliconStateAt siliconStep a0₁ eff₁ t₁
    let a₂T := siliconStateAt siliconStep a0₂ eff₂ t₂
    let _q₁T := unpackSiliconState hBij invBit a₁T
    let _q₂T := unpackSiliconState hBij invBit a₂T
    t₁ = t₂ ∧
    DebugAclkIdle qget(_q₁T.vexCore.debugAclk) ∧
    DebugAclkIdle qget(_q₂T.vexCore.debugAclk) ∧
    qget(_q₁T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    qget(_q₂T.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    siliconChipTimingTrace siliconStep a0₁ inputs₁ ramTrace₁ envTrace₁ t₁ =
      siliconChipTimingTrace siliconStep a0₂ inputs₂ ramTrace₂ envTrace₂ t₂ ∧
    (∃ ks₁_f ks₂_f,
      funcPost pub sec₁ ks₁_f ∧ funcPost pub sec₂ ks₂_f ∧
      regsAgree32 (siliconAbsReg hBij invBit a₁T) ks₁_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₁T) (envTrace₁ t₁).extMem)
        ks₁_f.data.dmem ∧
      ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧
      regsAgree32 (siliconAbsReg hBij invBit a₂T) ks₂_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a₂T) (envTrace₂ t₂).extMem)
        ks₂_f.data.dmem ∧
      ks₂_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) := by
  extract_lets eff₁ eff₂ a₁T a₂T _q₁T _q₂T
  let q0₁ := unpackSiliconState hBij invBit a0₁
  let q0₂ := unpackSiliconState hBij invBit a0₂
  obtain ⟨hIff₁, hSt₁, _, _⟩ := siliconChipClosedRun_iff_quartz hStep
    (statesRelated_unpackSiliconState hBij invBit a0₁) inputs₁ ramTrace₁ envTrace₁ t₁
    (fun j hj => (hPins₁ j hj).1)
  obtain ⟨hIff₂, hSt₂, _, _⟩ := siliconChipClosedRun_iff_quartz hStep
    (statesRelated_unpackSiliconState hBij invBit a0₂) inputs₂ ramTrace₂ envTrace₂ t₂
    (fun j hj => (hPins₂ j hj).1)
  have hQEq₁ : ∀ j ≤ t₁, qBaochip1xSiliconWrap.stateAt q0₁ eff₁ j =
      unpackSiliconState hBij invBit (siliconStateAt siliconStep a0₁ eff₁ j) :=
    fun j hj => (unpack_unapplyRMap_of_statesRelated hBij invBit (hSt₁ j hj)).symm
  have hQEq₂ : ∀ j ≤ t₂, qBaochip1xSiliconWrap.stateAt q0₂ eff₂ j =
      unpackSiliconState hBij invBit (siliconStateAt siliconStep a0₂ eff₂ j) :=
    fun j hj => (unpack_unapplyRMap_of_statesRelated hBij invBit (hSt₂ j hj)).symm
  have hRes := baochip1xQuartz_ct_joint_lockstep hRef img baseAddr pc0 ra mkInit valid funcPost hCt
    pub sec₁ sec₂ hv₁ hv₂ pol₁ pol₂ q0₁ q0₂ inputs₁ inputs₂ ramTrace₁ ramTrace₂ envTrace₁ envTrace₂
    coreEnv₁ coreEnv₂ t₁ t₂ hClean₁ hClean₂ hInc₁ hInc₂ hIcNoErr₁ hIcNoErr₂ hPub0 hM2 hRaOut
    hPins₁ hPins₂ (hIff₁.mp hSiRun₁) (hIff₂.mp hSiRun₂) hCoup₁ hCoup₂ hPubIn
    (fun k hk => by dsimp only; rw [hQEq₁ k (Nat.le_of_lt hk)]; exact hFcc₁ k hk)
    (fun k hk => by dsimp only; rw [hQEq₂ k (Nat.le_of_lt hk)]; exact hFcc₂ k hk)
    (fun k hk => by
      dsimp only
      rw [hQEq₁ k (Nat.le_of_lt (Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _))),
          hQEq₂ k (Nat.le_of_lt (Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)))]
      exact hSpecEx k hk)
    hRegs₁ hMem₁ hPc₁ hDom₁ hRegs₂ hMem₂ hPc₂ hDom₂
    (fun k hk => by dsimp only; rw [hQEq₁ k (Nat.le_of_lt hk)]; exact hBefore₁ k hk)
    (by dsimp only; rw [hQEq₁ t₁ (Nat.le_refl t₁)]; exact hat₁)
    (fun k hk => by dsimp only; rw [hQEq₂ k (Nat.le_of_lt hk)]; exact hBefore₂ k hk)
    (by dsimp only; rw [hQEq₂ t₂ (Nat.le_refl t₂)]; exact hat₂)
  dsimp only at hRes
  rw [hQEq₁ t₁ (Nat.le_refl t₁), hQEq₂ t₂ (Nat.le_refl t₂)] at hRes
  rcases hRes with ⟨htEq, hId₁, hId₂, hSy₁, hSy₂, _, hTrEq, hFin⟩
  rw [siliconChipTimingTrace_eq_quartz hStep (statesRelated_unpackSiliconState hBij invBit a0₁)
      inputs₁ ramTrace₁ envTrace₁ t₁ (fun j hj => (hPins₁ j hj).1),
    siliconChipTimingTrace_eq_quartz hStep (statesRelated_unpackSiliconState hBij invBit a0₂)
      inputs₂ ramTrace₂ envTrace₂ t₂ (fun j hj => (hPins₂ j hj).1)]
  exact ⟨htEq, hId₁, hId₂, hSy₁, hSy₂, hTrEq, hFin⟩

/-! ## 5. Strict Axiom Hygiene Audit (`<= std3`, Zero `sorry`/`native_decide`/`bv_decide`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1xQuartz_ct_lockstep_of_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baochip1xQuartz_ct_lockstep_of_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1xQuartz_ct_refines_kraken_zkt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baochip1xQuartz_ct_refines_kraken_zkt

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1xSilicon_ct_refines_kraken_zkt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baochip1xSilicon_ct_refines_kraken_zkt

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1xSilicon_ct_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baochip1xSilicon_ct_of_cert

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1xQuartz_ct_joint_lockstep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baochip1xQuartz_ct_joint_lockstep

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1xSilicon_ct_joint_lockstep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baochip1xSilicon_ct_joint_lockstep

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines
