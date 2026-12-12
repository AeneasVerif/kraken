/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtCoreRefinesBase
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x Core Constant-Time Refinement (`Kraken.RISCV.CT` → Live RTL)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtCoreRefines`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-warning (`<= std3`) CT-2 Core
refinement theorems connecting `Kraken.RISCV.CT` (`ByteIsConstantTimeAt`, `CtProfile.zkt`,
`CtProfile.bao1x`) directly to live Bao1x RTL (`CoreBusStep` & 3-clock-domain `VexCoreBusStep`):
1. `bao1xCore_ct_lockstep_of_kraken`
2. `bao1xCore_ct_refines_kraken_zkt`
3. `bao1xVexCore_ct_lockstep_of_kraken`
4. `bao1xVexCore_ct_refines_kraken_zkt`
5. `bao1xVexCore_ct_joint_lockstep` (parameterized by `Bao1xProgGuardPolicy` for CT-3)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs CoreStageSpecs CacheSpecs DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd

/-! ## 4. Main `CoreBusStep` Constant-Time Lockstep & `Zkt` Refinement Theorems -/

private theorem coreTimingTrace_eq_of_pointwise
    {st₁ st₂ : Nat → CpuAclkState.interp} {o₁ o₂ : Nat → VexCoreOut.interp} {t : Nat}
    (h : ∀ k < t, coreTimingObsOfCoreOut (st₁ k) (o₁ k) = coreTimingObsOfCoreOut (st₂ k) (o₂ k)) :
    coreTimingTrace st₁ o₁ t = coreTimingTrace st₂ o₂ t := by
  unfold coreTimingTrace
  exact List.map_congr_left fun k hk => h k (List.mem_range.mp hk)

/-- **Main `Core.stepCpuAclk` Constant-Time Lockstep Theorem (`bao1xCore_ct_lockstep_of_kraken`):**
Given two live `CoreBusStep` traces starting from `Bao1xCleanCoreEntry` + `ICacheNoTagError` +
`CorePubStateEq` (with ARBITRARILY DIFFERENT secret registers, `dcacheData`, and `extMem`!)
running any `img` satisfying `Kraken.RISCV.CT.ByteIsConstantTimeAt .rv32im prof img baseAddr ...`
for any capability profile `prof` refining `.bao1x` (`prof.Refines .bao1x`, e.g. `.zkt` or
`.bao1x`):
1. First arrival at `ra pub` occurs at the **EXACT SAME CYCLE `t₁ = t₂`**.
2. `CorePubStateEq (s₁ k) (env₁ k) (s₂ k) (env₂ k)` holds at **EVERY cycle `k ≤ t₁`**.
3. `coreTimingObsOfCoreOut` is **BIT-FOR-BIT IDENTICAL** at every cycle `k < t₁`, hence
   **`coreTimingTrace₁ = coreTimingTrace₂`**.
4. `funcPost` holds on **BOTH** final live hardware architectural states! -/
theorem bao1xCore_ct_lockstep_of_kraken
    {Pub Sec : Type} {prof : CtProfile} (hRef : prof.Refines .bao1x)
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (hCt : ByteIsConstantTimeAt .rv32im prof img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (pub : Pub) (sec₁ sec₂ : Sec) (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (s₁ s₂ : Nat → CoreBridge.CoreWithRams)
    (env₁ env₂ : Nat → Bao1xBusEnvState)
    (inps₁ inps₂ : Nat → Core.CpuAclkIn.interp)
    (t₁ t₂ : Nat)
    (hClean₁ : Bao1xCleanCoreEntry img baseAddr (s₁ 0) (env₁ 0) (pc0 pub))
    (hClean₂ : Bao1xCleanCoreEntry img baseAddr (s₂ 0) (env₂ 0) (pc0 pub))
    (hIcNoErr₁ : ICacheNoTagError (s₁ 0)) (hIcNoErr₂ : ICacheNoTagError (s₂ 0))
    (hPub0 : CorePubStateEq (s₁ 0) (env₁ 0) (s₂ 0) (env₂ 0))
    (hPtwRsp0 : qget((cpuMmu (s₁ 0).1) .ptw.rsp.valid) = 0#1)
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size (ra pub))
    (hStep₁ : ∀ k < t₁, CoreBusStep (s₁ k) (env₁ k) (inps₁ k) (s₁ (k + 1)) (env₁ (k + 1)))
    (hStep₂ : ∀ k < t₂, CoreBusStep (s₂ k) (env₂ k) (inps₂ k) (s₂ (k + 1)) (env₂ (k + 1)))
    (hNoRst₁ : ∀ k < t₁, qget((inps₁ k) .rst) = 0#1)
    (hNoRst₂ : ∀ k < t₂, qget((inps₂ k) .rst) = 0#1)
    (hDbg₁ : ∀ k < t₁, DebugMooreQuiescent qget((inps₁ k) .dbgMoore))
    (hDbg₂ : ∀ k < t₂, DebugMooreQuiescent qget((inps₂ k) .dbgMoore))
    (hPubIn : ∀ k < min t₁ t₂,
      (inps₁ k).2.1 = (inps₂ k).2.1 ∧
      (inps₁ k).2.2.1 = (inps₂ k).2.2.1 ∧
      (inps₁ k).2.2.2.2.2.2.1 = (inps₂ k).2.2.2.2.2.2.1)
    (hRdw : ∀ k < min t₁ t₂,
      let out₁ := (cpuAclkStepFn (s₁ k).1 (feedRamsToCpuAclk (s₁ k).2
        (feedCoreBusEnv (env₁ k) (inps₁ k)))).2
      PublicSramRdwAgree (s₁ (k + 1)).2 (s₂ (k + 1)).2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hGuard₁ : ∀ k < t₁, ∀ g,
      FullCoreInv img baseAddr (s₁ k) (env₁ k) g → CoreStepGuard img baseAddr (s₁ k) (env₁ k) g)
    (hGuard₂ : ∀ k < t₂, ∀ g,
      FullCoreInv img baseAddr (s₂ k) (env₂ k) g → CoreStepGuard img baseAddr (s₂ k) (env₂ k) g)
    (hSpecEx : ∀ k < min t₁ t₂, SpecExLeakAgree img baseAddr (ra pub) (s₁ k) (s₂ k))
    (hRegs₁ : regsAgree32 (qvecGet (cpuRegFile (s₁ 0).1).2.2.1) (mkInit pub sec₁).data.regs)
    (hMem₁ : memAgrees32 (applyPendingDbusWrites (cpuDbusAxi (s₁ 0).1) (env₁ 0).extMem)
      (mkInit pub sec₁).data.dmem)
    (hPc₁ : (mkInit pub sec₁).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hRegs₂ : regsAgree32 (qvecGet (cpuRegFile (s₂ 0).1).2.2.1) (mkInit pub sec₂).data.regs)
    (hMem₂ : memAgrees32 (applyPendingDbusWrites (cpuDbusAxi (s₂ 0).1) (env₂ 0).extMem)
      (mkInit pub sec₂).data.dmem)
    (hPc₂ : (mkInit pub sec₂).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hBefore₁ : ∀ k < t₁, absPc (s₁ k).1 ≠ ra pub) (hat₁ : absPc (s₁ t₁).1 = ra pub)
    (hBefore₂ : ∀ k < t₂, absPc (s₂ k).1 ≠ ra pub) (hat₂ : absPc (s₂ t₂).1 = ra pub) :
    let out₁ : Nat → VexCoreOut.interp := fun k =>
      (cpuAclkStepFn (s₁ k).1 (feedRamsToCpuAclk (s₁ k).2
        (feedCoreBusEnv (env₁ k) (inps₁ k)))).2
    let out₂ : Nat → VexCoreOut.interp := fun k =>
      (cpuAclkStepFn (s₂ k).1 (feedRamsToCpuAclk (s₂ k).2
        (feedCoreBusEnv (env₂ k) (inps₂ k)))).2
    t₁ = t₂ ∧
    (∀ k ≤ t₁, CorePubStateEq (s₁ k) (env₁ k) (s₂ k) (env₂ k)) ∧
    (∀ k < t₁, coreTimingObsOfCoreOut (s₁ k).1 (out₁ k) =
      coreTimingObsOfCoreOut (s₂ k).1 (out₂ k)) ∧
    coreTimingTrace (fun k => (s₁ k).1) out₁ t₁ =
      coreTimingTrace (fun k => (s₂ k).1) out₂ t₂ ∧
    (∃ ks₁_f ks₂_f,
      funcPost pub sec₁ ks₁_f ∧ funcPost pub sec₂ ks₂_f ∧
      regsAgree32 (qvecGet (cpuRegFile (s₁ t₁).1).2.2.1) ks₁_f.data.regs ∧
      memAgrees32 (applyPendingDbusWrites (cpuDbusAxi (s₁ t₁).1) (env₁ t₁).extMem)
        ks₁_f.data.dmem ∧
      ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧
      regsAgree32 (qvecGet (cpuRegFile (s₂ t₂).1).2.2.1) ks₂_f.data.regs ∧
      memAgrees32 (applyPendingDbusWrites (cpuDbusAxi (s₂ t₂).1) (env₂ t₂).extMem)
        ks₂_f.data.dmem ∧
      ks₂_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) := by
  let ra64 : Int64 := Int64.ofBitVec ((ra pub).zeroExtend 64)
  have hCtBao := ByteIsConstantTimeAt.of_refines hRef hCt
  obtain ⟨pubLeak, _, hPubLeak⟩ := hCtBao
  have hev₁₀ := hPubLeak pub sec₁ [] hv₁
  have hev₂₀ := hPubLeak pub sec₂ [] hv₂
  simp only [List.nil_append] at hev₁₀ hev₂₀
  let m := min t₁ t₂
  let out₁ : Nat → VexCoreOut.interp := fun k =>
    (cpuAclkStepFn (s₁ k).1 (feedRamsToCpuAclk (s₁ k).2 (feedCoreBusEnv (env₁ k) (inps₁ k)))).2
  let out₂ : Nat → VexCoreOut.interp := fun k =>
    (cpuAclkStepFn (s₂ k).1 (feedRamsToCpuAclk (s₂ k).2 (feedCoreBusEnv (env₂ k) (inps₂ k)))).2
  have hInv : ∀ k ≤ m,
      ∃ g₁ g₂ ks₁ ks₂ kPref,
        FullCoreInv img baseAddr (s₁ k) (env₁ k) g₁ ∧
        FullCoreInv img baseAddr (s₂ k) (env₂ k) g₂ ∧
        ExBareInv (s₁ k) ∧
        qget((cpuMmu (s₁ k).1) .ptw.rsp.valid) = 0#1 ∧
        CorePubStateEq (s₁ k) (env₁ k) (s₂ k) (env₂ k) ∧
        Bao1xKrakenRel (s₁ k) (env₁ k) g₁ ks₁ ∧
        Bao1xKrakenRel (s₂ k) (env₂ k) g₂ ks₂ ∧
        Eventually (byteStepCT .rv32im .bao1x img baseAddr)
          (fun st => st.ms.pc = ra64 ∧ funcPost pub sec₁ st.ms ∧ st.leak = pubLeak pub)
          ⟨ks₁, kPref⟩ ∧
        Eventually (byteStepCT .rv32im .bao1x img baseAddr)
          (fun st => st.ms.pc = ra64 ∧ funcPost pub sec₂ st.ms ∧ st.leak = pubLeak pub)
          ⟨ks₂, kPref⟩ ∧
        (∀ j < k, coreTimingObsOfCoreOut (s₁ j).1 (out₁ j) =
          coreTimingObsOfCoreOut (s₂ j).1 (out₂ j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨g₁₀, hF₁₀, _, _, _, hA₁₀⟩ :=
        fullCoreInv_of_cleanEntry img baseAddr (s₁ 0) (env₁ 0) (pc0 pub) hClean₁ hIcNoErr₁
      obtain ⟨g₂₀, hF₂₀, _, _, _, hA₂₀⟩ :=
        fullCoreInv_of_cleanEntry img baseAddr (s₂ 0) (env₂ 0) (pc0 pub) hClean₂ hIcNoErr₂
      have hR₁₀ : Bao1xKrakenRel (s₁ 0) (env₁ 0) g₁₀ (mkInit pub sec₁) :=
        { regsEq := hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁
          memEq  := hF₁₀.pipe.archMem0Eq.symm ▸ hMem₁
          pcEq   := hA₁₀.symm ▸ hPc₁
          x0Zero := regsAgree32_x0_ct (hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁) }
      have hR₂₀ : Bao1xKrakenRel (s₂ 0) (env₂ 0) g₂₀ (mkInit pub sec₂) :=
        { regsEq := hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂
          memEq  := hF₂₀.pipe.archMem0Eq.symm ▸ hMem₂
          pcEq   := hA₂₀.symm ▸ hPc₂
          x0Zero := regsAgree32_x0_ct (hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂) }
      exact ⟨g₁₀, g₂₀, mkInit pub sec₁, mkInit pub sec₂, [], hF₁₀, hF₂₀,
        exBareInv_of_cleanEntry hClean₁, hPtwRsp0, hPub0, hR₁₀, hR₂₀, hev₁₀, hev₂₀,
        fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hle
      have hlt : k < m := Nat.lt_of_succ_le hle
      have hlt₁ : k < t₁ := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
      have hlt₂ : k < t₂ := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
      obtain ⟨g₁, g₂, ks₁, ks₂, kPref, hF₁, hF₂, hExB₁, hRsp0, hPubK, hR₁, hR₂, hev₁K, hev₂K,
        hObsPrev⟩ := ih (Nat.le_of_lt hlt)
      have hG₁ := hGuard₁ k hlt₁ g₁ hF₁
      have hG₂ := hGuard₂ k hlt₂ g₂ hF₂
      obtain ⟨g₁', hF₁', _, _⟩ := fullCoreInv_preserve img baseAddr (s₁ k) (s₁ (k + 1))
        (env₁ k) (env₁ (k + 1)) (inps₁ k) g₁ hF₁ (hStep₁ k hlt₁) (hNoRst₁ k hlt₁) (hDbg₁ k hlt₁)
        hG₁.decInImg hG₁.decAccessOk hG₁.decUnusedReg hG₁.fullWord hG₁.btfnAligned
      obtain ⟨g₂', hF₂', _, _⟩ := fullCoreInv_preserve img baseAddr (s₂ k) (s₂ (k + 1))
        (env₂ k) (env₂ (k + 1)) (inps₂ k) g₂ hF₂ (hStep₂ k hlt₂) (hNoRst₂ k hlt₂) (hDbg₂ k hlt₂)
        hG₂.decInImg hG₂.decAccessOk hG₂.decUnusedReg hG₂.fullWord hG₂.btfnAligned
      have hExB₁' := exBareInv_preserve hExB₁ hF₁.pipe.bareMMode (hStep₁ k hlt₁) (hNoRst₁ k hlt₁)
        (hDbg₁ k hlt₁) (fun h1 h2 => (hG₁.decInImg h1 h2).2.2)
      have hRsp0' := ptwRspValid_zero_preserve hF₁.pipe.bareMMode hRsp0 (hStep₁ k hlt₁)
        (hNoRst₁ k hlt₁) (hDbg₁ k hlt₁)
      have hGod0 : (inps₁ k).2.2.2.2.2.2.1.1.2.2.1 = 0#1 := by
        have hZ := (hDbg₁ k hlt₁).1
        change (inps₁ k).2.2.2.2.2.2.1.1 = (0#1, 0#1, 0#1, 0#1, 0#1, ()) at hZ; rw [hZ]
      have hExLeak := exLeak_of_ct_pipeline hM2 hRaOut hPubK hF₁.pipe hF₂.pipe hR₁ hR₂
        hev₁K hev₂K (hBefore₁ k hlt₁) (hSpecEx k hlt)
      obtain ⟨hRv, hIrq, hDbgEq⟩ := hPubIn k hlt
      obtain ⟨hPubNext, hObsK⟩ := coreBusStep_pubStateEq_lockstep hPubK hF₁.pipe.bareMMode
        hF₂.pipe.bareMMode hRsp0 (hNoRst₁ k hlt₁) (hNoRst₂ k hlt₂) hRv hIrq hDbgEq hGod0
        (hRdw k hlt) hExB₁ (memBare_of_fullCoreInv hF₁) hExLeak (hStep₁ k hlt₁) (hStep₂ k hlt₂)
      have hObsAll : ∀ j < k + 1, coreTimingObsOfCoreOut (s₁ j).1 (out₁ j) =
          coreTimingObsOfCoreOut (s₂ j).1 (out₂ j) := fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
        · exact hObsPrev j hjlt
        · exact hObsK
      have hFireEq : qget((coreWbCommit (s₁ k).1) .fire) = qget((coreWbCommit (s₂ k).1) .fire) :=
        congrArg CoreTimingObs.wbFire hObsK
      have hDecNoExc₁ : (Fetch.FetchStateRec.ofQ (cpuFetch (s₁ k).1)).s2Valid = 1#1 →
          qget((icDecode (cpuICache (s₁ k).1)) .hitValid) = 1#1 →
          IsBareMModeRv32imInst qget((icDecode (cpuICache (s₁ k).1)) .fetchData) :=
        fun h1 h2 => (hG₁.decInImg h1 h2).2.2
      have hDecNoExc₂ : (Fetch.FetchStateRec.ofQ (cpuFetch (s₂ k).1)).s2Valid = 1#1 →
          qget((icDecode (cpuICache (s₂ k).1)) .hitValid) = 1#1 →
          IsBareMModeRv32imInst qget((icDecode (cpuICache (s₂ k).1)) .fetchData) :=
        fun h1 h2 => (hG₂.decInImg h1 h2).2.2
      rcases bv1_cases qget((coreWbCommit (s₁ k).1) .fire) with hF0 | hF1
      · have hR₁' := coreBusStep_stutter_preserves_kraken_rel img baseAddr (s₁ k) (s₁ (k + 1))
          (env₁ k) (env₁ (k + 1)) (inps₁ k) g₁ g₁' ks₁ hF₁.pipe hF₁'.pipe (hStep₁ k hlt₁)
          (hNoRst₁ k hlt₁) (hDbg₁ k hlt₁) hF0 hDecNoExc₁ hF₁'.pipe.bareMMode.hadExcZero
          hF₁'.pipe.bareMMode.excValidsZero hR₁
        have hR₂' := coreBusStep_stutter_preserves_kraken_rel img baseAddr (s₂ k) (s₂ (k + 1))
          (env₂ k) (env₂ (k + 1)) (inps₂ k) g₂ g₂' ks₂ hF₂.pipe hF₂'.pipe (hStep₂ k hlt₂)
          (hNoRst₂ k hlt₂) (hDbg₂ k hlt₂) (hFireEq.symm.trans hF0) hDecNoExc₂
          hF₂'.pipe.bareMMode.hadExcZero hF₂'.pipe.bareMMode.excValidsZero hR₂
        exact ⟨g₁', g₂', ks₁, ks₂, kPref, hF₁', hF₂', hExB₁', hRsp0', hPubNext, hR₁', hR₂',
          hev₁K, hev₂K, hObsAll⟩
      · have hKs₁Ne : ks₁.pc ≠ ra64 := hR₁.pcEq ▸ int64_zeroExtend_ne_ct (hBefore₁ k hlt₁)
        have hKs₂Ne : ks₂.pc ≠ ra64 := hR₂.pcEq ▸ int64_zeroExtend_ne_ct (hBefore₂ k hlt₂)
        have hRng₁ : AddrInRange baseAddr img.size (absPc (s₁ k).1) :=
          addrInRange_of_pcInImage_ct (hR₁.pcEq ▸ pcInImage_of_eventually_ct_ne hev₁K hKs₁Ne)
        have hRng₂ : AddrInRange baseAddr img.size (absPc (s₂ k).1) :=
          addrInRange_of_pcInImage_ct (hR₂.pcEq ▸ pcInImage_of_eventually_ct_ne hev₂K hKs₂Ne)
        have hΔ := byteStepDelta_eq_of_eventually_ct hev₁K hev₂K hKs₁Ne
        obtain ⟨mid₁, hSt₁, hCont₁⟩ := step_of_eventually_ct_ne hev₁K hKs₁Ne
        obtain ⟨mid₂, hSt₂, hCont₂⟩ := step_of_eventually_ct_ne hev₂K hKs₂Ne
        obtain ⟨ks₁', hMid₁, hR₁'⟩ := coreBusStep_commit_refines_kraken_byteStep1 img baseAddr
          (s₁ k) (s₁ (k + 1)) (env₁ k) (env₁ (k + 1)) (inps₁ k) g₁ g₁' ks₁
          (fun ms' => mid₁ ⟨ms', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁⟩)
          hM2 hF₁.pipe hF₁'.pipe (hStep₁ k hlt₁) (hNoRst₁ k hlt₁) (hDbg₁ k hlt₁) hF1 hDecNoExc₁
          hF₁'.pipe.bareMMode.hadExcZero hF₁'.pipe.bareMMode.excValidsZero hRng₁ hR₁
          ((byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks₁, kPref⟩ mid₁).mp hSt₁)
        obtain ⟨ks₂', hMid₂, hR₂'⟩ := coreBusStep_commit_refines_kraken_byteStep1 img baseAddr
          (s₂ k) (s₂ (k + 1)) (env₂ k) (env₂ (k + 1)) (inps₂ k) g₂ g₂' ks₂
          (fun ms' => mid₂ ⟨ms', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₂⟩)
          hM2 hF₂.pipe hF₂'.pipe (hStep₂ k hlt₂) (hNoRst₂ k hlt₂) (hDbg₂ k hlt₂)
          (hFireEq.symm.trans hF1) hDecNoExc₂
          hF₂'.pipe.bareMMode.hadExcZero hF₂'.pipe.bareMMode.excValidsZero hRng₂ hR₂
          ((byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks₂, kPref⟩ mid₂).mp hSt₂)
        have hev₂' := hCont₂ _ hMid₂
        rw [← hΔ] at hev₂'
        exact ⟨g₁', g₂', ks₁', ks₂', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁,
          hF₁', hF₂', hExB₁', hRsp0', hPubNext, hR₁', hR₂', hCont₁ _ hMid₁, hev₂', hObsAll⟩
  have hTeq : t₁ = t₂ :=
    Classical.byContradiction fun hne => by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hm : m = t₁ := Nat.min_eq_left (Nat.le_of_lt hlt)
        obtain ⟨_, _, _, _, _, _, _, _, _, hPubM, _, _, _, _, _⟩ := hInv t₁ (by omega)
        exact hBefore₂ t₁ hlt ((absPc_eq_of_corePubStateEq hPubM).symm.trans hat₁)
      · have hm : m = t₂ := Nat.min_eq_right (Nat.le_of_lt hgt)
        obtain ⟨_, _, _, _, _, _, _, _, _, hPubM, _, _, _, _, _⟩ := hInv t₂ (by omega)
        exact hBefore₁ t₂ hgt ((absPc_eq_of_corePubStateEq hPubM).trans hat₂)
  subst hTeq
  have hmEq : m = t₁ := Nat.min_self t₁
  obtain ⟨g₁T, g₂T, ks₁F, ks₂F, kPrefT, hF₁T, hF₂T, _, _, _, hR₁T, hR₂T, hev₁T, hev₂T, hObsT⟩ :=
    hInv t₁ (by omega)
  have hPc₁F : ks₁F.pc = ra64 := by rw [hR₁T.pcEq, hat₁]
  have hPc₂F : ks₂F.pc = ra64 := by rw [hR₂T.pcEq, hat₂]
  have hOut := not_pcInImage_of_raOutside32_ct hRaOut
  have hPost₁ : funcPost pub sec₁ ks₁F :=
    (byte_eventually_ct_sound_at_ra (cfg := .rv32im)
      (P := fun st => funcPost pub sec₁ st.ms ∧ st.leak = pubLeak pub)
      hOut hev₁T (.refl _) hPc₁F).1
  have hPost₂ : funcPost pub sec₂ ks₂F :=
    (byte_eventually_ct_sound_at_ra (cfg := .rv32im)
      (P := fun st => funcPost pub sec₂ st.ms ∧ st.leak = pubLeak pub)
      hOut hev₂T (.refl _) hPc₂F).1
  refine ⟨rfl, fun k hk => ?_, hObsT, coreTimingTrace_eq_of_pointwise hObsT,
    ⟨ks₁F, ks₂F, hPost₁, hPost₂,
     hF₁T.pipe.archReg0Eq ▸ hR₁T.regsEq, hF₁T.pipe.archMem0Eq ▸ hR₁T.memEq, hPc₁F,
     hF₂T.pipe.archReg0Eq ▸ hR₂T.regsEq, hF₂T.pipe.archMem0Eq ▸ hR₂T.memEq, hPc₂F⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hPubK, _, _, _, _, _⟩ := hInv k (by omega)
  exact hPubK

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Bundled live `CoreBusStep` execution record for single-copy `ct.pdf` hardware timing prediction.
-/
structure ValidCoreCtRun {Pub Sec : Type}
    (img : ByteArray) (baseAddr : BitVec 32) (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (sPub0 : Pub → CoreBridge.CoreWithRams) (envPub0 : Pub → Bao1xBusEnvState)
    (pub : Pub) (sec : Sec)
    (s : Nat → CoreBridge.CoreWithRams) (env : Nat → Bao1xBusEnvState)
    (inps : Nat → Core.CpuAclkIn.interp) (t : Nat) : Prop where
  clean0   : Bao1xCleanCoreEntry img baseAddr (s 0) (env 0) (pc0 pub)
  icNoErr0 : ICacheNoTagError (s 0)
  pubEq0   : CorePubStateEq (s 0) (env 0) (sPub0 pub) (envPub0 pub)
  ptwRsp0  : qget((cpuMmu (s 0).1) .ptw.rsp.valid) = 0#1
  stepAll  : ∀ k < t, CoreBusStep (s k) (env k) (inps k) (s (k + 1)) (env (k + 1))
  noRstAll : ∀ k < t, qget((inps k) .rst) = 0#1
  dbgAll   : ∀ k < t, DebugMooreQuiescent qget((inps k) .dbgMoore)
  guardAll : ∀ k < t, ∀ g,
    FullCoreInv img baseAddr (s k) (env k) g → CoreStepGuard img baseAddr (s k) (env k) g
  specSafe : ∀ k < t, SpecExCtSafe img baseAddr (ra pub) (s k)
  regs0    : regsAgree32 (qvecGet (cpuRegFile (s 0).1).2.2.1) (mkInit pub sec).data.regs
  mem0     : memAgrees32 (applyPendingDbusWrites (cpuDbusAxi (s 0).1) (env 0).extMem)
               (mkInit pub sec).data.dmem
  pc0Eq    : (mkInit pub sec).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64)
  beforeRa : ∀ k < t, absPc (s k).1 ≠ ra pub
  atRa     : absPc (s t).1 = ra pub

private theorem corePubStateEq_symm_trans
    {s₁ s₂ s₃ : CoreBridge.CoreWithRams} {e₁ e₂ e₃ : Bao1xBusEnvState}
    (h1 : CorePubStateEq s₁ e₁ s₃ e₃) (h2 : CorePubStateEq s₂ e₂ s₃ e₃) :
    CorePubStateEq s₁ e₁ s₂ e₂ where
  fetchEq := h1.fetchEq.trans h2.fetchEq.symm
  decompEq := h1.decompEq.trans h2.decompEq.symm
  stagesEq :=
    ⟨⟨h1.stagesEq.1.1.trans h2.stagesEq.1.1.symm,
      h1.stagesEq.1.2.1.trans h2.stagesEq.1.2.1.symm,
      h1.stagesEq.1.2.2.1.trans h2.stagesEq.1.2.2.1.symm,
      h1.stagesEq.1.2.2.2.1.trans h2.stagesEq.1.2.2.2.1.symm,
      h1.stagesEq.1.2.2.2.2.trans h2.stagesEq.1.2.2.2.2.symm⟩,
     ⟨h1.stagesEq.2.1.1.trans h2.stagesEq.2.1.1.symm,
      h1.stagesEq.2.1.2.1.trans h2.stagesEq.2.1.2.1.symm,
      h1.stagesEq.2.1.2.2.1.trans h2.stagesEq.2.1.2.2.1.symm,
      h1.stagesEq.2.1.2.2.2.1.trans h2.stagesEq.2.1.2.2.2.1.symm,
      fun hV => by
        have hV3 : (StageRegs.MemStageRec.ofQ (cpuStages s₃.1).2.1).valid = 1#1 :=
          h1.stagesEq.2.1.1.symm.trans hV
        have hV2 : (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).valid = 1#1 :=
          h2.stagesEq.2.1.1.trans hV3
        have a := h1.stagesEq.2.1.2.2.2.2.1 hV
        have b := h2.stagesEq.2.1.2.2.2.2.1 hV2
        exact ⟨a.1.trans b.1.symm,
          fun hB => (a.2 hB).trans (b.2 (b.1.trans (a.1.symm.trans hB))).symm⟩,
      fun hV hM => by
        have hV2 : (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).valid = 1#1 :=
          (h1.stagesEq.2.1.1.trans h2.stagesEq.2.1.1.symm).symm.trans hV
        have hM2 : (StageRegs.MemStageRec.ofQ (cpuStages s₂.1).2.1).ctrl.wb.memEn = 1#1 := by
          have := congrArg (fun c : StageRegs.MemCtrlRec => c.wb.memEn)
            (h1.stagesEq.2.1.2.2.2.1.trans h2.stagesEq.2.1.2.2.2.1.symm)
          exact this.symm.trans hM
        exact (h1.stagesEq.2.1.2.2.2.2.2 hV hM).trans (h2.stagesEq.2.1.2.2.2.2.2 hV2 hM2).symm⟩,
     ⟨h1.stagesEq.2.2.1.1.trans h2.stagesEq.2.2.1.1.symm,
      h1.stagesEq.2.2.1.2.1.trans h2.stagesEq.2.2.1.2.1.symm,
      h1.stagesEq.2.2.1.2.2.1.trans h2.stagesEq.2.2.1.2.2.1.symm,
      h1.stagesEq.2.2.1.2.2.2.1.trans h2.stagesEq.2.2.1.2.2.2.1.symm,
      fun hV hM => by
        have hV2 : (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).valid = 1#1 :=
          (h1.stagesEq.2.2.1.1.trans h2.stagesEq.2.2.1.1.symm).symm.trans hV
        have hM2 : (StageRegs.WbStageRec.ofQ (cpuStages s₂.1).2.2.1).ctrl.memEn = 1#1 := by
          have := congrArg (fun c : StageRegs.WbCtrlRec => c.memEn)
            (h1.stagesEq.2.2.1.2.2.2.1.trans h2.stagesEq.2.2.1.2.2.2.1.symm)
          exact this.symm.trans hM
        exact (h1.stagesEq.2.2.1.2.2.2.2 hV hM).trans (h2.stagesEq.2.2.1.2.2.2.2 hV2 hM2).symm⟩,
     h1.stagesEq.2.2.2.trans h2.stagesEq.2.2.2.symm⟩
  regFileEq :=
    ⟨h1.regFileEq.1.trans h2.regFileEq.1.symm,
     h1.regFileEq.2.1.trans h2.regFileEq.2.1.symm,
     h1.regFileEq.2.2.trans h2.regFileEq.2.2.symm⟩
  mulDivEq :=
    ⟨h1.mulDivEq.1.trans h2.mulDivEq.1.symm, h1.mulDivEq.2.trans h2.mulDivEq.2.symm⟩
  csrTrapEq := h1.csrTrapEq.trans h2.csrTrapEq.symm
  mmuEq :=
    ⟨h1.mmuEq.1.trans h2.mmuEq.1.symm, h1.mmuEq.2.1.trans h2.mmuEq.2.1.symm,
     h1.mmuEq.2.2.1.trans h2.mmuEq.2.2.1.symm, h1.mmuEq.2.2.2.1.trans h2.mmuEq.2.2.2.1.symm,
     h1.mmuEq.2.2.2.2.1.trans h2.mmuEq.2.2.2.2.1.symm,
     h1.mmuEq.2.2.2.2.2.1.trans h2.mmuEq.2.2.2.2.2.1.symm,
     h1.mmuEq.2.2.2.2.2.2.1.trans h2.mmuEq.2.2.2.2.2.2.1.symm,
     h1.mmuEq.2.2.2.2.2.2.2.1.trans h2.mmuEq.2.2.2.2.2.2.2.1.symm,
     h1.mmuEq.2.2.2.2.2.2.2.2.trans h2.mmuEq.2.2.2.2.2.2.2.2.symm⟩
  icacheEq := h1.icacheEq.trans h2.icacheEq.symm
  dcacheEq :=
    ⟨⟨h1.dcacheEq.1.1.trans h2.dcacheEq.1.1.symm,
      h1.dcacheEq.1.2.1.trans h2.dcacheEq.1.2.1.symm,
      h1.dcacheEq.1.2.2.1.trans h2.dcacheEq.1.2.2.1.symm,
      h1.dcacheEq.1.2.2.2.1.trans h2.dcacheEq.1.2.2.2.1.symm,
      h1.dcacheEq.1.2.2.2.2.1.trans h2.dcacheEq.1.2.2.2.2.1.symm,
      h1.dcacheEq.1.2.2.2.2.2.1.trans h2.dcacheEq.1.2.2.2.2.2.1.symm,
      h1.dcacheEq.1.2.2.2.2.2.2.1.trans h2.dcacheEq.1.2.2.2.2.2.2.1.symm,
      h1.dcacheEq.1.2.2.2.2.2.2.2.1.trans h2.dcacheEq.1.2.2.2.2.2.2.2.1.symm,
      h1.dcacheEq.1.2.2.2.2.2.2.2.2.1.trans h2.dcacheEq.1.2.2.2.2.2.2.2.2.1.symm,
      h1.dcacheEq.1.2.2.2.2.2.2.2.2.2.1.trans h2.dcacheEq.1.2.2.2.2.2.2.2.2.2.1.symm,
      h1.dcacheEq.1.2.2.2.2.2.2.2.2.2.2.trans h2.dcacheEq.1.2.2.2.2.2.2.2.2.2.2.symm⟩,
     fun hM hE => by
       have hM2 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).mem.valid = 1#1 :=
         (h1.stagesEq.2.1.1.trans h2.stagesEq.2.1.1.symm).symm.trans hM
       have hE2 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).mem.ctrl.wb.memEn = 1#1 := by
         have := congrArg (fun c : StageRegs.MemCtrlRec => c.wb.memEn)
           (h1.stagesEq.2.1.2.2.2.1.trans h2.stagesEq.2.1.2.2.2.1.symm)
         exact this.symm.trans hE
       exact (h1.dcacheEq.2.1 hM hE).trans (h2.dcacheEq.2.1 hM2 hE2).symm,
     fun hOr => by
       have hOr2 : ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).wb.valid = 1#1 ∧
           (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).wb.ctrl.memEn = 1#1) ∨
           (DataCache.DataCacheStateRec.ofQ (cpuDCache s₂.1)).ctrl.loaderValid = 1#1 := by
         rcases hOr with ⟨hW, hE⟩ | hL
         · left
           refine ⟨(h1.stagesEq.2.2.1.1.trans h2.stagesEq.2.2.1.1.symm).symm.trans hW, ?_⟩
           have := congrArg (fun c : StageRegs.WbCtrlRec => c.memEn)
             (h1.stagesEq.2.2.1.2.2.2.1.trans h2.stagesEq.2.2.1.2.2.2.1.symm)
           exact this.symm.trans hE
         · right
           exact (h1.dcacheEq.1.2.2.2.2.2.2.1.trans
             h2.dcacheEq.1.2.2.2.2.2.2.1.symm).symm.trans hL
       exact (h1.dcacheEq.2.2.1 hOr).trans (h2.dcacheEq.2.2.1 hOr2).symm,
     fun hW hE => by
       have hW2 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).wb.valid = 1#1 :=
         (h1.stagesEq.2.2.1.1.trans h2.stagesEq.2.2.1.1.symm).symm.trans hW
       have hE2 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s₂.1)).wb.ctrl.memEn = 1#1 := by
         have := congrArg (fun c : StageRegs.WbCtrlRec => c.memEn)
           (h1.stagesEq.2.2.1.2.2.2.1.trans h2.stagesEq.2.2.1.2.2.2.1.symm)
         exact this.symm.trans hE
       have a := h1.dcacheEq.2.2.2 hW hE; have b := h2.dcacheEq.2.2.2 hW2 hE2
       exact ⟨a.1.trans b.1.symm, a.2.1.trans b.2.1.symm, a.2.2.1.trans b.2.2.1.symm,
         a.2.2.2.1.trans b.2.2.2.1.symm, a.2.2.2.2.1.trans b.2.2.2.2.1.symm,
         a.2.2.2.2.2.trans b.2.2.2.2.2.symm⟩⟩
  dbusAxiEq :=
    ⟨h1.dbusAxiEq.1.trans h2.dbusAxiEq.1.symm,
     fun h => by
       have h2' := (h1.dbusAxiEq.1.trans h2.dbusAxiEq.1.symm).symm.trans h
       have a := h1.dbusAxiEq.2.1 h; have b := h2.dbusAxiEq.2.1 h2'
       exact ⟨a.1.trans b.1.symm, a.2.1.trans b.2.1.symm, a.2.2.1.trans b.2.2.1.symm,
         a.2.2.2.1.trans b.2.2.2.1.symm, a.2.2.2.2.trans b.2.2.2.2.symm⟩,
     h1.dbusAxiEq.2.2.1.trans h2.dbusAxiEq.2.2.1.symm,
     fun h => by
       have h2' := (h1.dbusAxiEq.2.2.1.trans h2.dbusAxiEq.2.2.1.symm).symm.trans h
       have a := h1.dbusAxiEq.2.2.2.1 h; have b := h2.dbusAxiEq.2.2.2.1 h2'
       exact ⟨a.1.trans b.1.symm, a.2.1.trans b.2.1.symm, a.2.2.1.trans b.2.2.1.symm,
         a.2.2.2.1.trans b.2.2.2.1.symm, a.2.2.2.2.trans b.2.2.2.2.symm⟩,
     h1.dbusAxiEq.2.2.2.2.1.trans h2.dbusAxiEq.2.2.2.2.1.symm,
     h1.dbusAxiEq.2.2.2.2.2.1.trans h2.dbusAxiEq.2.2.2.2.2.1.symm,
     h1.dbusAxiEq.2.2.2.2.2.2.1.trans h2.dbusAxiEq.2.2.2.2.2.2.1.symm,
     h1.dbusAxiEq.2.2.2.2.2.2.2.1.trans h2.dbusAxiEq.2.2.2.2.2.2.2.1.symm,
     h1.dbusAxiEq.2.2.2.2.2.2.2.2.1.trans h2.dbusAxiEq.2.2.2.2.2.2.2.2.1.symm,
     h1.dbusAxiEq.2.2.2.2.2.2.2.2.2.trans h2.dbusAxiEq.2.2.2.2.2.2.2.2.2.symm⟩
  icacheBanksEq := h1.icacheBanksEq.trans h2.icacheBanksEq.symm
  icacheTagsEq := h1.icacheTagsEq.trans h2.icacheTagsEq.symm
  dcacheTagsEq := h1.dcacheTagsEq.trans h2.dcacheTagsEq.symm
  busEnvEq :=
    ⟨h1.busEnvEq.1.trans h2.busEnvEq.1.symm,
     h1.busEnvEq.2.1.trans h2.busEnvEq.2.1.symm,
     fun h => by
       have h2' := (h1.busEnvEq.2.1.trans h2.busEnvEq.2.1.symm).symm.trans h
       have a := h1.busEnvEq.2.2.1 h; have b := h2.busEnvEq.2.2.1 h2'
       exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩,
     h1.busEnvEq.2.2.2.1.trans h2.busEnvEq.2.2.2.1.symm,
     fun h => by
       have h2' := (h1.busEnvEq.2.2.2.1.trans h2.busEnvEq.2.2.2.1.symm).symm.trans h
       have a := h1.busEnvEq.2.2.2.2.1 h; have b := h2.busEnvEq.2.2.2.2.1 h2'
       exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩,
     h1.busEnvEq.2.2.2.2.2.1.trans h2.busEnvEq.2.2.2.2.2.1.symm,
     fun h => by
       have h2' := (h1.busEnvEq.2.2.2.2.2.1.trans h2.busEnvEq.2.2.2.2.2.1.symm).symm.trans h
       have a := h1.busEnvEq.2.2.2.2.2.2.1 h; have b := h2.busEnvEq.2.2.2.2.2.2.1 h2'
       exact ⟨a.1.trans b.1.symm, a.2.1.trans b.2.1.symm, a.2.2.trans b.2.2.symm⟩,
     h1.busEnvEq.2.2.2.2.2.2.2.1.trans h2.busEnvEq.2.2.2.2.2.2.2.1.symm,
     fun h => by
       have h2' := (h1.busEnvEq.2.2.2.2.2.2.2.1.trans h2.busEnvEq.2.2.2.2.2.2.2.1.symm).symm.trans h
       exact (h1.busEnvEq.2.2.2.2.2.2.2.2 h).trans (h2.busEnvEq.2.2.2.2.2.2.2.2 h2').symm⟩

/-- **Single-Copy `ct.pdf` Hardware Timing Predictor + Two-Run Noninterference on `CoreBusStep`
(`bao1xCore_ct_refines_kraken_zkt`):**
Any RV32IM binary certified constant-time under official RISC-V `Zkt` (`CtProfile.zkt`) admits
deterministic public hardware predictors `hwCycles : Pub → Nat` and
`hwObs : Pub → List CoreTimingObs` (depending ONLY on `pub`, public initial state, and public
inputs — NEVER on `sec`!) predicting the exact arrival cycle and exact `coreTimingTrace` on every
valid run, AND certifying two-run hardware timing noninterference (`t₁ = t₂ ∧ trace₁ = trace₂`)
across arbitrary secrets `sec₁, sec₂`. -/
theorem bao1xCore_ct_refines_kraken_zkt
    {Pub Sec : Type}
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (sPub0 : Pub → CoreBridge.CoreWithRams) (envPub0 : Pub → Bao1xBusEnvState)
    (pubInps : Pub → Nat → Core.CpuAclkIn.interp)
    (hCt : ByteIsConstantTimeAt .rv32im .zkt img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : ∀ pub, RaOutside32 baseAddr img.size (ra pub))
    (hRdwAll : ∀ pub sec₁ sec₂ s₁ env₁ t₁ s₂ env₂ t₂,
      ValidCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 pub sec₁ s₁ env₁ (pubInps pub) t₁ →
      ValidCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 pub sec₂ s₂ env₂ (pubInps pub) t₂ →
      ∀ k < min t₁ t₂,
        let out₁ := (cpuAclkStepFn (s₁ k).1 (feedRamsToCpuAclk (s₁ k).2
          (feedCoreBusEnv (env₁ k) (pubInps pub k)))).2
        PublicSramRdwAgree (s₁ (k + 1)).2 (s₂ (k + 1)).2 (CoreBridge.projCmdsFromCoreOut out₁)) :
    ∃ (hwCycles : Pub → Nat) (hwObs : Pub → List CoreTimingObs),
      (∀ pub sec s env t, valid pub sec →
        ValidCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 pub sec s env (pubInps pub) t →
        let out : Nat → VexCoreOut.interp := fun k =>
          (cpuAclkStepFn (s k).1 (feedRamsToCpuAclk (s k).2
            (feedCoreBusEnv (env k) (pubInps pub k)))).2
        t = hwCycles pub ∧
        coreTimingTrace (fun k => (s k).1) out t = hwObs pub ∧
        ∃ ks_f, funcPost pub sec ks_f ∧
          regsAgree32 (qvecGet (cpuRegFile (s t).1).2.2.1) ks_f.data.regs ∧
          memAgrees32 (applyPendingDbusWrites (cpuDbusAxi (s t).1) (env t).extMem)
            ks_f.data.dmem ∧
          ks_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) ∧
      (∀ pub sec₁ sec₂ s₁ env₁ t₁ s₂ env₂ t₂, valid pub sec₁ → valid pub sec₂ →
        ValidCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 pub sec₁ s₁ env₁ (pubInps pub) t₁ →
        ValidCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 pub sec₂ s₂ env₂ (pubInps pub) t₂ →
        let out₁ : Nat → VexCoreOut.interp := fun k =>
          (cpuAclkStepFn (s₁ k).1 (feedRamsToCpuAclk (s₁ k).2
            (feedCoreBusEnv (env₁ k) (pubInps pub k)))).2
        let out₂ : Nat → VexCoreOut.interp := fun k =>
          (cpuAclkStepFn (s₂ k).1 (feedRamsToCpuAclk (s₂ k).2
            (feedCoreBusEnv (env₂ k) (pubInps pub k)))).2
        t₁ = t₂ ∧
        coreTimingTrace (fun k => (s₁ k).1) out₁ t₁ =
          coreTimingTrace (fun k => (s₂ k).1) out₂ t₂) := by
  classical
  let HasRun (pub : Pub) : Prop :=
    ∃ sec s env t, valid pub sec ∧
      ValidCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 pub sec s env (pubInps pub) t
  let hwCycles : Pub → Nat := fun pub =>
    if h : HasRun pub then (Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec h)))) else 0
  let hwObs : Pub → List CoreTimingObs := fun pub =>
    if h : HasRun pub then
      let sec₀ := Classical.choose h
      let h1 := Classical.choose_spec h
      let s₀ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let env₀ := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let t₀ := Classical.choose h3
      let out₀ : Nat → VexCoreOut.interp := fun k =>
        (cpuAclkStepFn (s₀ k).1 (feedRamsToCpuAclk (s₀ k).2
          (feedCoreBusEnv (env₀ k) (pubInps pub k)))).2
      coreTimingTrace (fun k => (s₀ k).1) out₀ t₀
    else []
  have hTwo : ∀ pub sec₁ sec₂ s₁ env₁ t₁ s₂ env₂ t₂, valid pub sec₁ → valid pub sec₂ →
      ValidCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 pub sec₁ s₁ env₁ (pubInps pub) t₁ →
      ValidCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 pub sec₂ s₂ env₂ (pubInps pub) t₂ →
      let out₁ : Nat → VexCoreOut.interp := fun k =>
        (cpuAclkStepFn (s₁ k).1 (feedRamsToCpuAclk (s₁ k).2
          (feedCoreBusEnv (env₁ k) (pubInps pub k)))).2
      let out₂ : Nat → VexCoreOut.interp := fun k =>
        (cpuAclkStepFn (s₂ k).1 (feedRamsToCpuAclk (s₂ k).2
          (feedCoreBusEnv (env₂ k) (pubInps pub k)))).2
      t₁ = t₂ ∧
      coreTimingTrace (fun k => (s₁ k).1) out₁ t₁ =
        coreTimingTrace (fun k => (s₂ k).1) out₂ t₂ ∧
      ∃ ks₁_f, funcPost pub sec₁ ks₁_f ∧
        regsAgree32 (qvecGet (cpuRegFile (s₁ t₁).1).2.2.1) ks₁_f.data.regs ∧
        memAgrees32 (applyPendingDbusWrites (cpuDbusAxi (s₁ t₁).1) (env₁ t₁).extMem)
          ks₁_f.data.dmem ∧
        ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) := by
    intro pub sec₁ sec₂ s₁ env₁ t₁ s₂ env₂ t₂ hv₁ hv₂ r₁ r₂
    have hLock := bao1xCore_ct_lockstep_of_kraken CtProfile.zkt_refines_bao1x img baseAddr pc0 ra
      mkInit valid funcPost hCt pub sec₁ sec₂ hv₁ hv₂ s₁ s₂ env₁ env₂ (pubInps pub) (pubInps pub)
      t₁ t₂ r₁.clean0 r₂.clean0 r₁.icNoErr0 r₂.icNoErr0
      (corePubStateEq_symm_trans r₁.pubEq0 r₂.pubEq0) r₁.ptwRsp0 hM2 (hRaOut pub)
      r₁.stepAll r₂.stepAll r₁.noRstAll r₂.noRstAll r₁.dbgAll r₂.dbgAll
      (fun _ _ => ⟨rfl, rfl, rfl⟩) (hRdwAll pub sec₁ sec₂ s₁ env₁ t₁ s₂ env₂ t₂ r₁ r₂)
      r₁.guardAll r₂.guardAll
      (fun k hk => specExLeakAgree_of_ctSafe
        (r₁.specSafe k (Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _))))
      r₁.regs0 r₁.mem0 r₁.pc0Eq r₂.regs0 r₂.mem0 r₂.pc0Eq
      r₁.beforeRa r₁.atRa r₂.beforeRa r₂.atRa
    rcases hLock with ⟨htEq, _, _, hTrEq, ks₁_f, _, hP1, _, hRg1, hMm1, hPc1, _, _, _⟩
    exact ⟨htEq, hTrEq, ks₁_f, hP1, hRg1, hMm1, hPc1⟩
  refine ⟨hwCycles, hwObs, fun pub sec s env t hv hr => ?_,
    fun pub sec₁ sec₂ s₁ env₁ t₁ s₂ env₂ t₂ hv₁ hv₂ r₁ r₂ =>
      let h := hTwo pub sec₁ sec₂ s₁ env₁ t₁ s₂ env₂ t₂ hv₁ hv₂ r₁ r₂
      ⟨h.1, h.2.1⟩⟩
  have hEx : HasRun pub := ⟨sec, s, env, t, hv, hr⟩
  dsimp only [hwCycles, hwObs]
  simp only [hEx, ↓reduceDIte]
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec hEx)))
  exact hTwo pub sec _ s env t _ _ _ hv hSpec.1 hr hSpec.2

/-! ## 5. 3-Clock-Domain `VexCoreBusStep` (`4,625` FF) CT Refinement & Joint-Induction Driver -/

/-- **3-Clock-Domain `VexCoreBusStep` Constant-Time Lockstep
(`bao1xVexCore_ct_lockstep_of_kraken`):**
Lifts `bao1xCore_ct_lockstep_of_kraken` to `Core.qVexRiscvCore ⊗ CacheRams16` under `DebugAclkIdle`
and `DebugMoorePubEq`. -/
theorem bao1xVexCore_ct_lockstep_of_kraken
    {Pub Sec : Type} {prof : CtProfile} (hRef : prof.Refines .bao1x)
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (hCt : ByteIsConstantTimeAt .rv32im prof img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (pub : Pub) (sec₁ sec₂ : Sec) (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (vs₁ vs₂ : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₁ env₂ : Nat → Bao1xBusEnvState)
    (inps₁ inps₂ : Nat → Core.VexCoreIn.interp)
    (t₁ t₂ : Nat)
    (hClean₁ : Bao1xCleanVexEntry img baseAddr (vs₁ 0) (env₁ 0) (pc0 pub))
    (hClean₂ : Bao1xCleanVexEntry img baseAddr (vs₂ 0) (env₂ 0) (pc0 pub))
    (hIcNoErr₁ : ICacheNoTagError (qget((vs₁ 0).1 .cpuAclk), (vs₁ 0).2))
    (hIcNoErr₂ : ICacheNoTagError (qget((vs₂ 0).1 .cpuAclk), (vs₂ 0).2))
    (hPub0 : CorePubStateEq (qget((vs₁ 0).1 .cpuAclk), (vs₁ 0).2) (env₁ 0)
                            (qget((vs₂ 0).1 .cpuAclk), (vs₂ 0).2) (env₂ 0))
    (hDbgPub0 : DebugMoorePubEq qget((vs₁ 0).1 .debugAclk) qget((vs₂ 0).1 .debugAclk))
    (hPtwRsp0 : qget((cpuMmu qget((vs₁ 0).1 .cpuAclk)) .ptw.rsp.valid) = 0#1)
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size (ra pub))
    (hStep₁ : ∀ k < t₁, VexCoreBusStep (vs₁ k) (env₁ k) (inps₁ k) (vs₁ (k + 1)) (env₁ (k + 1)))
    (hStep₂ : ∀ k < t₂, VexCoreBusStep (vs₂ k) (env₂ k) (inps₂ k) (vs₂ (k + 1)) (env₂ (k + 1)))
    (hTick₁ : ∀ k < t₁, qget((inps₁ k) .ticks.tickAclkPos) = 1#1)
    (hTick₂ : ∀ k < t₂, qget((inps₂ k) .ticks.tickAclkPos) = 1#1)
    (hNoRst₁ : ∀ k < t₁, qget((inps₁ k) .rst) = 0#1)
    (hNoRst₂ : ∀ k < t₂, qget((inps₂ k) .rst) = 0#1)
    (hFcc₁ : ∀ k < t₁,
      qget((vs₁ k).1 .jtagTckPos.flowCcSrc.target) =
        qget((vs₁ k).1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hFcc₂ : ∀ k < t₂,
      qget((vs₂ k).1 .jtagTckPos.flowCcSrc.target) =
        qget((vs₂ k).1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hNoEb₁ : ∀ k < t₁,
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₁ k).1 .debugAclk)
      let effIn := feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k))
      let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := effIn
      qget((Core.combEval Core.stepCpuAclk
        (qget((vs₁ k).1 .cpuAclk),
          (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₁ k).1 .jtagTckNeg.tdoReg), ())))
        .dbgTap.pipe.execEbreak) = 0#1)
    (hNoEb₂ : ∀ k < t₂,
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₂ k).1 .debugAclk)
      let effIn := feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k))
      let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := effIn
      qget((Core.combEval Core.stepCpuAclk
        (qget((vs₂ k).1 .cpuAclk),
          (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₂ k).1 .jtagTckNeg.tdoReg), ())))
        .dbgTap.pipe.execEbreak) = 0#1)
    (hPubIn : ∀ k < min t₁ t₂,
      qget((inps₁ k) .debugReset) = qget((inps₂ k) .debugReset) ∧
      qget((inps₁ k) .externalResetVector) = qget((inps₂ k) .externalResetVector) ∧
      qget((inps₁ k) .extIrq) = qget((inps₂ k) .extIrq))
    (hRdw : ∀ k < min t₁ t₂,
      let out₁ := (Core.qVexRiscvCore.stepFn (vs₁ k).1
        (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2
      PublicSramRdwAgree (vs₁ (k + 1)).2 (vs₂ (k + 1)).2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hGuard₁ : ∀ k < t₁, ∀ g,
      FullCoreInv img baseAddr (qget((vs₁ k).1 .cpuAclk), (vs₁ k).2) (env₁ k) g →
      CoreStepGuard img baseAddr (qget((vs₁ k).1 .cpuAclk), (vs₁ k).2) (env₁ k) g)
    (hGuard₂ : ∀ k < t₂, ∀ g,
      FullCoreInv img baseAddr (qget((vs₂ k).1 .cpuAclk), (vs₂ k).2) (env₂ k) g →
      CoreStepGuard img baseAddr (qget((vs₂ k).1 .cpuAclk), (vs₂ k).2) (env₂ k) g)
    (hSpecEx : ∀ k < min t₁ t₂,
      SpecExLeakAgree img baseAddr (ra pub)
        (qget((vs₁ k).1 .cpuAclk), (vs₁ k).2) (qget((vs₂ k).1 .cpuAclk), (vs₂ k).2))
    (hRegs₁ : regsAgree32 (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1)
      (mkInit pub sec₁).data.regs)
    (hMem₁ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ 0).1 .cpuAclk)) (env₁ 0).extMem)
      (mkInit pub sec₁).data.dmem)
    (hPc₁ : (mkInit pub sec₁).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hRegs₂ : regsAgree32 (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1)
      (mkInit pub sec₂).data.regs)
    (hMem₂ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₂ 0).1 .cpuAclk)) (env₂ 0).extMem)
      (mkInit pub sec₂).data.dmem)
    (hPc₂ : (mkInit pub sec₂).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hBefore₁ : ∀ k < t₁, absPc qget((vs₁ k).1 .cpuAclk) ≠ ra pub)
    (hat₁ : absPc qget((vs₁ t₁).1 .cpuAclk) = ra pub)
    (hBefore₂ : ∀ k < t₂, absPc qget((vs₂ k).1 .cpuAclk) ≠ ra pub)
    (hat₂ : absPc qget((vs₂ t₂).1 .cpuAclk) = ra pub) :
    let out₁ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₁ k).1
        (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2
    let out₂ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₂ k).1
        (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))).2
    t₁ = t₂ ∧
    DebugAclkIdle qget((vs₁ t₁).1 .debugAclk) ∧ DebugAclkIdle qget((vs₂ t₂).1 .debugAclk) ∧
    (∀ k ≤ t₁, CorePubStateEq (qget((vs₁ k).1 .cpuAclk), (vs₁ k).2) (env₁ k)
                              (qget((vs₂ k).1 .cpuAclk), (vs₂ k).2) (env₂ k)) ∧
    coreTimingTrace (fun k => qget((vs₁ k).1 .cpuAclk)) out₁ t₁ =
      coreTimingTrace (fun k => qget((vs₂ k).1 .cpuAclk)) out₂ t₂ ∧
    (∃ ks₁_f ks₂_f,
      funcPost pub sec₁ ks₁_f ∧ funcPost pub sec₂ ks₂_f ∧
      regsAgree32 (qvecGet (cpuRegFile qget((vs₁ t₁).1 .cpuAclk)).2.2.1) ks₁_f.data.regs ∧
      memAgrees32 (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ t₁).1 .cpuAclk)) (env₁ t₁).extMem)
        ks₁_f.data.dmem ∧
      ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧
      regsAgree32 (qvecGet (cpuRegFile qget((vs₂ t₂).1 .cpuAclk)).2.2.1) ks₂_f.data.regs ∧
      memAgrees32 (applyPendingDbusWrites (cpuDbusAxi qget((vs₂ t₂).1 .cpuAclk)) (env₂ t₂).extMem)
        ks₂_f.data.dmem ∧
      ks₂_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) := by
  let s₁ : Nat → CoreBridge.CoreWithRams := fun k => (qget((vs₁ k).1 .cpuAclk), (vs₁ k).2)
  let s₂ : Nat → CoreBridge.CoreWithRams := fun k => (qget((vs₂ k).1 .cpuAclk), (vs₂ k).2)
  let cpuInps₁ : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₁ k).1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := inps₁ k
    (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₁ k).1 .jtagTckNeg.tdoReg), ())
  let cpuInps₂ : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₂ k).1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := inps₂ k
    (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₂ k).1 .jtagTckNeg.tdoReg), ())
  have hIdle₁ : ∀ k ≤ t₁, DebugAclkIdle qget((vs₁ k).1 .debugAclk) := by
    intro k; induction k with
    | zero => intro _; exact hClean₁.debugIdle
    | succ k ih =>
      intro hle; have hlt := Nat.lt_of_succ_le hle
      exact (vexCoreBusStep_to_coreBusStep_of_debugIdle (vs₁ k) (vs₁ (k + 1)) (env₁ k)
        (env₁ (k + 1)) (inps₁ k) (ih (Nat.le_of_lt hlt)) (hTick₁ k hlt) (hFcc₁ k hlt)
        (hNoEb₁ k hlt) (hStep₁ k hlt)).1
  have hIdle₂ : ∀ k ≤ t₂, DebugAclkIdle qget((vs₂ k).1 .debugAclk) := by
    intro k; induction k with
    | zero => intro _; exact hClean₂.debugIdle
    | succ k ih =>
      intro hle; have hlt := Nat.lt_of_succ_le hle
      exact (vexCoreBusStep_to_coreBusStep_of_debugIdle (vs₂ k) (vs₂ (k + 1)) (env₂ k)
        (env₂ (k + 1)) (inps₂ k) (ih (Nat.le_of_lt hlt)) (hTick₂ k hlt) (hFcc₂ k hlt)
        (hNoEb₂ k hlt) (hStep₂ k hlt)).1
  have hDbgPubAll : ∀ k ≤ min t₁ t₂,
      DebugMoorePubEq qget((vs₁ k).1 .debugAclk) qget((vs₂ k).1 .debugAclk) := by
    intro k; induction k with
    | zero => intro _; exact hDbgPub0
    | succ k ih =>
      intro hle; have hlt := Nat.lt_of_succ_le hle
      have hlt₁ := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
      have hlt₂ := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
      have hEq₁ := qVexRiscvCore_stepFn_eq (vs₁ k).1
        (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))
      have hEq₂ := qVexRiscvCore_stepFn_eq (vs₂ k).1
        (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))
      have hSt₁ : (vs₁ (k + 1)).1 = _ := (hStep₁ k hlt₁).1.1
      have hSt₂ : (vs₂ (k + 1)).1 = _ := (hStep₂ k hlt₂).1.1
      let cOut₁ := Core.combEval Core.stepCpuAclk
        ((s₁ k).1, feedRamsToCpuAclk (s₁ k).2 (feedCoreBusEnv (env₁ k) (cpuInps₁ k)))
      let cOut₂ := Core.combEval Core.stepCpuAclk
        ((s₂ k).1, feedRamsToCpuAclk (s₂ k).2 (feedCoreBusEnv (env₂ k) (cpuInps₂ k)))
      let i₁ : Debug.DebugAclkIn.interp :=
        (qget((inps₁ k) .rst), qget((inps₁ k) .debugReset), qget((vs₁ k).1 .jtagTckPos.flowCcSrc),
         cOut₁.2.2.1, cOut₁.2.2.2.1, cOut₁.2.2.2.2.1, ())
      let i₂ : Debug.DebugAclkIn.interp :=
        (qget((inps₂ k) .rst), qget((inps₂ k) .debugReset), qget((vs₂ k).1 .jtagTckPos.flowCcSrc),
         cOut₂.2.2.1, cOut₂.2.2.2.1, cOut₂.2.2.2.2.1, ())
      have hD₁Eq : qget((vs₁ (k + 1)).1 .debugAclk) =
          (Debug.stepDebugAclk.eval (qget((vs₁ k).1 .debugAclk), i₁)).1 := by
        rw [hSt₁, hEq₁]
        change (if (qget((inps₁ k) .ticks.tickAclkPos) != 0#1) = true then _ else _) = _
        rw [hTick₁ k hlt₁]; rfl
      have hD₂Eq : qget((vs₂ (k + 1)).1 .debugAclk) =
          (Debug.stepDebugAclk.eval (qget((vs₂ k).1 .debugAclk), i₂)).1 := by
        rw [hSt₂, hEq₂]
        change (if (qget((inps₂ k) .ticks.tickAclkPos) != 0#1) = true then _ else _) = _
        rw [hTick₂ k hlt₂]; rfl
      rw [hD₁Eq, hD₂Eq]
      exact stepDebugAclk_preserves_debugMoorePubEq
        (hIdle₁ k (Nat.le_of_lt hlt₁)) (hIdle₂ k (Nat.le_of_lt hlt₂)) (ih (Nat.le_of_lt hlt))
        ((hNoRst₁ k hlt₁).trans (hNoRst₂ k hlt₂).symm) (hPubIn k hlt).1
        (hFcc₁ k hlt₁) (hFcc₂ k hlt₂)
  have hDec₁ : ∀ k < t₁, DebugMooreQuiescent qget((cpuInps₁ k) .dbgMoore) ∧
      CoreBusStep (s₁ k) (env₁ k) (cpuInps₁ k) (s₁ (k + 1)) (env₁ (k + 1)) := fun k hlt =>
    let h := vexCoreBusStep_to_coreBusStep_of_debugIdle (vs₁ k) (vs₁ (k + 1)) (env₁ k)
      (env₁ (k + 1)) (inps₁ k) (hIdle₁ k (Nat.le_of_lt hlt)) (hTick₁ k hlt) (hFcc₁ k hlt)
      (hNoEb₁ k hlt) (hStep₁ k hlt)
    ⟨h.2.1, h.2.2⟩
  have hDec₂ : ∀ k < t₂, DebugMooreQuiescent qget((cpuInps₂ k) .dbgMoore) ∧
      CoreBusStep (s₂ k) (env₂ k) (cpuInps₂ k) (s₂ (k + 1)) (env₂ (k + 1)) := fun k hlt =>
    let h := vexCoreBusStep_to_coreBusStep_of_debugIdle (vs₂ k) (vs₂ (k + 1)) (env₂ k)
      (env₂ (k + 1)) (inps₂ k) (hIdle₂ k (Nat.le_of_lt hlt)) (hTick₂ k hlt) (hFcc₂ k hlt)
      (hNoEb₂ k hlt) (hStep₂ k hlt)
    ⟨h.2.1, h.2.2⟩
  have hOutEq₁ : ∀ k < t₁,
      (Core.qVexRiscvCore.stepFn (vs₁ k).1
        (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2 =
      (cpuAclkStepFn (s₁ k).1 (feedRamsToCpuAclk (s₁ k).2
        (feedCoreBusEnv (env₁ k) (cpuInps₁ k)))).2 := fun k hlt =>
    (CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu (vs₁ k).1
      (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))
      (hIdle₁ k (Nat.le_of_lt hlt)) (hTick₁ k hlt) (hFcc₁ k hlt) (hNoEb₁ k hlt)).2.2.1
  have hOutEq₂ : ∀ k < t₂,
      (Core.qVexRiscvCore.stepFn (vs₂ k).1
        (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))).2 =
      (cpuAclkStepFn (s₂ k).1 (feedRamsToCpuAclk (s₂ k).2
        (feedCoreBusEnv (env₂ k) (cpuInps₂ k)))).2 := fun k hlt =>
    (CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu (vs₂ k).1
      (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))
      (hIdle₂ k (Nat.le_of_lt hlt)) (hTick₂ k hlt) (hFcc₂ k hlt) (hNoEb₂ k hlt)).2.2.1
  have hCore := bao1xCore_ct_lockstep_of_kraken hRef img baseAddr pc0 ra mkInit valid funcPost hCt
    pub sec₁ sec₂ hv₁ hv₂ s₁ s₂ env₁ env₂ cpuInps₁ cpuInps₂ t₁ t₂
    hClean₁.coreClean hClean₂.coreClean hIcNoErr₁ hIcNoErr₂ hPub0 hPtwRsp0 hM2 hRaOut
    (fun k hlt => (hDec₁ k hlt).2) (fun k hlt => (hDec₂ k hlt).2)
    hNoRst₁ hNoRst₂ (fun k hlt => (hDec₁ k hlt).1) (fun k hlt => (hDec₂ k hlt).1)
    (fun k hlt => ⟨(hPubIn k hlt).2.1, (hPubIn k hlt).2.2,
      debugAclkMooreOut_eq_of_pubEq
        (hIdle₁ k (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _))))
        (hIdle₂ k (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _))))
        (hDbgPubAll k (Nat.le_of_lt hlt))⟩)
    (fun k hlt => by
      rw [← hOutEq₁ k (Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _))]; exact hRdw k hlt)
    hGuard₁ hGuard₂ hSpecEx hRegs₁ hMem₁ hPc₁ hRegs₂ hMem₂ hPc₂ hBefore₁ hat₁ hBefore₂ hat₂
  rcases hCore with ⟨htEq, hPubAll, hObsAll, _, hFin⟩
  refine ⟨htEq, hIdle₁ t₁ (Nat.le_refl _), hIdle₂ t₂ (Nat.le_refl _), hPubAll, ?_, hFin⟩
  subst htEq
  exact coreTimingTrace_eq_of_pointwise fun k hk => by
    rw [hOutEq₁ k hk, hOutEq₂ k hk]; exact hObsAll k hk

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Bundled live 3-clock-domain `VexCoreBusStep` execution record for single-copy `ct.pdf`
hardware timing prediction. -/
structure ValidVexCoreCtRun {Pub Sec : Type}
    (img : ByteArray) (baseAddr : BitVec 32) (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (sPub0 : Pub → CoreBridge.CoreWithRams) (envPub0 : Pub → Bao1xBusEnvState)
    (dbgPub0 : Pub → Debug.DebugAclkState.interp)
    (pub : Pub) (sec : Sec)
    (vs : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env : Nat → Bao1xBusEnvState)
    (inps : Nat → Core.VexCoreIn.interp) (t : Nat) : Prop where
  clean0   : Bao1xCleanVexEntry img baseAddr (vs 0) (env 0) (pc0 pub)
  icNoErr0 : ICacheNoTagError (qget((vs 0).1 .cpuAclk), (vs 0).2)
  pubEq0   : CorePubStateEq (qget((vs 0).1 .cpuAclk), (vs 0).2) (env 0) (sPub0 pub) (envPub0 pub)
  dbgPub0  : DebugMoorePubEq qget((vs 0).1 .debugAclk) (dbgPub0 pub)
  ptwRsp0  : qget((cpuMmu qget((vs 0).1 .cpuAclk)) .ptw.rsp.valid) = 0#1
  stepAll  : ∀ k < t, VexCoreBusStep (vs k) (env k) (inps k) (vs (k + 1)) (env (k + 1))
  tickAll  : ∀ k < t, qget((inps k) .ticks.tickAclkPos) = 1#1
  noRstAll : ∀ k < t, qget((inps k) .rst) = 0#1
  fccAll   : ∀ k < t,
    qget((vs k).1 .jtagTckPos.flowCcSrc.target) =
      qget((vs k).1 .debugAclk.jtagAclk.flowCcDst.buf0)
  noEbAll  : ∀ k < t,
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs k).1 .debugAclk)
    let effIn := feedRamsToVexCore (vs k).2 (feedVexCoreBusEnv (env k) (inps k))
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := effIn
    qget((Core.combEval Core.stepCpuAclk
      (qget((vs k).1 .cpuAclk),
        (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs k).1 .jtagTckNeg.tdoReg), ())))
      .dbgTap.pipe.execEbreak) = 0#1
  guardAll : ∀ k < t, ∀ g,
    FullCoreInv img baseAddr (qget((vs k).1 .cpuAclk), (vs k).2) (env k) g →
    CoreStepGuard img baseAddr (qget((vs k).1 .cpuAclk), (vs k).2) (env k) g
  specSafe : ∀ k < t, SpecExCtSafe img baseAddr (ra pub) (qget((vs k).1 .cpuAclk), (vs k).2)
  regs0    : regsAgree32 (qvecGet (cpuRegFile qget((vs 0).1 .cpuAclk)).2.2.1)
               (mkInit pub sec).data.regs
  mem0     : memAgrees32
               (applyPendingDbusWrites (cpuDbusAxi qget((vs 0).1 .cpuAclk)) (env 0).extMem)
               (mkInit pub sec).data.dmem
  pc0Eq    : (mkInit pub sec).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64)
  beforeRa : ∀ k < t, absPc qget((vs k).1 .cpuAclk) ≠ ra pub
  atRa     : absPc qget((vs t).1 .cpuAclk) = ra pub

private theorem debugMoorePubEq_symm_trans
    {d₁ d₂ d₃ : Debug.DebugAclkState.interp}
    (h1 : DebugMoorePubEq d₁ d₃) (h2 : DebugMoorePubEq d₂ d₃) :
    DebugMoorePubEq d₁ d₂ :=
  ⟨h1.1.trans h2.1.symm, h1.2.1, h2.2.1, h1.2.2.2.1.trans h2.2.2.2.1.symm,
   h1.2.2.2.2.1.trans h2.2.2.2.2.1.symm, h1.2.2.2.2.2.trans h2.2.2.2.2.2.symm⟩

/-- **Single-Copy `ct.pdf` Hardware Timing Predictor + Two-Run Noninterference on 3-Clock-Domain
`VexCoreBusStep` (`bao1xVexCore_ct_refines_kraken_zkt`):**
Lifts `bao1xCore_ct_refines_kraken_zkt` to the live `4,625`-FF `Core.qVexRiscvCore` core. -/
theorem bao1xVexCore_ct_refines_kraken_zkt
    {Pub Sec : Type}
    (img : ByteArray) (baseAddr : BitVec 32)
    (pc0 ra : Pub → BitVec 32)
    (mkInit : Pub → Sec → MachineState 32)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState 32 → Prop)
    (sPub0 : Pub → CoreBridge.CoreWithRams) (envPub0 : Pub → Bao1xBusEnvState)
    (dbgPub0 : Pub → Debug.DebugAclkState.interp)
    (pubInps : Pub → Nat → Core.VexCoreIn.interp)
    (hCt : ByteIsConstantTimeAt .rv32im .zkt img baseAddr
      (fun pub => Int64.ofBitVec ((ra pub).zeroExtend 64)) mkInit valid funcPost)
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : ∀ pub, RaOutside32 baseAddr img.size (ra pub))
    (hRdwAll : ∀ pub sec₁ sec₂ vs₁ env₁ t₁ vs₂ env₂ t₂,
      ValidVexCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 dbgPub0
        pub sec₁ vs₁ env₁ (pubInps pub) t₁ →
      ValidVexCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 dbgPub0
        pub sec₂ vs₂ env₂ (pubInps pub) t₂ →
      ∀ k < min t₁ t₂,
        let out₁ := (Core.qVexRiscvCore.stepFn (vs₁ k).1
          (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (pubInps pub k)))).2
        PublicSramRdwAgree (vs₁ (k + 1)).2 (vs₂ (k + 1)).2 (CoreBridge.projCmdsFromCoreOut out₁)) :
    ∃ (hwCycles : Pub → Nat) (hwObs : Pub → List CoreTimingObs),
      (∀ pub sec vs env t, valid pub sec →
        ValidVexCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 dbgPub0
          pub sec vs env (pubInps pub) t →
        let out : Nat → VexCoreOut.interp := fun k =>
          (Core.qVexRiscvCore.stepFn (vs k).1
            (feedRamsToVexCore (vs k).2 (feedVexCoreBusEnv (env k) (pubInps pub k)))).2
        t = hwCycles pub ∧
        DebugAclkIdle qget((vs t).1 .debugAclk) ∧
        coreTimingTrace (fun k => qget((vs k).1 .cpuAclk)) out t = hwObs pub ∧
        ∃ ks_f, funcPost pub sec ks_f ∧
          regsAgree32 (qvecGet (cpuRegFile qget((vs t).1 .cpuAclk)).2.2.1) ks_f.data.regs ∧
          memAgrees32
            (applyPendingDbusWrites (cpuDbusAxi qget((vs t).1 .cpuAclk)) (env t).extMem)
            ks_f.data.dmem ∧
          ks_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) ∧
      (∀ pub sec₁ sec₂ vs₁ env₁ t₁ vs₂ env₂ t₂, valid pub sec₁ → valid pub sec₂ →
        ValidVexCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 dbgPub0
          pub sec₁ vs₁ env₁ (pubInps pub) t₁ →
        ValidVexCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 dbgPub0
          pub sec₂ vs₂ env₂ (pubInps pub) t₂ →
        let out₁ : Nat → VexCoreOut.interp := fun k =>
          (Core.qVexRiscvCore.stepFn (vs₁ k).1
            (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (pubInps pub k)))).2
        let out₂ : Nat → VexCoreOut.interp := fun k =>
          (Core.qVexRiscvCore.stepFn (vs₂ k).1
            (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (pubInps pub k)))).2
        t₁ = t₂ ∧
        coreTimingTrace (fun k => qget((vs₁ k).1 .cpuAclk)) out₁ t₁ =
          coreTimingTrace (fun k => qget((vs₂ k).1 .cpuAclk)) out₂ t₂) := by
  classical
  let HasRun (pub : Pub) : Prop :=
    ∃ sec vs env t, valid pub sec ∧
      ValidVexCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 dbgPub0
        pub sec vs env (pubInps pub) t
  let hwCycles : Pub → Nat := fun pub =>
    if h : HasRun pub then (Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec h)))) else 0
  let hwObs : Pub → List CoreTimingObs := fun pub =>
    if h : HasRun pub then
      let sec₀ := Classical.choose h
      let h1 := Classical.choose_spec h
      let vs₀ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let env₀ := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let t₀ := Classical.choose h3
      let out₀ : Nat → VexCoreOut.interp := fun k =>
        (Core.qVexRiscvCore.stepFn (vs₀ k).1
          (feedRamsToVexCore (vs₀ k).2 (feedVexCoreBusEnv (env₀ k) (pubInps pub k)))).2
      coreTimingTrace (fun k => qget((vs₀ k).1 .cpuAclk)) out₀ t₀
    else []
  have hTwo : ∀ pub sec₁ sec₂ vs₁ env₁ t₁ vs₂ env₂ t₂, valid pub sec₁ → valid pub sec₂ →
      ValidVexCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 dbgPub0
        pub sec₁ vs₁ env₁ (pubInps pub) t₁ →
      ValidVexCoreCtRun img baseAddr pc0 ra mkInit sPub0 envPub0 dbgPub0
        pub sec₂ vs₂ env₂ (pubInps pub) t₂ →
      let out₁ : Nat → VexCoreOut.interp := fun k =>
        (Core.qVexRiscvCore.stepFn (vs₁ k).1
          (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (pubInps pub k)))).2
      let out₂ : Nat → VexCoreOut.interp := fun k =>
        (Core.qVexRiscvCore.stepFn (vs₂ k).1
          (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (pubInps pub k)))).2
      t₁ = t₂ ∧
      DebugAclkIdle qget((vs₁ t₁).1 .debugAclk) ∧
      coreTimingTrace (fun k => qget((vs₁ k).1 .cpuAclk)) out₁ t₁ =
        coreTimingTrace (fun k => qget((vs₂ k).1 .cpuAclk)) out₂ t₂ ∧
      ∃ ks₁_f, funcPost pub sec₁ ks₁_f ∧
        regsAgree32 (qvecGet (cpuRegFile qget((vs₁ t₁).1 .cpuAclk)).2.2.1) ks₁_f.data.regs ∧
        memAgrees32 (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ t₁).1 .cpuAclk)) (env₁ t₁).extMem)
          ks₁_f.data.dmem ∧
        ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) := by
    intro pub sec₁ sec₂ vs₁ env₁ t₁ vs₂ env₂ t₂ hv₁ hv₂ r₁ r₂
    have hLock := bao1xVexCore_ct_lockstep_of_kraken CtProfile.zkt_refines_bao1x img baseAddr pc0 ra
      mkInit valid funcPost hCt pub sec₁ sec₂ hv₁ hv₂ vs₁ vs₂ env₁ env₂ (pubInps pub) (pubInps pub)
      t₁ t₂ r₁.clean0 r₂.clean0 r₁.icNoErr0 r₂.icNoErr0
      (corePubStateEq_symm_trans r₁.pubEq0 r₂.pubEq0)
      (debugMoorePubEq_symm_trans r₁.dbgPub0 r₂.dbgPub0) r₁.ptwRsp0 hM2 (hRaOut pub)
      r₁.stepAll r₂.stepAll r₁.tickAll r₂.tickAll r₁.noRstAll r₂.noRstAll
      r₁.fccAll r₂.fccAll r₁.noEbAll r₂.noEbAll (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (hRdwAll pub sec₁ sec₂ vs₁ env₁ t₁ vs₂ env₂ t₂ r₁ r₂)
      r₁.guardAll r₂.guardAll
      (fun k hk => specExLeakAgree_of_ctSafe
        (r₁.specSafe k (Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _))))
      r₁.regs0 r₁.mem0 r₁.pc0Eq r₂.regs0 r₂.mem0 r₂.pc0Eq
      r₁.beforeRa r₁.atRa r₂.beforeRa r₂.atRa
    rcases hLock with ⟨htEq, hIdle₁, _, _, hTrEq, ks₁_f, _, hP1, _, hRg1, hMm1, hPc1, _, _, _⟩
    exact ⟨htEq, hIdle₁, hTrEq, ks₁_f, hP1, hRg1, hMm1, hPc1⟩
  refine ⟨hwCycles, hwObs, fun pub sec vs env t hv hr => ?_,
    fun pub sec₁ sec₂ vs₁ env₁ t₁ vs₂ env₂ t₂ hv₁ hv₂ r₁ r₂ =>
      let h := hTwo pub sec₁ sec₂ vs₁ env₁ t₁ vs₂ env₂ t₂ hv₁ hv₂ r₁ r₂
      ⟨h.1, h.2.2.1⟩⟩
  have hEx : HasRun pub := ⟨sec, vs, env, t, hv, hr⟩
  dsimp only [hwCycles, hwObs]
  simp only [hEx, ↓reduceDIte]
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec hEx)))
  exact hTwo pub sec _ vs env t _ _ _ hv hSpec.1 hr hSpec.2

/-- **Joint-Induction 3-Clock-Domain `VexCoreBusStep` Constant-Time Lockstep Driver
(`bao1xVexCore_ct_joint_lockstep`):**
Parameterized by `Bao1xProgGuardPolicy` from `Bao1xEndToEndCore.lean` — eliminates ALL
`CoreStepGuard`, ALL `PipeGhost`, and ALL `hNoEbreakAll` hypotheses for CT-3! -/
theorem bao1xVexCore_ct_joint_lockstep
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
    (vs₁ vs₂ : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₁ env₂ : Nat → Bao1xBusEnvState)
    (inps₁ inps₂ : Nat → Core.VexCoreIn.interp)
    (t₁ t₂ : Nat)
    (hClean₁ : Bao1xCleanVexEntry (img ++ nopPad16) baseAddr (vs₁ 0) (env₁ 0) (pc0 pub))
    (hClean₂ : Bao1xCleanVexEntry (img ++ nopPad16) baseAddr (vs₂ 0) (env₂ 0) (pc0 pub))
    (hInc₁ : (Fetch.FetchStateRec.ofQ (cpuFetch qget((vs₁ 0).1 .cpuAclk))).inc = 0#1)
    (hInc₂ : (Fetch.FetchStateRec.ofQ (cpuFetch qget((vs₂ 0).1 .cpuAclk))).inc = 0#1)
    (hIcNoErr₁ : ICacheNoTagError (qget((vs₁ 0).1 .cpuAclk), (vs₁ 0).2))
    (hIcNoErr₂ : ICacheNoTagError (qget((vs₂ 0).1 .cpuAclk), (vs₂ 0).2))
    (hPub0 : CorePubStateEq (qget((vs₁ 0).1 .cpuAclk), (vs₁ 0).2) (env₁ 0)
                            (qget((vs₂ 0).1 .cpuAclk), (vs₂ 0).2) (env₂ 0))
    (hDbgPub0 : DebugMoorePubEq qget((vs₁ 0).1 .debugAclk) qget((vs₂ 0).1 .debugAclk))
    (hPtwRsp0 : qget((cpuMmu qget((vs₁ 0).1 .cpuAclk)) .ptw.rsp.valid) = 0#1)
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size (ra pub))
    (hStep₁ : ∀ k < t₁, VexCoreBusStep (vs₁ k) (env₁ k) (inps₁ k) (vs₁ (k + 1)) (env₁ (k + 1)))
    (hStep₂ : ∀ k < t₂, VexCoreBusStep (vs₂ k) (env₂ k) (inps₂ k) (vs₂ (k + 1)) (env₂ (k + 1)))
    (hTick₁ : ∀ k < t₁, qget((inps₁ k) .ticks.tickAclkPos) = 1#1)
    (hTick₂ : ∀ k < t₂, qget((inps₂ k) .ticks.tickAclkPos) = 1#1)
    (hNoRst₁ : ∀ k < t₁, qget((inps₁ k) .rst) = 0#1)
    (hNoRst₂ : ∀ k < t₂, qget((inps₂ k) .rst) = 0#1)
    (hFcc₁ : ∀ k < t₁,
      qget((vs₁ k).1 .jtagTckPos.flowCcSrc.target) =
        qget((vs₁ k).1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hFcc₂ : ∀ k < t₂,
      qget((vs₂ k).1 .jtagTckPos.flowCcSrc.target) =
        qget((vs₂ k).1 .debugAclk.jtagAclk.flowCcDst.buf0))
    (hPubIn : ∀ k < min t₁ t₂,
      qget((inps₁ k) .debugReset) = qget((inps₂ k) .debugReset) ∧
      qget((inps₁ k) .externalResetVector) = qget((inps₂ k) .externalResetVector) ∧
      qget((inps₁ k) .extIrq) = qget((inps₂ k) .extIrq))
    (hRdw : ∀ k < min t₁ t₂,
      let out₁ := (Core.qVexRiscvCore.stepFn (vs₁ k).1
        (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2
      PublicSramRdwAgree (vs₁ (k + 1)).2 (vs₂ (k + 1)).2 (CoreBridge.projCmdsFromCoreOut out₁))
    (hSpecEx : ∀ k < min t₁ t₂,
      SpecExLeakAgree img baseAddr (ra pub)
        (qget((vs₁ k).1 .cpuAclk), (vs₁ k).2) (qget((vs₂ k).1 .cpuAclk), (vs₂ k).2))
    (hRegs₁ : regsAgree32 (qvecGet (cpuRegFile qget((vs₁ 0).1 .cpuAclk)).2.2.1)
      (mkInit pub sec₁).data.regs)
    (hMem₁ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ 0).1 .cpuAclk)) (env₁ 0).extMem)
      (mkInit pub sec₁).data.dmem)
    (hPc₁ : (mkInit pub sec₁).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₁ : KrakenDmemInM2 (mkInit pub sec₁))
    (hRegs₂ : regsAgree32 (qvecGet (cpuRegFile qget((vs₂ 0).1 .cpuAclk)).2.2.1)
      (mkInit pub sec₂).data.regs)
    (hMem₂ : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs₂ 0).1 .cpuAclk)) (env₂ 0).extMem)
      (mkInit pub sec₂).data.dmem)
    (hPc₂ : (mkInit pub sec₂).pc = Int64.ofBitVec ((pc0 pub).zeroExtend 64))
    (hDom₂ : KrakenDmemInM2 (mkInit pub sec₂))
    (hBefore₁ : ∀ k < t₁, absPc qget((vs₁ k).1 .cpuAclk) ≠ ra pub)
    (hat₁ : absPc qget((vs₁ t₁).1 .cpuAclk) = ra pub)
    (hBefore₂ : ∀ k < t₂, absPc qget((vs₂ k).1 .cpuAclk) ≠ ra pub)
    (hat₂ : absPc qget((vs₂ t₂).1 .cpuAclk) = ra pub) :
    let out₁ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₁ k).1
        (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2
    let out₂ : Nat → VexCoreOut.interp := fun k =>
      (Core.qVexRiscvCore.stepFn (vs₂ k).1
        (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))).2
    t₁ = t₂ ∧
    DebugAclkIdle qget((vs₁ t₁).1 .debugAclk) ∧ DebugAclkIdle qget((vs₂ t₂).1 .debugAclk) ∧
    (∀ k ≤ t₁, CorePubStateEq (qget((vs₁ k).1 .cpuAclk), (vs₁ k).2) (env₁ k)
                              (qget((vs₂ k).1 .cpuAclk), (vs₂ k).2) (env₂ k)) ∧
    coreTimingTrace (fun k => qget((vs₁ k).1 .cpuAclk)) out₁ t₁ =
      coreTimingTrace (fun k => qget((vs₂ k).1 .cpuAclk)) out₂ t₂ ∧
    (∃ ks₁_f ks₂_f,
      funcPost pub sec₁ ks₁_f ∧ funcPost pub sec₂ ks₂_f ∧
      regsAgree32 (qvecGet (cpuRegFile qget((vs₁ t₁).1 .cpuAclk)).2.2.1) ks₁_f.data.regs ∧
      memAgrees32 (applyPendingDbusWrites (cpuDbusAxi qget((vs₁ t₁).1 .cpuAclk)) (env₁ t₁).extMem)
        ks₁_f.data.dmem ∧
      ks₁_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64) ∧
      regsAgree32 (qvecGet (cpuRegFile qget((vs₂ t₂).1 .cpuAclk)).2.2.1) ks₂_f.data.regs ∧
      memAgrees32 (applyPendingDbusWrites (cpuDbusAxi qget((vs₂ t₂).1 .cpuAclk)) (env₂ t₂).extMem)
        ks₂_f.data.dmem ∧
      ks₂_f.pc = Int64.ofBitVec ((ra pub).zeroExtend 64)) := by
  let ra64 : Int64 := Int64.ofBitVec ((ra pub).zeroExtend 64)
  have hCtBao := ByteIsConstantTimeAt.of_refines hRef hCt
  obtain ⟨pubLeak, _, hPubLeak⟩ := hCtBao
  have hev₁₀ := hPubLeak pub sec₁ [] hv₁
  have hev₂₀ := hPubLeak pub sec₂ [] hv₂
  simp only [List.nil_append] at hev₁₀ hev₂₀
  let s₁ : Nat → CoreBridge.CoreWithRams := fun k => (qget((vs₁ k).1 .cpuAclk), (vs₁ k).2)
  let s₂ : Nat → CoreBridge.CoreWithRams := fun k => (qget((vs₂ k).1 .cpuAclk), (vs₂ k).2)
  let cpuInps₁ : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₁ k).1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := inps₁ k
    (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₁ k).1 .jtagTckNeg.tdoReg), ())
  let cpuInps₂ : Nat → Core.CpuAclkIn.interp := fun k =>
    let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget((vs₂ k).1 .debugAclk)
    let (_t, rst, _dr, rv, irq, _j, ib, db, sr, ()) := inps₂ k
    (rst, rv, irq, ib, db, sr, dbgMoore, qget((vs₂ k).1 .jtagTckNeg.tdoReg), ())
  let out₁ : Nat → VexCoreOut.interp := fun k =>
    (Core.qVexRiscvCore.stepFn (vs₁ k).1
      (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))).2
  let out₂ : Nat → VexCoreOut.interp := fun k =>
    (Core.qVexRiscvCore.stepFn (vs₂ k).1
      (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))).2
  let m := min t₁ t₂
  have hInv : ∀ k ≤ m,
      ∃ g₁ g₂ ks₁ ks₂ kPref,
        DebugAclkIdle qget((vs₁ k).1 .debugAclk) ∧
        DebugAclkIdle qget((vs₂ k).1 .debugAclk) ∧
        DebugMoorePubEq qget((vs₁ k).1 .debugAclk) qget((vs₂ k).1 .debugAclk) ∧
        FullCoreInv (img ++ nopPad16) baseAddr (s₁ k) (env₁ k) g₁ ∧
        FullCoreInv (img ++ nopPad16) baseAddr (s₂ k) (env₂ k) g₂ ∧
        FetchPcLockstepInv (s₁ k) ∧ FetchPcLockstepInv (s₂ k) ∧
        SpecDecodeBoundInv (s₁ k) g₁ ∧ SpecDecodeBoundInv (s₂ k) g₂ ∧
        (k < t₁ → pol₁.ExtraInv (s₁ k) (env₁ k) g₁) ∧
        (k < t₂ → pol₂.ExtraInv (s₂ k) (env₂ k) g₂) ∧
        ExBareInv (s₁ k) ∧
        qget((cpuMmu (s₁ k).1) .ptw.rsp.valid) = 0#1 ∧
        CorePubStateEq (s₁ k) (env₁ k) (s₂ k) (env₂ k) ∧
        Bao1xKrakenRel (s₁ k) (env₁ k) g₁ ks₁ ∧
        Bao1xKrakenRel (s₂ k) (env₂ k) g₂ ks₂ ∧
        KrakenDmemInM2 ks₁ ∧ KrakenDmemInM2 ks₂ ∧
        Eventually (byteStepCT .rv32im .bao1x img baseAddr)
          (fun st => st.ms.pc = ra64 ∧ funcPost pub sec₁ st.ms ∧ st.leak = pubLeak pub)
          ⟨ks₁, kPref⟩ ∧
        Eventually (byteStepCT .rv32im .bao1x img baseAddr)
          (fun st => st.ms.pc = ra64 ∧ funcPost pub sec₂ st.ms ∧ st.leak = pubLeak pub)
          ⟨ks₂, kPref⟩ ∧
        (∀ j < k, coreTimingObsOfCoreOut (s₁ j).1 (out₁ j) =
          coreTimingObsOfCoreOut (s₂ j).1 (out₂ j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨g₁₀, hF₁₀, hWb₁, hMm₁, hEx₁, hA₁₀⟩ :=
        fullCoreInv_of_cleanEntry (img ++ nopPad16) baseAddr (s₁ 0) (env₁ 0) (pc0 pub)
          hClean₁.coreClean hIcNoErr₁
      obtain ⟨g₂₀, hF₂₀, hWb₂, hMm₂, hEx₂, hA₂₀⟩ :=
        fullCoreInv_of_cleanEntry (img ++ nopPad16) baseAddr (s₂ 0) (env₂ 0) (pc0 pub)
          hClean₂.coreClean hIcNoErr₂
      have hR₁₀ : Bao1xKrakenRel (s₁ 0) (env₁ 0) g₁₀ (mkInit pub sec₁) :=
        { regsEq := hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁
          memEq  := hF₁₀.pipe.archMem0Eq.symm ▸ hMem₁
          pcEq   := hA₁₀.symm ▸ hPc₁
          x0Zero := regsAgree32_x0_ct (hF₁₀.pipe.archReg0Eq.symm ▸ hRegs₁) }
      have hR₂₀ : Bao1xKrakenRel (s₂ 0) (env₂ 0) g₂₀ (mkInit pub sec₂) :=
        { regsEq := hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂
          memEq  := hF₂₀.pipe.archMem0Eq.symm ▸ hMem₂
          pcEq   := hA₂₀.symm ▸ hPc₂
          x0Zero := regsAgree32_x0_ct (hF₂₀.pipe.archReg0Eq.symm ▸ hRegs₂) }
      exact ⟨g₁₀, g₂₀, mkInit pub sec₁, mkInit pub sec₂, [],
        hClean₁.debugIdle, hClean₂.debugIdle, hDbgPub0, hF₁₀, hF₂₀,
        fetchPcLockstepInv_of_cleanEntry hClean₁.coreClean hInc₁,
        fetchPcLockstepInv_of_cleanEntry hClean₂.coreClean hInc₂,
        specDecodeBoundInv_of_cleanEntry hMm₁, specDecodeBoundInv_of_cleanEntry hMm₂,
        fun _ => pol₁.init_extra (s₁ 0) (env₁ 0) g₁₀ hClean₁.coreClean hInc₁ hF₁₀
          hWb₁ hMm₁ hEx₁ hA₁₀ hR₁₀,
        fun _ => pol₂.init_extra (s₂ 0) (env₂ 0) g₂₀ hClean₂.coreClean hInc₂ hF₂₀
          hWb₂ hMm₂ hEx₂ hA₂₀ hR₂₀,
        exBareInv_of_cleanEntry hClean₁.coreClean, hPtwRsp0, hPub0, hR₁₀, hR₂₀, hDom₁, hDom₂,
        hev₁₀, hev₂₀, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hle
      have hlt : k < m := Nat.lt_of_succ_le hle
      have hlt₁ : k < t₁ := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
      have hlt₂ : k < t₂ := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
      obtain ⟨g₁, g₂, ks₁, ks₂, kPref, hIdle₁, hIdle₂, hDbgPubK, hF₁, hF₂, hLk₁, hLk₂, hSp₁, hSp₂,
        hExt₁, hExt₂, hExB₁, hRsp0, hPubK, hR₁, hR₂, hD₁, hD₂, hev₁K, hev₂K, hObsPrev⟩ :=
        ih (Nat.le_of_lt hlt)
      have hDec₁ := vexCoreBusStep_to_coreBusStep_noEbOn (vs₁ k) (vs₁ (k + 1)) (env₁ k)
        (env₁ (k + 1)) (inps₁ k) hIdle₁ (hTick₁ k hlt₁) (hFcc₁ k hlt₁)
        hF₁.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (hStep₁ k hlt₁)
      have hDec₂ := vexCoreBusStep_to_coreBusStep_noEbOn (vs₂ k) (vs₂ (k + 1)) (env₂ k)
        (env₂ (k + 1)) (inps₂ k) hIdle₂ (hTick₂ k hlt₂) (hFcc₂ k hlt₂)
        hF₂.pipe.bareMMode.coreInv.2.2.2.2.2.2.2.2.2 (hStep₂ k hlt₂)
      have hev1₁ : Eventually (byteStep1 .rv32im img baseAddr)
          (fun st => st.pc = ra64 ∧ funcPost pub sec₁ st) ks₁ := by
        rw [← eventually_byteStepCT_erasure_iff .rv32im .bao1x img baseAddr ks₁ kPref]
        exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩) hev₁K
      have hev1₂ : Eventually (byteStep1 .rv32im img baseAddr)
          (fun st => st.pc = ra64 ∧ funcPost pub sec₂ st) ks₂ := by
        rw [← eventually_byteStepCT_erasure_iff .rv32im .bao1x img baseAddr ks₂ kPref]
        exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩) hev₂K
      have hG₁ := pol₁.guard_of_inv (s₁ k) (env₁ k) g₁ ks₁ hF₁ hLk₁ hSp₁ (hExt₁ hlt₁)
        hR₁ hD₁ hev1₁ (hBefore₁ k hlt₁)
      have hG₂ := pol₂.guard_of_inv (s₂ k) (env₂ k) g₂ ks₂ hF₂ hLk₂ hSp₂ (hExt₂ hlt₂)
        hR₂ hD₂ hev1₂ (hBefore₂ k hlt₂)
      obtain ⟨g₁', hF₁', hCm₁, hSt₁⟩ := fullCoreInv_preserve (img ++ nopPad16) baseAddr
        (s₁ k) (s₁ (k + 1)) (env₁ k) (env₁ (k + 1)) (cpuInps₁ k) g₁ hF₁ hDec₁.2.2
        (hNoRst₁ k hlt₁) hDec₁.2.1 hG₁.decInImg hG₁.decAccessOk hG₁.decUnusedReg
        hG₁.fullWord hG₁.btfnAligned
      obtain ⟨g₂', hF₂', hCm₂, hSt₂⟩ := fullCoreInv_preserve (img ++ nopPad16) baseAddr
        (s₂ k) (s₂ (k + 1)) (env₂ k) (env₂ (k + 1)) (cpuInps₂ k) g₂ hF₂ hDec₂.2.2
        (hNoRst₂ k hlt₂) hDec₂.2.1 hG₂.decInImg hG₂.decAccessOk hG₂.decUnusedReg
        hG₂.fullWord hG₂.btfnAligned
      have hLS₁ := fetchLockstep_and_specBound_preserve hF₁ hF₁' hLk₁ hDec₁.2.2
        (hNoRst₁ k hlt₁) hDec₁.2.1 hG₁.decInImg hG₁.btfnAligned
      have hLS₂ := fetchLockstep_and_specBound_preserve hF₂ hF₂' hLk₂ hDec₂.2.2
        (hNoRst₂ k hlt₂) hDec₂.2.1 hG₂.decInImg hG₂.btfnAligned
      have hExB₁' := exBareInv_preserve hExB₁ hF₁.pipe.bareMMode hDec₁.2.2 (hNoRst₁ k hlt₁)
        hDec₁.2.1 (fun h1 h2 => (hG₁.decInImg h1 h2).2.2)
      have hRsp0' := ptwRspValid_zero_preserve hF₁.pipe.bareMMode hRsp0 hDec₁.2.2
        (hNoRst₁ k hlt₁) hDec₁.2.1
      have hDbgPubNext : DebugMoorePubEq qget((vs₁ (k + 1)).1 .debugAclk)
          qget((vs₂ (k + 1)).1 .debugAclk) := by
        have hEq₁ := qVexRiscvCore_stepFn_eq (vs₁ k).1
          (feedRamsToVexCore (vs₁ k).2 (feedVexCoreBusEnv (env₁ k) (inps₁ k)))
        have hEq₂ := qVexRiscvCore_stepFn_eq (vs₂ k).1
          (feedRamsToVexCore (vs₂ k).2 (feedVexCoreBusEnv (env₂ k) (inps₂ k)))
        let cOut₁ := Core.combEval Core.stepCpuAclk
          ((s₁ k).1, feedRamsToCpuAclk (s₁ k).2 (feedCoreBusEnv (env₁ k) (cpuInps₁ k)))
        let cOut₂ := Core.combEval Core.stepCpuAclk
          ((s₂ k).1, feedRamsToCpuAclk (s₂ k).2 (feedCoreBusEnv (env₂ k) (cpuInps₂ k)))
        let i₁ : Debug.DebugAclkIn.interp :=
          (qget((inps₁ k) .rst), qget((inps₁ k) .debugReset), qget((vs₁ k).1 .jtagTckPos.flowCcSrc),
           cOut₁.2.2.1, cOut₁.2.2.2.1, cOut₁.2.2.2.2.1, ())
        let i₂ : Debug.DebugAclkIn.interp :=
          (qget((inps₂ k) .rst), qget((inps₂ k) .debugReset), qget((vs₂ k).1 .jtagTckPos.flowCcSrc),
           cOut₂.2.2.1, cOut₂.2.2.2.1, cOut₂.2.2.2.2.1, ())
        have hD₁Eq : qget((vs₁ (k + 1)).1 .debugAclk) =
            (Debug.stepDebugAclk.eval (qget((vs₁ k).1 .debugAclk), i₁)).1 := by
          rw [(hStep₁ k hlt₁).1.1, hEq₁]
          change (if (qget((inps₁ k) .ticks.tickAclkPos) != 0#1) = true then _ else _) = _
          rw [hTick₁ k hlt₁]; rfl
        have hD₂Eq : qget((vs₂ (k + 1)).1 .debugAclk) =
            (Debug.stepDebugAclk.eval (qget((vs₂ k).1 .debugAclk), i₂)).1 := by
          rw [(hStep₂ k hlt₂).1.1, hEq₂]
          change (if (qget((inps₂ k) .ticks.tickAclkPos) != 0#1) = true then _ else _) = _
          rw [hTick₂ k hlt₂]; rfl
        rw [hD₁Eq, hD₂Eq]
        exact stepDebugAclk_preserves_debugMoorePubEq hIdle₁ hIdle₂ hDbgPubK
          ((hNoRst₁ k hlt₁).trans (hNoRst₂ k hlt₂).symm) (hPubIn k hlt).1
          (hFcc₁ k hlt₁) (hFcc₂ k hlt₂)
      have hOutEq₁ : out₁ k = (cpuAclkStepFn (s₁ k).1 (feedRamsToCpuAclk (s₁ k).2
          (feedCoreBusEnv (env₁ k) (cpuInps₁ k)))).2 := by
        dsimp only [out₁, s₁, cpuInps₁]
        rw [qVexRiscvCore_stepFn_eq]; rfl
      have hOutEq₂ : out₂ k = (cpuAclkStepFn (s₂ k).1 (feedRamsToCpuAclk (s₂ k).2
          (feedCoreBusEnv (env₂ k) (cpuInps₂ k)))).2 := by
        dsimp only [out₂, s₂, cpuInps₂]
        rw [qVexRiscvCore_stepFn_eq]; rfl
      have hGod0 : (cpuInps₁ k).2.2.2.2.2.2.1.1.2.2.1 = 0#1 := by
        have hZ := hDec₁.2.1.1
        change (cpuInps₁ k).2.2.2.2.2.2.1.1 = (0#1, 0#1, 0#1, 0#1, 0#1, ()) at hZ; rw [hZ]
      have hExLeak := exLeak_of_ct_pipeline hM2 hRaOut hPubK
        (pipeGhostInv_append_left hF₁.pipe) (pipeGhostInv_append_left hF₂.pipe)
        hR₁ hR₂ hev₁K hev₂K (hBefore₁ k hlt₁) (hSpecEx k hlt)
      obtain ⟨hPubNext, hObsCoreK⟩ := coreBusStep_pubStateEq_lockstep hPubK hF₁.pipe.bareMMode
        hF₂.pipe.bareMMode hRsp0 (hNoRst₁ k hlt₁) (hNoRst₂ k hlt₂)
        (hPubIn k hlt).2.1 (hPubIn k hlt).2.2
        (debugAclkMooreOut_eq_of_pubEq hIdle₁ hIdle₂ hDbgPubK) hGod0
        (by rw [← hOutEq₁]; exact hRdw k hlt)
        hExB₁ (memBare_of_fullCoreInv hF₁) hExLeak hDec₁.2.2 hDec₂.2.2
      have hObsK : coreTimingObsOfCoreOut (s₁ k).1 (out₁ k) =
          coreTimingObsOfCoreOut (s₂ k).1 (out₂ k) := by
        rw [hOutEq₁, hOutEq₂]; exact hObsCoreK
      have hObsAll : ∀ j < k + 1, coreTimingObsOfCoreOut (s₁ j).1 (out₁ j) =
          coreTimingObsOfCoreOut (s₂ j).1 (out₂ j) := fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
        · exact hObsPrev j hjlt
        · exact hObsK
      have hFireEq : qget((coreWbCommit (s₁ k).1) .fire) = qget((coreWbCommit (s₂ k).1) .fire) :=
        congrArg CoreTimingObs.wbFire hObsCoreK
      have hExt₁' : k + 1 < t₁ → pol₁.ExtraInv (s₁ (k + 1)) (env₁ (k + 1)) g₁' := fun hlt' =>
        pol₁.preserve_extra (s₁ k) (s₁ (k + 1)) (env₁ k) (env₁ (k + 1)) (cpuInps₁ k) g₁ g₁' ks₁
          hF₁ hF₁' hLk₁ hLS₁.1 hSp₁ hLS₁.2.1 (hExt₁ hlt₁) hR₁ hD₁ hev1₁ hDec₁.2.2
          (hNoRst₁ k hlt₁) hDec₁.2.1 hG₁ (hBefore₁ k hlt₁) (hBefore₁ (k + 1) hlt') hCm₁ hSt₁
      have hExt₂' : k + 1 < t₂ → pol₂.ExtraInv (s₂ (k + 1)) (env₂ (k + 1)) g₂' := fun hlt' =>
        pol₂.preserve_extra (s₂ k) (s₂ (k + 1)) (env₂ k) (env₂ (k + 1)) (cpuInps₂ k) g₂ g₂' ks₂
          hF₂ hF₂' hLk₂ hLS₂.1 hSp₂ hLS₂.2.1 (hExt₂ hlt₂) hR₂ hD₂ hev1₂ hDec₂.2.2
          (hNoRst₂ k hlt₂) hDec₂.2.1 hG₂ (hBefore₂ k hlt₂) (hBefore₂ (k + 1) hlt') hCm₂ hSt₂
      have hDecNoExc₁ : (Fetch.FetchStateRec.ofQ (cpuFetch (s₁ k).1)).s2Valid = 1#1 →
          qget((icDecode (cpuICache (s₁ k).1)) .hitValid) = 1#1 →
          IsBareMModeRv32imInst qget((icDecode (cpuICache (s₁ k).1)) .fetchData) :=
        fun h1 h2 => (hG₁.decInImg h1 h2).2.2
      have hDecNoExc₂ : (Fetch.FetchStateRec.ofQ (cpuFetch (s₂ k).1)).s2Valid = 1#1 →
          qget((icDecode (cpuICache (s₂ k).1)) .hitValid) = 1#1 →
          IsBareMModeRv32imInst qget((icDecode (cpuICache (s₂ k).1)) .fetchData) :=
        fun h1 h2 => (hG₂.decInImg h1 h2).2.2
      rcases bv1_cases qget((coreWbCommit (s₁ k).1) .fire) with hF0 | hF1
      · have hR₁' := coreBusStep_stutter_preserves_kraken_rel img baseAddr (s₁ k) (s₁ (k + 1))
          (env₁ k) (env₁ (k + 1)) (cpuInps₁ k) g₁ g₁' ks₁
          (pipeGhostInv_append_left hF₁.pipe) (pipeGhostInv_append_left hF₁'.pipe)
          hDec₁.2.2 (hNoRst₁ k hlt₁) hDec₁.2.1 hF0 hDecNoExc₁
          hF₁'.pipe.bareMMode.hadExcZero hF₁'.pipe.bareMMode.excValidsZero hR₁
        have hR₂' := coreBusStep_stutter_preserves_kraken_rel img baseAddr (s₂ k) (s₂ (k + 1))
          (env₂ k) (env₂ (k + 1)) (cpuInps₂ k) g₂ g₂' ks₂
          (pipeGhostInv_append_left hF₂.pipe) (pipeGhostInv_append_left hF₂'.pipe)
          hDec₂.2.2 (hNoRst₂ k hlt₂) hDec₂.2.1 (hFireEq.symm.trans hF0) hDecNoExc₂
          hF₂'.pipe.bareMMode.hadExcZero hF₂'.pipe.bareMMode.excValidsZero hR₂
        exact ⟨g₁', g₂', ks₁, ks₂, kPref, hDec₁.1, hDec₂.1, hDbgPubNext, hF₁', hF₂',
          hLS₁.1, hLS₂.1, hLS₁.2.1, hLS₂.2.1, hExt₁', hExt₂', hExB₁', hRsp0', hPubNext,
          hR₁', hR₂', hD₁, hD₂, hev₁K, hev₂K, hObsAll⟩
      · have hKs₁Ne : ks₁.pc ≠ ra64 := hR₁.pcEq ▸ int64_zeroExtend_ne_ct (hBefore₁ k hlt₁)
        have hKs₂Ne : ks₂.pc ≠ ra64 := hR₂.pcEq ▸ int64_zeroExtend_ne_ct (hBefore₂ k hlt₂)
        have hRng₁ : AddrInRange baseAddr img.size (absPc (s₁ k).1) :=
          addrInRange_of_pcInImage_ct (hR₁.pcEq ▸ pcInImage_of_eventually_ct_ne hev₁K hKs₁Ne)
        have hRng₂ : AddrInRange baseAddr img.size (absPc (s₂ k).1) :=
          addrInRange_of_pcInImage_ct (hR₂.pcEq ▸ pcInImage_of_eventually_ct_ne hev₂K hKs₂Ne)
        have hΔ := byteStepDelta_eq_of_eventually_ct hev₁K hev₂K hKs₁Ne
        obtain ⟨mid₁, hSt₁CT, hCont₁⟩ := step_of_eventually_ct_ne hev₁K hKs₁Ne
        obtain ⟨mid₂, hSt₂CT, hCont₂⟩ := step_of_eventually_ct_ne hev₂K hKs₂Ne
        obtain ⟨ks₁', ⟨hMid₁, hD₁'⟩, hR₁'⟩ := coreBusStep_commit_refines_kraken_byteStep1
          img baseAddr
          (s₁ k) (s₁ (k + 1)) (env₁ k) (env₁ (k + 1)) (cpuInps₁ k) g₁ g₁' ks₁
          (fun ms' => mid₁ ⟨ms', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁⟩ ∧
            KrakenDmemInM2 ms')
          hM2 (pipeGhostInv_append_left hF₁.pipe) (pipeGhostInv_append_left hF₁'.pipe)
          hDec₁.2.2 (hNoRst₁ k hlt₁) hDec₁.2.1 hF1 hDecNoExc₁
          hF₁'.pipe.bareMMode.hadExcZero hF₁'.pipe.bareMMode.excValidsZero hRng₁ hR₁
          (byteStep1_preserves_dmemInM2 hD₁
            ((byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks₁, kPref⟩ mid₁).mp
              hSt₁CT))
        obtain ⟨ks₂', ⟨hMid₂, hD₂'⟩, hR₂'⟩ := coreBusStep_commit_refines_kraken_byteStep1
          img baseAddr
          (s₂ k) (s₂ (k + 1)) (env₂ k) (env₂ (k + 1)) (cpuInps₂ k) g₂ g₂' ks₂
          (fun ms' => mid₂ ⟨ms', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₂⟩ ∧
            KrakenDmemInM2 ms')
          hM2 (pipeGhostInv_append_left hF₂.pipe) (pipeGhostInv_append_left hF₂'.pipe)
          hDec₂.2.2 (hNoRst₂ k hlt₂) hDec₂.2.1 (hFireEq.symm.trans hF1) hDecNoExc₂
          hF₂'.pipe.bareMMode.hadExcZero hF₂'.pipe.bareMMode.excValidsZero hRng₂ hR₂
          (byteStep1_preserves_dmemInM2 hD₂
            ((byteStepCT_iff_byteStep1_delta .rv32im .bao1x img baseAddr ⟨ks₂, kPref⟩ mid₂).mp
              hSt₂CT))
        have hev₂' := hCont₂ _ hMid₂
        rw [← hΔ] at hev₂'
        exact ⟨g₁', g₂', ks₁', ks₂', kPref ++ byteStepDelta .rv32im .bao1x img baseAddr ks₁,
          hDec₁.1, hDec₂.1, hDbgPubNext, hF₁', hF₂', hLS₁.1, hLS₂.1, hLS₁.2.1, hLS₂.2.1,
          hExt₁', hExt₂', hExB₁', hRsp0', hPubNext, hR₁', hR₂', hD₁', hD₂',
          hCont₁ _ hMid₁, hev₂', hObsAll⟩
  have hTeq : t₁ = t₂ :=
    Classical.byContradiction fun hne => by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hm : m = t₁ := Nat.min_eq_left (Nat.le_of_lt hlt)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPubM, _⟩ :=
          hInv t₁ (by omega)
        exact hBefore₂ t₁ hlt ((absPc_eq_of_corePubStateEq hPubM).symm.trans hat₁)
      · have hm : m = t₂ := Nat.min_eq_right (Nat.le_of_lt hgt)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPubM, _⟩ :=
          hInv t₂ (by omega)
        exact hBefore₁ t₂ hgt ((absPc_eq_of_corePubStateEq hPubM).trans hat₂)
  subst hTeq
  have hmEq : m = t₁ := Nat.min_self t₁
  obtain ⟨g₁T, g₂T, ks₁F, ks₂F, kPrefT, hId₁T, hId₂T, _, hF₁T, hF₂T, _, _, _, _, _, _, _, _, _,
    hR₁T, hR₂T, _, _, hev₁T, hev₂T, hObsT⟩ := hInv t₁ (by omega)
  have hPc₁F : ks₁F.pc = ra64 := by rw [hR₁T.pcEq, hat₁]
  have hPc₂F : ks₂F.pc = ra64 := by rw [hR₂T.pcEq, hat₂]
  have hOut := not_pcInImage_of_raOutside32_ct hRaOut
  have hPost₁ : funcPost pub sec₁ ks₁F :=
    (byte_eventually_ct_sound_at_ra (cfg := .rv32im)
      (P := fun st => funcPost pub sec₁ st.ms ∧ st.leak = pubLeak pub)
      hOut hev₁T (.refl _) hPc₁F).1
  have hPost₂ : funcPost pub sec₂ ks₂F :=
    (byte_eventually_ct_sound_at_ra (cfg := .rv32im)
      (P := fun st => funcPost pub sec₂ st.ms ∧ st.leak = pubLeak pub)
      hOut hev₂T (.refl _) hPc₂F).1
  refine ⟨rfl, hId₁T, hId₂T, fun k hk => ?_, coreTimingTrace_eq_of_pointwise hObsT,
    ⟨ks₁F, ks₂F, hPost₁, hPost₂,
     hF₁T.pipe.archReg0Eq ▸ hR₁T.regsEq, hF₁T.pipe.archMem0Eq ▸ hR₁T.memEq, hPc₁F,
     hF₂T.pipe.archReg0Eq ▸ hR₂T.regsEq, hF₂T.pipe.archMem0Eq ▸ hR₂T.memEq, hPc₂F⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPubK, _⟩ := hInv k (by omega)
  exact hPubK

/-! ## 6. Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide`, Zero `bv_decide`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1xCore_ct_lockstep_of_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xCore_ct_lockstep_of_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1xCore_ct_refines_kraken_zkt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xCore_ct_refines_kraken_zkt

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1xVexCore_ct_lockstep_of_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xVexCore_ct_lockstep_of_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1xVexCore_ct_refines_kraken_zkt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xVexCore_ct_refines_kraken_zkt

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1xVexCore_ct_joint_lockstep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xVexCore_ct_joint_lockstep

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
