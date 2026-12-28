/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.Dma3Plus1
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.EndToEnd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.X25519Cluster012Step
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.X25519Cluster012Contention
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Cluster `012` Adapter for `X25519_3Bio` (`BaoWeb3Plus1.X25519Cluster012`)

Zero-Kraken-TCB adapter instantiating `BaoWeb3Plus1.Dma3Plus1` for the real linked 3-core
Baochip-1x BIO X25519 firmware (`x25519_3core_c{0,1,2}`):
1. `X25519DmaInv012`, `X25519DmaReady012`, `X25519DmaDone012`, `isCore012Step`.
2. `x25519_dma012_confined` & `x25519_dma012_step_preserves`: proves `Dma012StepConfined` (zero
   external BDMA bus traffic, `(bioBdmaObs).memAddr? = none`), `NoQuantumAccess`, and invariant
   preservation for all `cid ∈ {0, 1, 2}`.
3. `x25519_dma012_contention_free`: proves `PriorityDemuxRaceFree` (`x28`/`x29`) and 4-FIFO
   `FifoSingleWriterReaderFree` across Cores `0..2` and ALL 4 FIFOs `0..3`.
4. `x25519_dma012_universal_ct`: proves **universal-schedule** `(pc, bdmaBusAddr?, status)` and
   `corePcTrace` noninterference across all secret `(k₁, u₁)` vs `(k₂, u₂)` under ANY Cluster `012`
   interleaving schedule.
5. `x25519_dma012_liveness`: builds `DmaClusterLivenessSpec012` for joint 4-core `AllCoresFair`
   fair termination.
6. `x25519_dma012_wave_reaches_done` & `x25519_dma012_qPicoRv32_core_lift`: constructive
   completion and fabricated 1,202-FF Quartz `qPicoRv32` RTL lift directly on any reachable 4-core
   `BioSystem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

@[expose] public section

/-! ## 1. Zero-Kraken-TCB Cluster `012` Predicates for `X25519_3Bio` -/

/-- Cluster `012` execution event predicate: `.coreStep cid clk` for `cid ∈ {0, 1, 2}`. -/
def isCore012Step (ev : BioEvent) : Prop :=
  ∃ cid clk, cid ≠ 3 ∧ ev = .coreStep cid clk

theorem isCore012Step_to_dmaEvent012 (en3 : Bool) (ev : BioEvent) (h : isCore012Step ev) :
    isDmaEvent012 en3 ev = true := by
  rcases h with ⟨cid, clk, hc3, rfl⟩
  simp [isDmaEvent012, hc3]

/-- Cluster `012` completion predicate for `X25519_3Bio`: Core 0 halted with exact RFC 7748
output in FIFO 2 and 1-word cycle count in FIFO 3. -/
def X25519DmaDone012 (kW uW : List (BitVec 32)) (s : BioSystem) : Prop :=
  (s.cores.get 0).trapped = true ∧
  (s.shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
  (s.shared.fifos.get ⟨3, by decide⟩).entries.length = 1

/-- Cluster `012` ready precondition on a 4-core `BioSystem` prior to feeding `(kW, uW)`. -/
def X25519DmaReady012 (s : BioSystem) : Prop :=
  (∀ c : CoreId, c ≠ 3 → s.coreEnabled.get c = true ∧
    (s.cores.get c).pc = 0#32 ∧ (s.cores.get c).trapped = false ∧
    (s.cores.get c).pendingWb = none ∧ (s.cores.get c).gpioMask = bioGpioMaskReset ∧
    (s.cores.get c).eventMask = 0#32) ∧
  (∀ f : FifoId, (s.shared.fifos.get f).entries = []) ∧
  s.shared.eventBits = 0#24 ∧
  s.shared.fifoEvents = {} ∧
  TargetImemsLoaded .x25519_3bio s.shared.imems

end

public section

/-- Cluster `012` invariant for `X25519_3Bio` lifted to any 4-core `BioSystem` via `isolate012`
(abstract in the public API; zero Kraken types in its type!). -/
def X25519DmaInv012 (kW uW : List (BitVec 32)) (s : BioSystem) : Prop :=
  x25519KahnRun3.Inv (kW, uW) (isolate012 s)

end

/-! ## 2. Private `isolate012`, `KahnMatches`, and `xLeastNat` Helpers -/

private theorem kahnMatches_viewEq' {kr : KahnRun3} {inp : List W32 × List W32}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {s₁ s₂ : BioSystem}
    (hv : BioCryptoViewEq s₁ s₂) (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 s₁) :
    KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 s₂ := by
  rcases hv with ⟨hc, hen, him, hf, hev, hfe, hex, hfl, hir⟩
  rcases hm with ⟨h1, h2, hr, hs, hc0, hc1, hc2, hc3, hce, htm, hfs, heb, hfev, hext, hflt, hirq⟩
  exact ⟨h1, h2, hr, hs, hc ▸ him ▸ hc0, hc ▸ him ▸ hc1, hc ▸ him ▸ hc2, hc ▸ hc3, hen ▸ hce,
    him ▸ htm, hf ▸ hfs, hev ▸ heb, hfe ▸ hfev, hex ▸ hext, hfl ▸ hflt, hir ▸ hirq⟩

private theorem kahnMatches_init' (kr : KahnRun3) {inp : List W32 × List W32}
    {bio0 : BioSystem} (h1 : inp.1.length = 8) (h2 : inp.2.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    KahnMatches kr inp bio0 0#30 0#30 0 0 0 (feedX25519Inputs inp bio0) := by
  obtain ⟨evsPre, cA, imA, hPreLen, hPreEx, hMidAll⟩ := kr.core0_exec inp bio0 h1 h2 hReady
  obtain ⟨evsMid, cB, imB, hMidLen, hMidEx, hPostAll⟩ := hMidAll 0#30
  obtain ⟨evsPost, cEnd, imEnd, hPostEx, hEndLd, hEndTr, hTm0⟩ := hPostAll 0#30
  obtain ⟨evs1Pre, c1A, im1A, h1PreLen, h1PreEx, h1PostAll⟩ := kr.core1_exec inp bio0 h1 h2 hReady
  obtain ⟨evs1Post, c1End, im1End, h1PostEx, h1Ld, h1Pk, h1Pc, hTm1⟩ := h1PostAll 0#30
  obtain ⟨evs2Pre, c2A, im2A, h2PreLen, h2PreEx, h2PostAll⟩ := kr.core2_exec inp bio0 h1 h2 hReady
  obtain ⟨evs2Post, c2End, im2End, h2PostEx, h2Ld, h2Pk, h2Pc, hTm2⟩ := h2PostAll 0#30
  have hF0Cap : (bio0.shared.fifos.get 0).entries.length + inp.1.length ≤ bioFifoDepth := by
    rw [hReady.2.2.2.1 0, List.length_nil, h1]
    decide
  obtain ⟨hF0E, hF0O, hC0, hEn0, hIm0⟩ := hostPushFifoWords_entries bio0 0 inp.1 hF0Cap
  let b1 := hostPushFifoWords bio0 0 inp.1
  have hF1Cap : (b1.shared.fifos.get 1).entries.length + inp.2.length ≤ bioFifoDepth := by
    rw [hF0O 1 (by decide), hReady.2.2.2.1 1, List.length_nil, h2]
    decide
  obtain ⟨hF1E, hF1O, hC1, hEn1, hIm1⟩ := hostPushFifoWords_entries b1 1 inp.2 hF1Cap
  have hFifoInit : ∀ f : FifoId, ((feedX25519Inputs inp bio0).shared.fifos.get f).entries =
      streamSlice (kr.stream inp bio0 0#30 0#30 f) (kr.sk.totPop f 0 0 0)
        (kr.sk.totPush f 0 0 0) := by
    intro f
    rcases f with ⟨_ | _ | _ | _ | _, hn⟩
    · change ((feedX25519Inputs inp bio0).shared.fifos.get 0).entries =
        streamSlice (kr.stream inp bio0 0#30 0#30 0) (kr.sk.totPop 0 0 0 0) (kr.sk.totPush 0 0 0 0)
      simp only [StaticKahn3.totPop, StaticKahn3.totPush, countPop, countPush, List.take_zero,
        List.count_nil, show x25519InitFifoLen 0 = 8 from rfl, Nat.add_zero]
      rw [kr.hStreamInit0 inp bio0 0#30 0#30 h1 h2 hReady]
      change ((hostPushFifoWords b1 1 inp.2).shared.fifos.get 0).entries = inp.1
      rw [hF1O 0 (by decide), hF0E, hReady.2.2.2.1 0, List.nil_append]
    · change ((feedX25519Inputs inp bio0).shared.fifos.get 1).entries =
        streamSlice (kr.stream inp bio0 0#30 0#30 1) (kr.sk.totPop 1 0 0 0) (kr.sk.totPush 1 0 0 0)
      simp only [StaticKahn3.totPop, StaticKahn3.totPush, countPop, countPush, List.take_zero,
        List.count_nil, show x25519InitFifoLen 1 = 8 from rfl, Nat.add_zero]
      rw [kr.hStreamInit1 inp bio0 0#30 0#30 h1 h2 hReady]
      change ((hostPushFifoWords b1 1 inp.2).shared.fifos.get 1).entries = inp.2
      rw [hF1E, hF0O 1 (by decide), hReady.2.2.2.1 1, List.nil_append]
    · change ((feedX25519Inputs inp bio0).shared.fifos.get 2).entries =
        streamSlice (kr.stream inp bio0 0#30 0#30 2) (kr.sk.totPop 2 0 0 0) (kr.sk.totPush 2 0 0 0)
      simp only [StaticKahn3.totPop, StaticKahn3.totPush, countPop, countPush, List.take_zero,
        List.count_nil, show x25519InitFifoLen 2 = 0 from rfl, Nat.add_zero,
        streamSlice_empty _ (Nat.le_refl 0)]
      change ((hostPushFifoWords b1 1 inp.2).shared.fifos.get 2).entries = []
      rw [hF1O 2 (by decide), hF0O 2 (by decide), hReady.2.2.2.1 2]
    · change ((feedX25519Inputs inp bio0).shared.fifos.get 3).entries =
        streamSlice (kr.stream inp bio0 0#30 0#30 3) (kr.sk.totPop 3 0 0 0) (kr.sk.totPush 3 0 0 0)
      simp only [StaticKahn3.totPop, StaticKahn3.totPush, countPop, countPush, List.take_zero,
        List.count_nil, show x25519InitFifoLen 3 = 0 from rfl, Nat.add_zero,
        streamSlice_empty _ (Nat.le_refl 0)]
      change ((hostPushFifoWords b1 1 inp.2).shared.fifos.get 3).entries = []
      rw [hF1O 3 (by decide), hF0O 3 (by decide), hReady.2.2.2.1 3]
    · omega
  have hPushFrame : ∀ (s : BioSystem) (fid : FifoId) (ws : List W32),
      (hostPushFifoWords s fid ws).shared.eventBits = s.shared.eventBits ∧
      (hostPushFifoWords s fid ws).shared.fifoEvents = s.shared.fifoEvents ∧
      (hostPushFifoWords s fid ws).shared.extMem = s.shared.extMem ∧
      (hostPushFifoWords s fid ws).shared.filter = s.shared.filter ∧
      (hostPushFifoWords s fid ws).shared.irqCfg = s.shared.irqCfg := by
    intro s fid ws
    induction ws generalizing s with
    | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons _ _ ih => exact ih _
  have hFr0 := hPushFrame bio0 0 inp.1
  have hFr1 := hPushFrame b1 1 inp.2
  have hEv0 : kr.sk.evBits 0 0 0 = 0#24 := by
    simp [StaticKahn3.evBits, StaticKahn3.evBitOn, countClrEv, countSetEv, packEvBits]
  have hC : (feedX25519Inputs inp bio0).cores = bio0.cores := hC1.trans hC0
  have hEn : (feedX25519Inputs inp bio0).coreEnabled = bio0.coreEnabled := hEn1.trans hEn0
  have hIm : (feedX25519Inputs inp bio0).shared.imems = bio0.shared.imems := hIm1.trans hIm0
  refine ⟨h1, h2, hReady, kr.sk.hInit, ?_, ?_, ?_,
    by rw [hC], hEn, hIm.symm ▸ hReady.2.2.2.2.2.2, hFifoInit,
    hEv0.symm ▸ (hFr1.1.trans hFr0.1).trans hReady.2.2.2.2.1,
    (hFr1.2.1.trans hFr0.2.1).trans hReady.2.2.2.2.2.1,
    hFr1.2.2.1.trans hFr0.2.2.1, hFr1.2.2.2.1.trans hFr0.2.2.2.1, hFr1.2.2.2.2.trans hFr0.2.2.2.2⟩
  · rw [hC, hIm]
    exact ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
      hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0,
      fun _ => ⟨.nil _ _, hPreEx, hMidAll⟩, fun h => absurd h (by omega), fun h =>
        absurd h (by omega)⟩
  · rw [hC, hIm]
    exact ⟨evs1Pre, c1A, im1A, evs1Post, c1End, im1End, h1PreLen, h1PreEx, h1PostEx, h1Ld, h1Pk,
      h1Pc, hTm1, fun _ => ⟨.nil _ _, h1PreEx, h1PostAll⟩, fun h => absurd h (by omega)⟩
  · rw [hC, hIm]
    exact ⟨evs2Pre, c2A, im2A, evs2Post, c2End, im2End, h2PreLen, h2PreEx, h2PostEx, h2Ld, h2Pk,
      h2Pc, hTm2, fun _ => ⟨.nil _ _, h2PreEx, h2PostAll⟩, fun h => absurd h (by omega)⟩

private def x25519RankPred (kW uW : List (BitVec 32)) (bio : BioSystem) (r : Nat) : Prop :=
  ∃ bio0 clk0 clk1 p0 p1 p2,
    KahnMatches x25519KahnRun3 (kW, uW) bio0 clk0 clk1 p0 p1 p2 bio ∧
    r = (x25519KahnRun3.sk.tags0.length - p0) + (x25519KahnRun3.sk.tags1.length - p1) +
      (x25519KahnRun3.sk.tags2.length - p2)

private noncomputable def x25519DmaRank (kW uW : List (BitVec 32)) (s : BioSystem) : Nat :=
  dmaLeastNat (x25519RankPred kW uW (isolate012 s))

private theorem x25519_ready_isolate012 {s : BioSystem} (hR : X25519DmaReady012 s) :
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) (isolate012 s) := by
  rcases hR with ⟨hC, hF, hEb, hFe, hIm⟩
  refine ⟨?_, ?_, ?_, hF, hEb, hFe, ?_⟩
  · intro c
    match c with
    | ⟨0, _⟩ => simpa [isolate012, Vec4.get_set_of_ne] using (hC 0 (by decide)).1
    | ⟨1, _⟩ => simpa [isolate012, Vec4.get_set_of_ne] using (hC 1 (by decide)).1
    | ⟨2, _⟩ => simpa [isolate012, Vec4.get_set_of_ne] using (hC 2 (by decide)).1
    | ⟨3, _⟩ => simp [isolate012, Vec4.get_set_same]
  · intro c hact
    match c with
    | ⟨0, _⟩ => simpa [isolate012, Vec4.get_set_of_ne] using (hC 0 (by decide)).2
    | ⟨1, _⟩ => simpa [isolate012, Vec4.get_set_of_ne] using (hC 1 (by decide)).2
    | ⟨2, _⟩ => simpa [isolate012, Vec4.get_set_of_ne] using (hC 2 (by decide)).2
    | ⟨3, _⟩ => simp at hact
  · intro c hdis
    match c with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp at hdis
    | ⟨3, _⟩ => simp [isolate012, Vec4.get_set_same]
  · rw [targetImemsLoaded_x25519_3bio_iff] at hIm ⊢
    exact ⟨by simpa [isolate012, Vec4.get_set_of_ne _ (by decide : (3 : CoreId) ≠ 0)] using hIm.1,
      by simpa [isolate012, Vec4.get_set_of_ne _ (by decide : (3 : CoreId) ≠ 1)] using hIm.2.1,
      by simpa [isolate012, Vec4.get_set_of_ne _ (by decide : (3 : CoreId) ≠ 2)] using hIm.2.2⟩

private theorem stepCore_eq_quantum_false' (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv)
    (h1 : (stepCore cid c sh { quantum := false, clkCount := env.clkCount }).2.2 ≠
      .blocked .quantum)
    (h2 : (stepCore cid c sh { quantum := false, clkCount := env.clkCount }).2.2 ≠
      .blockedWriteback .quantum) :
    stepCore cid c sh env = stepCore cid c sh { quantum := false, clkCount := env.clkCount } := by
  rcases env with ⟨q, clk⟩
  cases q
  · rfl
  · dsimp only at h1 h2 ⊢
    unfold stepCore at h1 h2 ⊢
    cases ht : c.trapped
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      cases hpw : c.pendingWb with
      | some wb =>
        simp only [hpw] at h1 h2 ⊢
        cases hrd : wb.rd <;> simp only [checkWriteBlock, hrd] at h1 ⊢
        exact absurd rfl h1
      | none =>
        simp only [hpw] at h1 h2 ⊢
        cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
        | none => rfl
        | some d =>
          simp only [hdec] at h1 h2 ⊢
          have hqr : bioQuantaRd d = false := by
            cases hq : bioQuantaRd d
            · rfl
            · simp [checkReadBlock, hq] at h1
          rw [show checkReadBlock c sh { quantum := true, clkCount := clk } d =
              checkReadBlock c sh { quantum := false, clkCount := clk } d by
            simp [checkReadBlock, hqr]]
          cases hrb : checkReadBlock c sh { quantum := false, clkCount := clk } d with
          | some _ => rfl
          | none =>
            simp only [hrb] at h1 h2 ⊢
            rw [show buildKrakenEvalRegs cid c sh { quantum := true, clkCount := clk } d =
                buildKrakenEvalRegs cid c sh { quantum := false, clkCount := clk } d by
              unfold buildKrakenEvalRegs
              have hr : ∀ r, readBioReg cid c sh { quantum := true, clkCount := clk } r =
                  readBioReg cid c sh { quantum := false, clkCount := clk } r := fun r => by
                cases r <;> rfl
              simp [hr]]
            cases hdp : execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
                (buildKrakenEvalRegs cid c sh { quantum := false, clkCount := clk } d)
                (c.pc &&& ~~~1#32) d with
            | none => rfl
            | some res =>
              rcases res with ⟨nextPc, wbVal?, shM⟩
              simp only [hdp] at h1 h2 ⊢
              cases hrd : d.rd with
              | none => rfl
              | some rd =>
                cases hwb : wbVal? with
                | none => rfl
                | some wdata =>
                  simp only [hrd, hwb] at h1 h2 ⊢
                  cases rd <;> simp only [checkWriteBlock] at h1 h2 ⊢
                  cases hs : hasSideEffectOrVolatileRead d <;> simp [hs] at h1 h2
    · rfl

private theorem isolate012_feedX25519Inputs (inp : List W32 × List W32) (s : BioSystem) :
    isolate012 (feedX25519Inputs inp s) = feedX25519Inputs inp (isolate012 s) := by
  have hPush : ∀ (b : BioSystem) (fid : FifoId) (ws : List W32),
      isolate012 (hostPushFifoWords b fid ws) = hostPushFifoWords (isolate012 b) fid ws := by
    intro b fid ws
    induction ws generalizing b with
    | nil => rfl
    | cons w rest ih => exact ih _
  unfold feedX25519Inputs
  rw [hPush, hPush]

/-! ## 3. Public Zero-Kraken-TCB Theorems for Cluster `012` (`X25519_3Bio`) -/

@[expose] public section

theorem x25519DmaInv012_eq012 {kW uW : List (BitVec 32)} {s₁ s₂ : BioSystem}
    (h012 : DmaStateEq012 s₁ s₂) (h : X25519DmaInv012 kW uW s₁) :
    X25519DmaInv012 kW uW s₂ := by
  rcases h with ⟨bio0, clk0, clk1, p0, p1, p2, hm⟩
  exact ⟨bio0, clk0, clk1, p0, p1, p2,
    kahnMatches_viewEq' (isolate012_eq_of_dmaStateEq012 h012) hm⟩

theorem x25519DmaInv012_init {kW uW : List (BitVec 32)} {s : BioSystem}
    (hk : kW.length = 8) (hu : uW.length = 8) (hR : X25519DmaReady012 s) :
    X25519DmaInv012 kW uW (feedX25519Inputs (kW, uW) s) := by
  show x25519KahnRun3.Inv (kW, uW) (isolate012 (feedX25519Inputs (kW, uW) s))
  rw [isolate012_feedX25519Inputs]
  exact ⟨isolate012 s, 0#30, 0#30, 0, 0, 0,
    kahnMatches_init' x25519KahnRun3 hk hu (x25519_ready_isolate012 hR)⟩

theorem x25519DmaInv012_imems {kW uW : List (BitVec 32)} {s : BioSystem}
    (h : X25519DmaInv012 kW uW s) : TargetImemsLoaded .x25519_3bio s.shared.imems := by
  rcases h with ⟨_, _, _, _, _, _, hm⟩
  have h1 : TargetImemsLoaded .x25519_3bio (isolate012 s).shared.imems :=
    hm.2.2.2.2.2.2.2.2.2.1
  rw [targetImemsLoaded_x25519_3bio_iff] at h1 ⊢
  have hIso := dmaStateEq012_isolate012 s
  exact ⟨hIso.2.2.1 0 (by decide) ▸ h1.1, hIso.2.2.1 1 (by decide) ▸ h1.2.1,
    hIso.2.2.1 2 (by decide) ▸ h1.2.2⟩

theorem x25519DmaInv012_done_exact {kW uW : List (BitVec 32)} {s : BioSystem}
    (h : X25519DmaInv012 kW uW s) (htr : (s.cores.get 0).trapped = true) :
    X25519DmaDone012 kW uW s := by
  have hIso := dmaStateEq012_isolate012 s
  let spec := x25519KahnRun3.toMultiCoreSpec x25519KahnRun3_lastPc
  have hKInv : spec.KInv (kW, uW) (isolate012 s) :=
    (x25519KahnRun3.toMultiCoreSpec_KInv x25519KahnRun3_lastPc).symm ▸ h
  have hDoneIso : spec.KDone (isolate012 s) := by
    rw [x25519KahnRun3.toMultiCoreSpec_KDone x25519KahnRun3_lastPc]
    simpa [KahnDone3, hIso.1 0 (by decide)] using htr
  have hOut := spec.done_exact_output (kW, uW) (isolate012 s) hKInv hDoneIso
  exact ⟨htr, hIso.2.2.2.1 ▸ hOut.1, hIso.2.2.2.1 ▸ hOut.2.2⟩

theorem x25519DmaInv012_no_pre_done_traps {kW uW : List (BitVec 32)} {s : BioSystem}
    (h : X25519DmaInv012 kW uW s) (hnt : (s.cores.get 0).trapped = false) :
    ∀ cid : CoreId, cid ≠ 3 → (s.cores.get cid).trapped = false := by
  intro cid hc3
  by_cases h0 : cid = 0
  · subst h0
    exact hnt
  · have hntIso := x25519KahnRun3.nonCore0_untrapped h h0
    simpa [← (dmaStateEq012_isolate012 s).1 cid hc3] using hntIso

theorem x25519_dma012_confined {kW uW : List (BitVec 32)} {s : BioSystem}
    (h : X25519DmaInv012 kW uW s) :
    ∀ cid : CoreId, cid ≠ 3 →
      Dma012StepConfined cid s ∧ NoQuantumAccess cid (s.cores.get cid) s.shared := by
  rcases h with ⟨bio0, clk0, clk1, p0, p1, p2, hm⟩
  intro cid hc3
  have hFull := kahnMatches_coreStep_full hm hc3
  exact ⟨hFull.2.2.1, hFull.2.2.2.1⟩

theorem x25519_dma012_step_preserves {kW uW : List (BitVec 32)} {s : BioSystem} {ev : BioEvent}
    (h : X25519DmaInv012 kW uW s) (hev : isCore012Step ev) :
    X25519DmaInv012 kW uW (stepSystem s ev).1 := by
  rcases hev with ⟨cid, clk, hc3, rfl⟩
  rcases h with ⟨bio0, clk0, clk1, p0, p1, p2, hm⟩
  obtain ⟨_, _, _, _, hClk⟩ := kahnMatches_coreStep_full hm hc3
  obtain ⟨_, clk0', clk1', hm'⟩ := hClk clk
  exact ⟨bio0, clk0', clk1', (x25519NextProg cid p0 p1 p2).1,
    (x25519NextProg cid p0 p1 p2).2.1, (x25519NextProg cid p0 p1 p2).2.2, hm'⟩

/-- **Cluster `012` Hardware Contention-Freedom (`x25519_dma012_contention_free`):**
Proves `PriorityDemuxRaceFree` (`x28`/`x29`) and 4-FIFO `FifoSingleWriterReaderFree` across
Cores `0..2` and ALL 4 FIFOs `0..3` at every reachable `X25519DmaInv012` state. -/
theorem x25519_dma012_contention_free {kW uW : List (BitVec 32)} {s : BioSystem}
    (h : X25519DmaInv012 kW uW s) :
    ((∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvSet c₁ s → CoreWritesEvSet c₂ s → c₁ = c₂) ∧
     (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvClr c₁ s → CoreWritesEvClr c₂ s → c₁ = c₂)) ∧
    (∀ f : FifoId,
     (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesFifo c₁ f s → CoreWritesFifo c₂ f s → c₁ = c₂) ∧
     (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreReadsFifo c₁ f s → CoreReadsFifo c₂ f s → c₁ = c₂)) := by
  have hImLd := x25519DmaInv012_imems h
  rcases h with ⟨_, _, _, _, _, _, hm⟩
  exact kahnMatches_contention_free hm hImLd

/-- **Universal-Schedule Cluster `012` Constant-Time (`x25519_dma012_universal_ct`):**
For ANY two secret 8-word `(k₁, u₁)` and `(k₂, u₂)` and ANY Cluster `012` schedule `evs`,
every active core `cid ∈ {0, 1, 2}` emits the EXACT SAME `(pc, bdmaBusAddr?, status)` trace
(`bioBdmaObsTrace`) AND the EXACT SAME `corePcTrace`. -/
theorem x25519_dma012_universal_ct {k₁ u₁ k₂ u₂ : List (BitVec 32)} {s₁ s₂ : BioSystem}
    (hk₁ : k₁.length = 8) (hu₁ : u₁.length = 8) (hk₂ : k₂.length = 8) (hu₂ : u₂.length = 8)
    (hR₁ : X25519DmaReady012 s₁) (hR₂ : X25519DmaReady012 s₂)
    (evs : List BioEvent) (hevs : ∀ ev ∈ evs, isCore012Step ev) :
    ∀ cid : CoreId, cid ≠ 3 →
      bioBdmaObsTrace cid (feedX25519Inputs (k₁, u₁) s₁) evs =
        bioBdmaObsTrace cid (feedX25519Inputs (k₂, u₂) s₂) evs ∧
      corePcTrace cid (feedX25519Inputs (k₁, u₁) s₁) evs =
        corePcTrace cid (feedX25519Inputs (k₂, u₂) s₂) evs := by
  have hGen : ∀ (es : List BioEvent) (p0 p1 p2 : Nat)
      (a b : BioSystem) (bio0₁ bio0₂ : BioSystem) (c0₁ c1₁ c0₂ c1₂ : BitVec 30),
      (∀ ev ∈ es, isCore012Step ev) →
      KahnMatches x25519KahnRun3 (k₁, u₁) bio0₁ c0₁ c1₁ p0 p1 p2 (isolate012 a) →
      KahnMatches x25519KahnRun3 (k₂, u₂) bio0₂ c0₂ c1₂ p0 p1 p2 (isolate012 b) →
      ∀ cid : CoreId, cid ≠ 3 →
        bioBdmaObsTrace cid a es = bioBdmaObsTrace cid b es ∧
        corePcTrace cid a es = corePcTrace cid b es := by
    intro es
    induction es with
    | nil =>
      intro p0 p1 p2 a b _ _ _ _ _ _ _ hm₁ hm₂ cid hc3
      have h1 := (kahnMatches_coreStep_full hm₁ hc3).2.1
      have h2 := (kahnMatches_coreStep_full hm₂ hc3).2.1
      simp [bioBdmaObsTrace, corePcTrace, h1, h2]
    | cons ev rest ih =>
      intro p0 p1 p2 a b bio0₁ bio0₂ c0₁ c1₁ c0₂ c1₂ hes hm₁ hm₂ cid hc3
      obtain ⟨cEv, clk, hcEv3, rfl⟩ := hes ev (List.mem_cons_self ..)
      have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
      have hFull₁ := kahnMatches_coreStep_full hm₁ hcEv3
      have hFull₂ := kahnMatches_coreStep_full hm₂ hcEv3
      obtain ⟨hObs₁, c0₁', c1₁', hm₁'⟩ := hFull₁.2.2.2.2 clk
      obtain ⟨hObs₂, c0₂', c1₂', hm₂'⟩ := hFull₂.2.2.2.2 clk
      have hPcA := (kahnMatches_coreStep_full hm₁ hc3).2.1
      have hPcB := (kahnMatches_coreStep_full hm₂ hc3).2.1
      obtain ⟨hIhObs, hIhPc⟩ := ih _ _ _ (stepSystem a (.coreStep cEv clk)).1
        (stepSystem b (.coreStep cEv clk)).1 bio0₁ bio0₂ c0₁' c1₁' c0₂' c1₂'
        hRest hm₁' hm₂' cid hc3
      refine ⟨?_, ?_⟩
      · simp only [bioBdmaObsTrace]
        by_cases hcc : cEv = cid
        · subst hcc
          simp only [beq_self_eq_true, ↓reduceIte, hObs₁, hObs₂, hIhObs]
        · simp only [beq_eq_false_iff_ne.mpr hcc, Bool.false_eq_true, ↓reduceIte, hIhObs]
      · simp only [corePcTrace, hPcA, hPcB, hIhPc]
  have hm0₁ : KahnMatches x25519KahnRun3 (k₁, u₁) (isolate012 s₁) 0#30 0#30 0 0 0
      (isolate012 (feedX25519Inputs (k₁, u₁) s₁)) := by
    rw [isolate012_feedX25519Inputs]
    exact kahnMatches_init' x25519KahnRun3 hk₁ hu₁ (x25519_ready_isolate012 hR₁)
  have hm0₂ : KahnMatches x25519KahnRun3 (k₂, u₂) (isolate012 s₂) 0#30 0#30 0 0 0
      (isolate012 (feedX25519Inputs (k₂, u₂) s₂)) := by
    rw [isolate012_feedX25519Inputs]
    exact kahnMatches_init' x25519KahnRun3 hk₂ hu₂ (x25519_ready_isolate012 hR₂)
  exact hGen evs 0 0 0 _ _ _ _ 0#30 0#30 0#30 0#30 hevs hm0₁ hm0₂

end

public section

/-- **Cluster `012` Liveness Spec (`x25519_dma012_liveness`):**
Constructs `DmaClusterLivenessSpec012` for `X25519_3Bio` using `x25519DmaRank` +
`x25519KahnRun3.sk.kahn_progress` for direct composition into `dma3Plus1_coreFair_liveness_compose`.
-/
noncomputable def x25519_dma012_liveness (kW uW : List (BitVec 32)) :
    DmaClusterLivenessSpec012 isCore012Step (X25519DmaInv012 kW uW) where
  Done := X25519DmaDone012 kW uW
  rank := x25519DmaRank kW uW
  ReadyCore := fun c s =>
    ∃ bio0 clk0 clk1 q0 q1 q2,
      KahnMatches x25519KahnRun3 (kW, uW) bio0 clk0 clk1 q0 q1 q2 (isolate012 s) ∧
      (x25519KahnRun3.sk.tags0.length - q0) + (x25519KahnRun3.sk.tags1.length - q1) +
        (x25519KahnRun3.sk.tags2.length - q2) = x25519DmaRank kW uW s ∧
      match c.val with
      | 0 => ∃ h : q0 < x25519KahnRun3.sk.tags0.length,
          kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1 x25519KahnRun3.sk.tags2
            q0 q1 q2 (x25519KahnRun3.sk.tags0[q0]'h)
      | 1 => ∃ h : q1 < x25519KahnRun3.sk.tags1.length,
          kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1 x25519KahnRun3.sk.tags2
            q0 q1 q2 (x25519KahnRun3.sk.tags1[q1]'h)
      | 2 => ∃ h : q2 < x25519KahnRun3.sk.tags2.length,
          kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1 x25519KahnRun3.sk.tags2
            q0 q1 q2 (x25519KahnRun3.sk.tags2[q2]'h)
      | _ => False
  rank_eq012 := fun s₁ s₂ h012 => by
    have hv := isolate012_eq_of_dmaStateEq012 h012
    have hEq : x25519RankPred kW uW (isolate012 s₁) = x25519RankPred kW uW (isolate012 s₂) := by
      funext r
      exact propext
        ⟨fun ⟨b0, c0, c1, p0, p1, p2, hm, hr⟩ =>
           ⟨b0, c0, c1, p0, p1, p2, kahnMatches_viewEq' hv hm, hr⟩,
         fun ⟨b0, c0, c1, p0, p1, p2, hm, hr⟩ =>
           ⟨b0, c0, c1, p0, p1, p2, kahnMatches_viewEq' hv.symm hm, hr⟩⟩
    simp [x25519DmaRank, hEq]
  done_eq012 := fun s₁ s₂ h012 ⟨h0, h2, h3⟩ =>
    ⟨h012.1 0 (by decide) ▸ h0, h012.2.2.2.1 ▸ h2, h012.2.2.2.1 ▸ h3⟩
  ready_eq012 := fun _ s₁ s₂ h012 ⟨b0, c0, c1, q0, q1, q2, hm, hr, hen⟩ => by
    have hv := isolate012_eq_of_dmaStateEq012 h012
    have hRankEq : x25519DmaRank kW uW s₁ = x25519DmaRank kW uW s₂ := by
      have hEq : x25519RankPred kW uW (isolate012 s₁) = x25519RankPred kW uW (isolate012 s₂) := by
        funext r
        exact propext
          ⟨fun ⟨a0, x0, x1, u0, u1, u2, h, h'⟩ =>
             ⟨a0, x0, x1, u0, u1, u2, kahnMatches_viewEq' hv h, h'⟩,
           fun ⟨a0, x0, x1, u0, u1, u2, h, h'⟩ =>
             ⟨a0, x0, x1, u0, u1, u2, kahnMatches_viewEq' hv.symm h, h'⟩⟩
      simp [x25519DmaRank, hEq]
    exact ⟨b0, c0, c1, q0, q1, q2, kahnMatches_viewEq' hv hm, hr.trans hRankEq, hen⟩
  done_of_zero := fun s hInv hz => by
    rcases hInv with ⟨b0, c0, c1, p0, p1, p2, hm⟩
    obtain ⟨b0', c0', c1', q0, q1, q2, hm', hrEq⟩ :=
      dmaLeastNat_spec (P := x25519RankPred kW uW (isolate012 s))
        ⟨_, b0, c0, c1, p0, p1, p2, hm, rfl⟩
    have hBnd := x25519KahnRun3.sk.hBounds q0 q1 q2 hm'.2.2.2.1
    change dmaLeastNat _ = 0 at hz
    have hq0 : q0 = x25519KahnRun3.sk.tags0.length := by omega
    have htr := ((core0At_stepSpec x25519KahnRun3_lastPc hm'.2.2.2.2.1 hBnd.1).1 hq0).1
    rw [← (dmaStateEq012_isolate012 s).1 0 (by decide)] at htr
    exact x25519DmaInv012_done_exact ⟨b0', c0', c1', q0, q1, q2, hm'⟩ htr
  rank_noninc := fun s ev hInv hev => by
    rcases hev with ⟨cid, clk, hc3, rfl⟩
    rcases hInv with ⟨b0, c0, c1, p0, p1, p2, hm⟩
    obtain ⟨b0', c0', c1', q0, q1, q2, hm', hrEq⟩ :=
      dmaLeastNat_spec (P := x25519RankPred kW uW (isolate012 s))
        ⟨_, b0, c0, c1, p0, p1, p2, hm, rfl⟩
    obtain ⟨_, _, _, _, hClk⟩ := kahnMatches_coreStep_full hm' hc3
    obtain ⟨_, c0'', c1'', hm''⟩ := hClk clk
    have hLe := dmaLeastNat_min (P := x25519RankPred kW uW
      (isolate012 (stepSystem s (.coreStep cid clk)).1))
      ⟨b0', c0'', c1'', (x25519NextProg cid q0 q1 q2).1,
        (x25519NextProg cid q0 q1 q2).2.1, (x25519NextProg cid q0 q1 q2).2.2, hm'', rfl⟩
    have hBnd := x25519KahnRun3.sk.hBounds q0 q1 q2 hm'.2.2.2.1
    have hProgLe : (x25519KahnRun3.sk.tags0.length - (x25519NextProg cid q0 q1 q2).1) +
        (x25519KahnRun3.sk.tags1.length - (x25519NextProg cid q0 q1 q2).2.1) +
        (x25519KahnRun3.sk.tags2.length - (x25519NextProg cid q0 q1 q2).2.2) ≤
        (x25519KahnRun3.sk.tags0.length - q0) + (x25519KahnRun3.sk.tags1.length - q1) +
        (x25519KahnRun3.sk.tags2.length - q2) := by
      unfold x25519NextProg
      rcases cid with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
      · by_cases hp : q0 < x25519KahnRun3.sk.tags0.length
        · by_cases he : kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
              x25519KahnRun3.sk.tags2 q0 q1 q2 (x25519KahnRun3.sk.tags0[q0]'hp) <;>
            (simp only [hp, he, ↓reduceDIte, ↓reduceIte]
             omega)
        · simp only [hp, ↓reduceDIte]
          omega
      · by_cases hp : q1 < x25519KahnRun3.sk.tags1.length
        · by_cases he : kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
              x25519KahnRun3.sk.tags2 q0 q1 q2 (x25519KahnRun3.sk.tags1[q1]'hp) <;>
            (simp only [hp, he, ↓reduceDIte, ↓reduceIte]
             omega)
        · simp only [hp, ↓reduceDIte]
          omega
      · by_cases hp : q2 < x25519KahnRun3.sk.tags2.length
        · by_cases he : kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
              x25519KahnRun3.sk.tags2 q0 q1 q2 (x25519KahnRun3.sk.tags2[q2]'hp) <;>
            (simp only [hp, he, ↓reduceDIte, ↓reduceIte]
             omega)
        · simp only [hp, ↓reduceDIte]
          omega
      · exact absurd rfl hc3
    change dmaLeastNat _ ≤ dmaLeastNat _
    omega
  exists_ready := fun s hInv hPos => by
    rcases hInv with ⟨b0, c0, c1, p0, p1, p2, hm⟩
    obtain ⟨b0', c0', c1', q0, q1, q2, hm', hrEq⟩ :=
      dmaLeastNat_spec (P := x25519RankPred kW uW (isolate012 s))
        ⟨_, b0, c0, c1, p0, p1, p2, hm, rfl⟩
    have hRem : q0 < x25519KahnRun3.sk.tags0.length ∨ q1 < x25519KahnRun3.sk.tags1.length ∨
        q2 < x25519KahnRun3.sk.tags2.length := by
      change 0 < dmaLeastNat _ at hPos
      omega
    rcases x25519KahnRun3.sk.kahn_progress x25519KahnRun3_waitClrOther hm'.2.2.2.1 hRem with
      ⟨hq0, hEn0⟩ | ⟨hq1, hEn1⟩ | ⟨hq2, hEn2⟩
    · exact ⟨0, by decide, b0', c0', c1', q0, q1, q2, hm', hrEq.symm, hq0, hEn0⟩
    · exact ⟨1, by decide, b0', c0', c1', q0, q1, q2, hm', hrEq.symm, hq1, hEn1⟩
    · exact ⟨2, by decide, b0', c0', c1', q0, q1, q2, hm', hrEq.symm, hq2, hEn2⟩
  ready_persist := fun c s ev _ ⟨b0', c0', c1', q0, q1, q2, hm', hrEq, hEn⟩ hev hSame => by
    rcases hev with ⟨cid, clk, hc3, rfl⟩
    have hBnd := x25519KahnRun3.sk.hBounds q0 q1 q2 hm'.2.2.2.1
    obtain ⟨_, _, _, _, hClk⟩ := kahnMatches_coreStep_full hm' hc3
    obtain ⟨_, c0'', c1'', hm''⟩ := hClk clk
    have hSameProg : x25519NextProg cid q0 q1 q2 = (q0, q1, q2) := by
      have hLe := dmaLeastNat_min (P := x25519RankPred kW uW
        (isolate012 (stepSystem s (.coreStep cid clk)).1))
        ⟨b0', c0'', c1'', (x25519NextProg cid q0 q1 q2).1,
          (x25519NextProg cid q0 q1 q2).2.1, (x25519NextProg cid q0 q1 q2).2.2, hm'', rfl⟩
      change dmaLeastNat _ = dmaLeastNat _ at hSame
      change _ = dmaLeastNat _ at hrEq
      unfold x25519NextProg at hLe ⊢
      rcases cid with ⟨_ | _ | _ | _ | _, _⟩ <;> try omega
      · by_cases hp : q0 < x25519KahnRun3.sk.tags0.length
        · by_cases he : kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
              x25519KahnRun3.sk.tags2 q0 q1 q2 (x25519KahnRun3.sk.tags0[q0]'hp)
          · simp only [hp, he, ↓reduceDIte, ↓reduceIte] at hLe
            omega
          · simp only [hp, he, ↓reduceDIte, ↓reduceIte]
        · simp only [hp, ↓reduceDIte]
      · by_cases hp : q1 < x25519KahnRun3.sk.tags1.length
        · by_cases he : kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
              x25519KahnRun3.sk.tags2 q0 q1 q2 (x25519KahnRun3.sk.tags1[q1]'hp)
          · simp only [hp, he, ↓reduceDIte, ↓reduceIte] at hLe
            omega
          · simp only [hp, he, ↓reduceDIte, ↓reduceIte]
        · simp only [hp, ↓reduceDIte]
      · by_cases hp : q2 < x25519KahnRun3.sk.tags2.length
        · by_cases he : kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
              x25519KahnRun3.sk.tags2 q0 q1 q2 (x25519KahnRun3.sk.tags2[q2]'hp)
          · simp only [hp, he, ↓reduceDIte, ↓reduceIte] at hLe
            omega
          · simp only [hp, he, ↓reduceDIte, ↓reduceIte]
        · simp only [hp, ↓reduceDIte]
      · exact absurd rfl hc3
    have h1 : (x25519NextProg cid q0 q1 q2).1 = q0 := congrArg Prod.fst hSameProg
    have h2 : (x25519NextProg cid q0 q1 q2).2.1 = q1 :=
      congrArg (fun x => x.2.1) hSameProg
    have h3 : (x25519NextProg cid q0 q1 q2).2.2 = q2 :=
      congrArg (fun x => x.2.2) hSameProg
    change KahnMatches x25519KahnRun3 (kW, uW) b0' c0'' c1''
      (x25519NextProg cid q0 q1 q2).1 (x25519NextProg cid q0 q1 q2).2.1
      (x25519NextProg cid q0 q1 q2).2.2 _ at hm''
    rw [h1, h2, h3] at hm''
    exact ⟨b0', c0'', c1'', q0, q1, q2, hm'', hrEq.trans hSame.symm, hEn⟩
  ready_dec := fun c s clk _ ⟨b0', c0', c1', q0, q1, q2, hm', hrEq, hEn⟩ => by
    have hc3 : c ≠ 3 := by
      intro h3
      subst h3
      exact hEn
    obtain ⟨_, _, _, _, hClk⟩ := kahnMatches_coreStep_full hm' hc3
    obtain ⟨_, c0'', c1'', hm''⟩ := hClk clk
    have hLe := dmaLeastNat_min (P := x25519RankPred kW uW
      (isolate012 (stepSystem s (.coreStep c clk)).1))
      ⟨b0', c0'', c1'', (x25519NextProg c q0 q1 q2).1,
        (x25519NextProg c q0 q1 q2).2.1, (x25519NextProg c q0 q1 q2).2.2, hm'', rfl⟩
    have hDec : (x25519KahnRun3.sk.tags0.length - (x25519NextProg c q0 q1 q2).1) +
        (x25519KahnRun3.sk.tags1.length - (x25519NextProg c q0 q1 q2).2.1) +
        (x25519KahnRun3.sk.tags2.length - (x25519NextProg c q0 q1 q2).2.2) <
        (x25519KahnRun3.sk.tags0.length - q0) + (x25519KahnRun3.sk.tags1.length - q1) +
        (x25519KahnRun3.sk.tags2.length - q2) := by
      rcases c with ⟨_ | _ | _ | _ | _, _⟩
      · rcases hEn with ⟨hq0, he0⟩
        simp only [x25519NextProg, hq0, he0, ↓reduceDIte, ↓reduceIte]
        omega
      · rcases hEn with ⟨hq1, he1⟩
        simp only [x25519NextProg, hq1, he1, ↓reduceDIte, ↓reduceIte]
        omega
      · rcases hEn with ⟨hq2, he2⟩
        simp only [x25519NextProg, hq2, he2, ↓reduceDIte, ↓reduceIte]
        omega
      · exact False.elim hEn
      · omega
    change dmaLeastNat _ < dmaLeastNat _
    change _ = dmaLeastNat _ at hrEq
    omega

theorem x25519_dma012_liveness_Done (kW uW : List (BitVec 32)) :
    (x25519_dma012_liveness kW uW).Done = X25519DmaDone012 kW uW := by
  rfl

end

@[expose] public section

/-- Constructive `.coreStep`-only Cluster `012` wave schedule reaching `X25519DmaDone012`. -/
theorem x25519_dma012_wave_reaches_done {kW uW : List (BitVec 32)} {s : BioSystem}
    (hk : kW.length = 8) (hu : uW.length = 8) (hR : X25519DmaReady012 s) :
    ∃ evs : List BioEvent,
      (∀ ev ∈ evs, isCore012Step ev) ∧
      X25519DmaDone012 kW uW (runTrace (feedX25519Inputs (kW, uW) s) evs) := by
  let spec := x25519KahnRun3.toMultiCoreSpec x25519KahnRun3_lastPc
  let evs0 := spec.waveEvs
  let evs := evs0.filter (isDmaEvent012 true)
  have hEvsCore : ∀ ev ∈ evs, isCore012Step ev := by
    intro ev he
    have ⟨h0, hf⟩ := List.mem_filter.mp he
    obtain ⟨cid, clk, rfl⟩ := spec.wave_only_coreStep ev h0
    refine ⟨cid, clk, ?_, rfl⟩
    simpa [isDmaEvent012] using hf
  have hIsoTrace : ∀ (es : List BioEvent) (a b : BioSystem),
      (∀ ev ∈ es, ∃ cid clk, ev = .coreStep cid clk) →
      X25519DmaInv012 kW uW a → DmaStateEq012 a b → b.coreEnabled.get 3 = false →
      DmaStateEq012 (runTrace a (es.filter (isDmaEvent012 true))) (runTrace b es) := by
    intro es
    induction es with
    | nil =>
      intro a b _ _ hEq _
      exact hEq
    | cons ev rest ih =>
      intro a b hes hInv hEq hDis
      obtain ⟨cid, clk, rfl⟩ := hes ev (List.mem_cons_self ..)
      have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
      by_cases hc3 : cid = 3
      · subst hc3
        have hStep3 : (stepSystem b (.coreStep 3 clk)).1 = b := by
          simp [stepSystem, hDis]
        simp only [List.filter_cons, isDmaEvent012, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, runTrace, List.foldl_cons, hStep3]
        exact ih a b hRest hInv hEq hDis
      · have hF : isDmaEvent012 true (.coreStep cid clk) = true := by
          simp [isDmaEvent012, hc3]
        simp only [List.filter_cons, hF, ↓reduceIte, runTrace, List.foldl_cons]
        have hConf := (x25519_dma012_confined hInv cid hc3).1
        have hStep012 : DmaStateEq012 (stepSystem a (.coreStep cid clk)).1
            (stepSystem b (.coreStep cid clk)).1 :=
          (hConf b clk hEq).2.2.2.1
        have hInv' := x25519_dma012_step_preserves hInv ⟨cid, clk, hc3, rfl⟩
        have hDis' : (stepSystem b (.coreStep cid clk)).1.coreEnabled.get 3 = false := by
          unfold stepSystem
          dsimp only
          split <;> exact hDis
        exact ih _ _ hRest hInv' hStep012 hDis'
  have hInv0 := x25519DmaInv012_init hk hu hR
  have hEqEnd := hIsoTrace evs0 (feedX25519Inputs (kW, uW) s)
    (isolate012 (feedX25519Inputs (kW, uW) s)) spec.wave_only_coreStep hInv0
    (dmaStateEq012_isolate012 _) (by simp [isolate012, Vec4.get_set_same])
  have hDoneIso :
      ((runTrace (feedX25519Inputs (kW, uW) (isolate012 s)) evs0).cores.get 0).trapped = true := by
    have h := spec.wave_reaches_done (kW, uW) (isolate012 s) ⟨hk, hu⟩
      (x25519_ready_isolate012 hR)
    have hKDone : spec.KDone = KahnDone3 :=
      x25519KahnRun3.toMultiCoreSpec_KDone x25519KahnRun3_lastPc
    rw [hKDone] at h
    exact h
  have hTrEnd : ((runTrace (feedX25519Inputs (kW, uW) s) evs).cores.get 0).trapped = true := by
    rw [isolate012_feedX25519Inputs] at hEqEnd
    have h0 := hEqEnd.1 0 (by decide)
    rw [h0]
    exact hDoneIso
  have hInvEnd : X25519DmaInv012 kW uW (runTrace (feedX25519Inputs (kW, uW) s) evs) := by
    have hPres : ∀ (es : List BioEvent) (a : BioSystem),
        (∀ ev ∈ es, isCore012Step ev) → X25519DmaInv012 kW uW a →
        X25519DmaInv012 kW uW (runTrace a es) := by
      intro es
      induction es with
      | nil => exact fun _ _ h => h
      | cons e rest ih =>
        intro a he h
        exact ih _ (fun x hx => he x (List.mem_cons_of_mem _ hx))
          (x25519_dma012_step_preserves h (he e (List.mem_cons_self ..)))
    exact hPres evs _ hEvsCore hInv0
  exact ⟨evs, hEvsCore, x25519DmaInv012_done_exact hInvEnd hTrEnd⟩

/-- **Fabricated 1,202-FF Quartz `qPicoRv32` Core Lift on Any 4-Core `X25519DmaInv012` State
(`x25519_dma012_qPicoRv32_core_lift`):**
Lifts fabricated `qPicoRv32` RTL streaming execution (`runPicoCoreStream`) onto any Cluster `012`
core `cid ∈ {0, 1, 2}` directly on a live 4-core `BioSystem` `s` satisfying `X25519DmaInv012`,
preserving ALL 3 X25519 IMEMs, Core 3's entire DMA/IMEM state (`DmaStateEq3`), `NoQuantumAccess`,
and exact RFC 7748 output upon Core 0 halt. ZERO Kraken types in the signature! -/
theorem x25519_dma012_qPicoRv32_core_lift (cid : CoreId) (hc3 : cid ≠ 3)
    {kW uW : List (BitVec 32)} {s : BioSystem} (hInv : X25519DmaInv012 kW uW s)
    (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q₀ (s.cores.get cid) s.shared)
    (hPre : ∀ c sh t, X25519_3BioCoreReach cid (s.cores.get cid) s.shared c sh →
      StepPrecondStream cid c sh (envs t)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (c' : BioCoreState) (sh' : BioSharedState),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps cid (s.cores.get cid) s.shared stepEnvs = (c', sh') ∧
      runPicoCoreStream cid q₀ s.shared envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧
      TargetImemsLoaded .x25519_3bio sh'.imems ∧
      DmaStateEq3 s { s with cores := s.cores.set cid c', shared := sh' } ∧
      NoQuantumAccess cid c' sh' ∧
      (c'.trapped = true →
        cid = 0 ∧
        (sh'.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
        (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  have hStepOne : ∀ (b : BioSystem) (e : BioCoreEnv), X25519DmaInv012 kW uW b →
      let (c1, sh1, _) := stepCore cid (b.cores.get cid) b.shared e
      X25519DmaInv012 kW uW { b with cores := b.cores.set cid c1, shared := sh1 } ∧
      DmaStateEq3 b { b with cores := b.cores.set cid c1, shared := sh1 } := by
    intro b e hb
    have hNq := (x25519_dma012_confined hb cid hc3).2
    have hConf := (x25519_dma012_confined hb cid hc3).1
    have hEn : b.coreEnabled.get cid = true := by
      rcases hb with ⟨_, _, _, _, _, _, hm⟩
      exact (kahnMatches_coreStep_full hm hc3).1
    have hNoQClk :
        (stepCore cid (b.cores.get cid) b.shared
          { quantum := false, clkCount := e.clkCount }).2.2 ≠ .blocked .quantum ∧
        (stepCore cid (b.cores.get cid) b.shared
          { quantum := false, clkCount := e.clkCount }).2.2 ≠ .blockedWriteback .quantum := by
      have hEq := stepCore_status_gpio_clk_irrel cid (b.cores.get cid) b.shared false 0#30
        e.clkCount b.shared.gpio
      rw [show ({ b.shared with gpio := b.shared.gpio } : BioSharedState) = b.shared from rfl]
        at hEq
      rw [hEq]
      unfold NoQuantumAccess isWaitingQuantum at hNq
      constructor <;> intro h <;> simp [h] at hNq
    have hEqClk : stepCore cid (b.cores.get cid) b.shared e =
        stepCore cid (b.cores.get cid) b.shared { quantum := false, clkCount := e.clkCount } :=
      stepCore_eq_quantum_false' cid (b.cores.get cid) b.shared e hNoQClk.1 hNoQClk.2
    rw [hEqClk]
    have hSys : (stepSystem b (.coreStep cid e.clkCount)).1 =
        let (c1, sh1, _) := stepCore cid (b.cores.get cid) b.shared
          { quantum := false, clkCount := e.clkCount }
        { b with cores := b.cores.set cid c1, shared := sh1 } := by
      simp [stepSystem, hEn]
    have hPres := x25519_dma012_step_preserves hb ⟨cid, e.clkCount, hc3, rfl⟩
    have hFr3 := (hConf b e.clkCount (.refl b)).2.2.2.2.1
    rw [hSys] at hPres hFr3
    exact ⟨hPres, hFr3⟩
  have hStepsPres : ∀ (es : List BioCoreEnv) (b : BioSystem), X25519DmaInv012 kW uW b →
      let (c', sh') := bioCoreSteps cid (b.cores.get cid) b.shared es
      X25519DmaInv012 kW uW { b with cores := b.cores.set cid c', shared := sh' } ∧
      DmaStateEq3 b { b with cores := b.cores.set cid c', shared := sh' } := by
    intro es
    induction es with
    | nil =>
      intro b hb
      simpa [bioCoreSteps, vec4_set_get_same] using ⟨hb, DmaStateEq3.refl b⟩
    | cons e rest ih =>
      intro b hb
      simp only [bioCoreSteps]
      have h1 := hStepOne b e hb
      rcases hsc : stepCore cid (b.cores.get cid) b.shared e with ⟨c1, sh1, _⟩
      rw [hsc] at h1
      let b1 : BioSystem := { b with cores := b.cores.set cid c1, shared := sh1 }
      have h2 := ih b1 h1.1
      have hget : b1.cores.get cid = c1 := Vec4.get_set_same b.cores cid c1
      rw [hget] at h2
      rcases hRes : bioCoreSteps cid c1 sh1 rest with ⟨c', sh'⟩
      rw [hRes] at h2
      dsimp only at h2 ⊢
      exact ⟨by simpa [b1, vec4_set_set_same] using h2.1,
        by simpa [b1, vec4_set_set_same] using h1.2.trans h2.2⟩
  have hInvNext : ∀ c sh tRd tWb, X25519_3BioCoreReach cid (s.cores.get cid) s.shared c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      X25519_3BioCoreReach cid (s.cores.get cid) s.shared c' sh' := by
    rintro c sh tRd tWb ⟨es, hes⟩
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    refine ⟨es ++ [e], ?_⟩
    rw [bioCoreSteps_append, hes]
    rfl
  have hSpec : ∀ stepEnvs : List BioCoreEnv, stepEnvs.length = n →
      let (c', sh') := bioCoreSteps cid (s.cores.get cid) s.shared stepEnvs
      TargetImemsLoaded .x25519_3bio sh'.imems ∧
      DmaStateEq3 s { s with cores := s.cores.set cid c', shared := sh' } ∧
      NoQuantumAccess cid c' sh' ∧
      (c'.trapped = true →
        cid = 0 ∧
        (sh'.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
        (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
    intro stepEnvs _
    have hK := hStepsPres stepEnvs s hInv
    rcases hRes : bioCoreSteps cid (s.cores.get cid) s.shared stepEnvs with ⟨c', sh'⟩
    rw [hRes] at hK
    dsimp only at hK ⊢
    let b' : BioSystem := { s with cores := s.cores.set cid c', shared := sh' }
    refine ⟨x25519DmaInv012_imems hK.1, hK.2,
      by simpa [b', Vec4.get_set_same] using (x25519_dma012_confined hK.1 cid hc3).2,
      fun htr => ?_⟩
    by_cases h0 : cid = 0
    · subst h0
      have hDone := x25519DmaInv012_done_exact hK.1 (by simpa [b', Vec4.get_set_same] using htr)
      exact ⟨rfl, hDone.2.1, hDone.2.2⟩
    · exfalso
      have hnt := x25519KahnRun3.nonCore0_untrapped hK.1 h0
      have hIso := dmaStateEq012_isolate012 b'
      rw [← hIso.1 cid hc3] at hnt
      simp [b', Vec4.get_set_same, htr] at hnt
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    bioCoreSteps_to_qPicoRv32_crypto cid q₀ (s.cores.get cid) s.shared envs readys t0 n
      hlive hrel (X25519_3BioCoreReach cid (s.cores.get cid) s.shared)
      (fun c' sh' => TargetImemsLoaded .x25519_3bio sh'.imems ∧
        DmaStateEq3 s { s with cores := s.cores.set cid c', shared := sh' } ∧
        NoQuantumAccess cid c' sh' ∧
        (c'.trapped = true → cid = 0 ∧
          (sh'.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords kW uW ∧
          (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1))
      ⟨[], rfl⟩ hPre hInvNext hSpec
  rcases hRes : bioCoreSteps cid (s.cores.get cid) s.shared stepEnvs with ⟨c', sh'⟩
  rw [hRes] at hRun hRel' hPost
  exact ⟨K, stepEnvs, q', c', sh', hK, hLen, hAlign, hRes, hRun, hRel',
    hPost.1, hPost.2.1, hPost.2.2.1, hPost.2.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
