/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Core3ClusterBundle
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.EndToEnd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.ThreePlusOneLiveness

/-!
# Live End-to-End `3+1` Composition: `MlDsa3Bio ⊗ Ghash` (`Pqc.MlDsa3Bio.ThreePlusOneGhash`)

Compact live end-to-end validation of `KrakenKit.ParamThreePlusOne` + single-source
`Ghash.Core3ClusterBundle` for BaoWeb's `3+1` BIO partition (Cores `0..2`: 3-BIO ML-DSA
`w5_ovl3_probe`, Core `3`: persistent Shoup-22 BDMA GHASH `ghash_shoup22_dma_c3`):
1. `mldsaOvl3Cluster012Bundle cfg`: `Cluster012Bundle cfg` for **any** `cfg : PartitionCfg3Plus1`.
2. `mldsa_ovl3_ghash_3plus1_all`: one-line instantiation of `compose_with_ghash_core3` (all 8
   `3+1` theorems: projection, `Safely`, contention-freedom, BDMA filter, universal CT, joint
   `AllCoresFair` liveness, reload preservation, and `qPicoRv32` RTL lift).
3. `mldsa_ovl3_ghash_3plus1_init_exists`: constructive joint non-vacuity witness.

Zero Kraken TCB types appear anywhere in any exported signature.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Private `w5_ovl3_probe` Cluster-`012` Discharge Helpers -/

private theorem laneOfCore012 {cid : CoreId} (hc3 : cid ≠ 3) : ∃ c : Lane3, laneCoreId c = cid := by
  rcases coreId_four_cases cid with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact absurd rfl hc3

private theorem lane3_ne_coreId {a b : Lane3} (h : a ≠ b) : laneCoreId a ≠ laneCoreId b :=
  fun heq => h (Fin.ext (congrArg (Fin.val : CoreId → Nat) heq))

private theorem ovl3ProbeCore_no_dev {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (hInv : Ovl3ProbeCoreInv cid c sh) :
    c.trapped = false → c.pendingWb = none →
    ∀ d, bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
      bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30 ∧ bioFifoRdMask d = 0#4 ∧
      (∀ rd, d.rd = some rd →
        rd ≠ .x16 ∧ rd ≠ .x17 ∧ rd ≠ .x18 ∧ rd ≠ .x19 ∧ rd ≠ .x28 ∧ rd ≠ .x29) := by
  rcases hInv with ⟨him, _, ⟨htr, _⟩ | ⟨_, hcases⟩⟩
  · exact fun hnt => absurd (hnt.symm.trans htr) (by decide)
  · intro _ _ d hd
    let sub := Pqc.Subr.MlDsa.w5Ovl3ProbeSubr
    have hcm : bioCodeMatchesImage cid sh sub 0#32 :=
      bioCodeMatchesImage_of_subImageAt
        (mldsa3Bio_codeMatchesImage (by decide : w5_ovl3_probe ∈ allMlDsa3BioImages) him)
        w5_ovl3_templates.2.2.2
    have hCheck : ∀ (off : Nat) (hS : (bioDecode (Kraken.RISCV.readU16LE sub off)
        (Kraken.RISCV.readU16LE sub (off + 2) ++ Kraken.RISCV.readU16LE sub off)).isSome = true),
        off + 4 ≤ sub.size → off % 2 = 0 → c.pc = 0#32 + BitVec.ofNat 32 off →
        let d₀ := (bioDecode (Kraken.RISCV.readU16LE sub off)
          (Kraken.RISCV.readU16LE sub (off + 2) ++ Kraken.RISCV.readU16LE sub off)).get hS
        (bioEventRd d₀ = false ∧ d₀.raddr1 ≠ .x30 ∧ d₀.raddr2 ≠ .x30 ∧ bioFifoRdMask d₀ = 0#4 ∧
         (d₀.rd = some .x11 ∨ d₀.rd = none)) →
        bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30 ∧ bioFifoRdMask d = 0#4 ∧
        (∀ rd, d.rd = some rd →
          rd ≠ .x16 ∧ rd ≠ .x17 ∧ rd ≠ .x18 ∧ rd ≠ .x19 ∧ rd ≠ .x28 ∧ rd ≠ .x29) := by
      intro off hS hlt hev hpc d₀ hok
      rw [hpc, bioDecode_of_code hcm off (by simp [hev]) hlt (by decide)] at hd
      have hEq : d = d₀ := Option.some.inj (hd.symm.trans (Option.some_get hS).symm)
      subst hEq
      refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, fun rd hrd => ?_⟩
      rcases hok.2.2.2.2 with h11 | hNone
      · have h : rd = .x11 := Option.some.inj (hrd.symm.trans h11)
        subst h
        decide
      · rw [hNone] at hrd
        cases hrd
    rcases hcases with hpc | ⟨hpc, _⟩ | ⟨hpc, _⟩ | hpc
    · exact hCheck 0 (by decide) (by decide) (by decide) (hpc.trans (by decide)) (by decide)
    · exact hCheck 4 (by decide) (by decide) (by decide) (hpc.trans (by decide)) (by decide)
    · exact hCheck 8 (by decide) (by decide) (by decide) (hpc.trans (by decide)) (by decide)
    · rw [hpc.trans (show (12#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 12 by decide),
        bioDecode_of_code hcm 12 (by decide) (by decide) (by decide)] at hd
      rw [show bioDecode (Kraken.RISCV.readU16LE sub 12)
        (Kraken.RISCV.readU16LE sub 14 ++ Kraken.RISCV.readU16LE sub 12) = none by decide] at hd
      cases hd

private theorem ovl3ProbeCluster_step_core {s : BioSystem} {c : Lane3} (clk : BitVec 30)
    (hI : Ovl3ProbeClusterInv012 s) :
    let s' := (stepSystem s (.coreStep (laneCoreId c) clk)).1
    Ovl3ProbeClusterInv012 s' ∧ ovl3ProbeClusterRank s' ≤ ovl3ProbeClusterRank s ∧
    ((s.cores.get (laneCoreId c)).trapped = false →
      ovl3ProbeClusterRank s' < ovl3ProbeClusterRank s) ∧
    bioBusObs (laneCoreId c) s clk =
      { ovl3ProbeExpectedObs (s.cores.get (laneCoreId c)).trapped
          (s.cores.get (laneCoreId c)).pc with memAddr? := none } ∧
    ((s'.cores.get (laneCoreId c)).trapped, (s'.cores.get (laneCoreId c)).pc) =
      ovl3ProbeNextState (s.cores.get (laneCoreId c)).trapped (s.cores.get (laneCoreId c)).pc ∧
    (∀ o : CoreId, o ≠ laneCoreId c → s'.cores.get o = s.cores.get o) := by
  have hEn := hI.1 c
  obtain ⟨_, _, hInv', hDec, hTrStay, hNxt, hObs, hFif, _, _, _, _, hOtherIm⟩ :=
    ovl3ProbeCore_step clk (hI.2.2 c)
  rcases hsc : stepCore (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared
      { quantum := false, clkCount := clk } with ⟨c', sh', st'⟩
  rw [hsc] at hInv' hDec hTrStay hNxt hObs hFif hOtherIm
  dsimp only at hInv' hDec hTrStay hNxt hObs hFif hOtherIm
  have hSysEq : (stepSystem s (.coreStep (laneCoreId c) clk)).1 =
      { s with cores := s.cores.set (laneCoreId c) c', shared := sh' } := by
    simp [stepSystem, hEn, hsc]
  have hRankSum :
      ovl3ProbeClusterRank { s with cores := s.cores.set (laneCoreId c) c', shared := sh' } +
        ovl3ProbeCoreRank (s.cores.get (laneCoreId c)) =
      ovl3ProbeClusterRank s + ovl3ProbeCoreRank c' := by
    cases s with
    | mk cs _ _ _ =>
      cases cs
      rcases lane3_three_cases c with rfl | rfl | rfl <;>
        simp [ovl3ProbeClusterRank, laneCoreId, Vec4.get, Vec4.set] <;> omega
  have hLeSelf : ovl3ProbeCoreRank c' ≤ ovl3ProbeCoreRank (s.cores.get (laneCoreId c)) := by
    cases ht : (s.cores.get (laneCoreId c)).trapped with
    | false => exact Nat.le_of_lt (hDec ht)
    | true =>
      rw [(hTrStay ht).1]
      exact Nat.le_refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, fun o ho => by rw [hSysEq, Vec4.get_set_of_ne _ ho.symm]⟩
  · rw [hSysEq]
    refine ⟨hI.1, fun c' => hFif.symm ▸ hI.2.1 c', fun c' => ?_⟩
    by_cases hcc : c' = c
    · subst hcc
      simpa [Vec4.get_set_same] using hInv'
    · rw [Vec4.get_set_of_ne _ (lane3_ne_coreId hcc).symm]
      rcases hI.2.2 c' with ⟨him', hnp', hst'⟩
      exact ⟨(hOtherIm (laneCoreId c') (lane3_ne_coreId hcc)).symm ▸ him', hnp', hst'⟩
  · rw [hSysEq]
    omega
  · intro hnt
    have := hDec hnt
    rw [hSysEq]
    omega
  · unfold bioBusObs
    rw [show bioCoreObs (laneCoreId c) s clk =
        ovl3ProbeExpectedObs (s.cores.get (laneCoreId c)).trapped
          (s.cores.get (laneCoreId c)).pc by
      simpa [bioCoreObs, hEn, hsc] using hObs]
    dsimp only
    rw [show (ovl3ProbeExpectedObs (s.cores.get (laneCoreId c)).trapped
        (s.cores.get (laneCoreId c)).pc).memAddr?.bind (busAddrOfFilter? s.shared.filter) = none by
      unfold ovl3ProbeExpectedObs
      split
      · rfl
      · split
        · exact busAddrOfFilter_localRam s.shared.filter 0x0800#32 (by decide)
        · split <;> rfl]
  · rw [hSysEq, Vec4.get_set_same]
    exact hNxt

/-! ## 2. Zero-Kraken-TCB Cluster-`012` Public Definitions & `mldsaOvl3Cluster012Bundle` -/

@[expose] public section

/-- Cluster-`012` step event predicate for 3-BIO ML-DSA (`Core 0`, `Core 1`, or `Core 2` step). -/
def isMldsaCore012Step (ev : BioEvent) : Prop :=
  ∃ c : Lane3, ∃ clk : BitVec 30, ev = .coreStep (laneCoreId c) clk

end

public section

/-- Zero-Kraken-TCB Cluster-`012` invariant for 3-BIO `w5_ovl3_probe`. -/
def MldsaOvl3Inv012 (s : BioSystem) : Prop :=
  Ovl3ProbeClusterInv012 s

theorem mldsaOvl3Inv012_of_ready {s : BioSystem} (h : Ovl3ProbeLoadedReady s) :
    MldsaOvl3Inv012 s :=
  ⟨h.1, h.2.1, fun c => ⟨(h.2.2 c).1, (h.2.2 c).2.1, .inr ⟨(h.2.2 c).2.2.1, .inl (h.2.2 c).2.2.2⟩⟩⟩

theorem mldsaOvl3Inv012_eq012 (cfg : PartitionCfg3Plus1) {s₁ s₂ : BioSystem}
    (h012 : StateEq012Cfg cfg s₁ s₂) (hI : MldsaOvl3Inv012 s₁) : MldsaOvl3Inv012 s₂ :=
  ovl3ProbeClusterInv012_eq012 (stateEq012Cfg_to_stateEq012 h012) hI

theorem mldsaOvl3Inv012_confined (cfg : PartitionCfg3Plus1) {s : BioSystem}
    (hI : MldsaOvl3Inv012 s) (cid : CoreId) (hc3 : cid ≠ 3) :
    Core012StepConfinedCfg cfg cid s ∧
    (s.coreEnabled.get cid = true → NoQuantumAccess cid (s.cores.get cid) s.shared) := by
  obtain ⟨c, rfl⟩ := laneOfCore012 hc3
  have hStep := ovl3ProbeCore_step 0#30 (hI.2.2 c)
  have hNoDev := ovl3ProbeCore_no_dev (hI.2.2 c)
  exact ⟨core012StepConfinedCfg_of_core012ConfinedAt_noEvRd hc3 hStep.1 fun ht hpw d hd =>
      let r := hNoDev ht hpw d hd
      ⟨r.1, r.2.1, r.2.2.1⟩, fun _ => hStep.2.1⟩

theorem mldsaOvl3Inv012_step {s : BioSystem} {ev : BioEvent}
    (hI : MldsaOvl3Inv012 s) (hev : isMldsaCore012Step ev) :
    MldsaOvl3Inv012 (stepSystem s ev).1 := by
  rcases hev with ⟨_, clk, rfl⟩
  exact (ovl3ProbeCluster_step_core clk hI).1

theorem mldsaOvl3Inv012_no_dev {s : BioSystem} (hI : MldsaOvl3Inv012 s) (cid : CoreId)
    (hc3 : cid ≠ 3) :
    ¬ CoreWritesEvSet cid s ∧ ¬ CoreWritesEvClr cid s ∧
    ∀ f : FifoId, ¬ CoreWritesFifo cid f s ∧ ¬ CoreReadsFifo cid f s := by
  obtain ⟨c, rfl⟩ := laneOfCore012 hc3
  have hnp := (hI.2.2 c).2.1
  have hNoDev := ovl3ProbeCore_no_dev (hI.2.2 c)
  cases hdec : bioDecode (bioFetchHalf (laneCoreId c) s.shared
      ((s.cores.get (laneCoreId c)).pc &&& ~~~1#32))
      (bioFetchWord32 (laneCoreId c) s.shared ((s.cores.get (laneCoreId c)).pc &&& ~~~1#32)) with
  | none =>
    exact ⟨fun ⟨_, _, hw⟩ => by simp only [hnp, hdec] at hw,
      fun ⟨_, _, hw⟩ => by simp only [hnp, hdec] at hw,
      fun _ => ⟨fun ⟨_, _, hw⟩ => by simp only [hnp, hdec] at hw,
        fun ⟨_, _, _, hr⟩ => by simp only [hdec] at hr⟩⟩
  | some d =>
    refine ⟨fun ⟨_, ht, hw⟩ =>
        ((hNoDev ht hnp d hdec).2.2.2.2 .x28 (by simpa only [hnp, hdec] using hw)).2.2.2.2.1 rfl,
      fun ⟨_, ht, hw⟩ =>
        ((hNoDev ht hnp d hdec).2.2.2.2 .x29 (by simpa only [hnp, hdec] using hw)).2.2.2.2.2 rfl,
      fun f => ⟨fun ⟨_, ht, hw⟩ => ?_, fun ⟨_, ht, _, hr⟩ => ?_⟩⟩
    · simp only [hnp, hdec] at hw
      cases hrd : d.rd with
      | none => simp [hrd] at hw
      | some rd =>
        simp only [hrd] at hw
        have hk := (hNoDev ht hnp d hdec).2.2.2.2 rd hrd
        cases rd <;> first | exact hk.1 rfl | exact hk.2.1 rfl | exact hk.2.2.1 rfl |
          exact hk.2.2.2.1 rfl | simp [regToFifo?] at hw
    · simp only [hdec] at hr
      change (bioFifoRdMask d).getLsbD f.val = true at hr
      simp [(hNoDev ht hnp d hdec).2.2.2.1] at hr

noncomputable def mldsaOvl3LivenessCfg (cfg : PartitionCfg3Plus1) :
    ParamClusterLiveness012 cfg isMldsaCore012Step MldsaOvl3Inv012 where
  Done := Ovl3ProbeDone
  rank := ovl3ProbeClusterRank
  ReadyCore := fun cid s => cid ≠ 3 ∧ (s.cores.get cid).trapped = false
  rank_eq012 := fun _ _ h012 => ovl3ProbeClusterRank_eq012 (stateEq012Cfg_to_stateEq012 h012)
  done_eq012 := fun _ _ h012 hD c =>
    let h0 := stateEq012Cfg_to_stateEq012 h012
    let ⟨h1, h2, h3, h4⟩ := hD c
    ⟨h0.1 _ (laneCoreId_ne_three c) ▸ h1, h0.1 _ (laneCoreId_ne_three c) ▸ h2,
     h0.2.2.2.1 _ (laneCoreId_ne_three c) ▸ h3, h0.2.2.1 _ (laneCoreId_ne_three c) ▸ h4⟩
  ready_eq012 := fun cid _ _ h012 ⟨hc3, hnt⟩ => ⟨hc3, h012.1 cid hc3 ▸ hnt⟩
  done_of_zero := fun _ hI hz => ovl3ProbeDone_of_rank_zero hI hz
  rank_noninc := fun _ _ hI ⟨_, clk, hEq⟩ => by
    subst hEq
    exact (ovl3ProbeCluster_step_core clk hI).2.1
  exists_ready := fun s _ hpos => by
    unfold ovl3ProbeClusterRank at hpos
    by_cases h0 : (s.cores.get 0).trapped = false
    · exact ⟨0, by decide, by decide, h0⟩
    · by_cases h1 : (s.cores.get 1).trapped = false
      · exact ⟨1, by decide, by decide, h1⟩
      · by_cases h2 : (s.cores.get 2).trapped = false
        · exact ⟨2, by decide, by decide, h2⟩
        · simp [ovl3ProbeCoreRank, Bool.eq_true_of_ne_false h0, Bool.eq_true_of_ne_false h1,
            Bool.eq_true_of_ne_false h2] at hpos
  ready_persist := fun cid s _ hI ⟨hc3, hnt⟩ ⟨c, clk, hEq⟩ hRankEq => by
    subst hEq
    obtain ⟨_, _, hDec, _, _, hOth⟩ := ovl3ProbeCluster_step_core clk hI
    refine ⟨hc3, ?_⟩
    by_cases hcc : cid = laneCoreId c
    · subst hcc
      have := hDec hnt
      omega
    · rw [hOth cid hcc]
      exact hnt
  ready_dec := fun cid _ clk hI ⟨hc3, hnt⟩ => by
    obtain ⟨_, rfl⟩ := laneOfCore012 hc3
    exact (ovl3ProbeCluster_step_core clk hI).2.2.1 hnt

theorem mldsaOvl3LivenessCfg_Done (cfg : PartitionCfg3Plus1) :
    (mldsaOvl3LivenessCfg cfg).Done = Ovl3ProbeDone := by
  rfl

theorem mldsaOvl3_universal_bus_ct {s₁ s₂ : BioSystem} {evs : List BioEvent}
    (hR₁ : Ovl3ProbeLoadedReady s₁) (hR₂ : Ovl3ProbeLoadedReady s₂)
    (hevs : ∀ ev ∈ evs, isMldsaCore012Step ev) :
    (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c s₁ evs = bioBusObsTrace c s₂ evs) ∧
    (∀ c : CoreId, c ≠ 3 → corePcTrace c s₁ evs = corePcTrace c s₂ evs) := by
  suffices hGen : ∀ (es : List BioEvent) (a b : BioSystem),
      Ovl3ProbeClusterInv012 a → Ovl3ProbeClusterInv012 b → Cluster012CtrlEq a b →
      (∀ ev ∈ es, isMldsaCore012Step ev) →
      (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c a es = bioBusObsTrace c b es) ∧
      (∀ c : CoreId, c ≠ 3 → corePcTrace c a es = corePcTrace c b es) from
    hGen evs s₁ s₂ (mldsaOvl3Inv012_of_ready hR₁) (mldsaOvl3Inv012_of_ready hR₂)
      (fun c => ⟨(hR₁.2.2 c).2.2.1.trans (hR₂.2.2 c).2.2.1.symm,
        (hR₁.2.2 c).2.2.2.trans (hR₂.2.2 c).2.2.2.symm⟩) hevs
  intro es
  induction es with
  | nil =>
    exact fun _ _ _ _ hCtrl _ => ⟨fun _ _ => rfl, fun c hc => by
      obtain ⟨l, rfl⟩ := laneOfCore012 hc
      simp [corePcTrace, (hCtrl l).2]⟩
  | cons ev rest ih =>
    intro a b hIA hIB hCtrl hes
    obtain ⟨cid, clk, rfl⟩ := hes ev (List.mem_cons_self ..)
    obtain ⟨hIA', _, _, hObsA, hNxtA, hOthA⟩ := ovl3ProbeCluster_step_core clk hIA
    obtain ⟨hIB', _, _, hObsB, hNxtB, hOthB⟩ := ovl3ProbeCluster_step_core clk hIB
    have hCtrl' : Cluster012CtrlEq (stepSystem a (.coreStep (laneCoreId cid) clk)).1
        (stepSystem b (.coreStep (laneCoreId cid) clk)).1 := fun l => by
      by_cases hll : l = cid
      · subst hll
        exact Prod.mk.inj (hNxtA.trans
          ((show ovl3ProbeNextState _ _ = ovl3ProbeNextState _ _ by
            rw [(hCtrl l).1, (hCtrl l).2]).trans hNxtB.symm))
      · rw [hOthA _ (lane3_ne_coreId hll), hOthB _ (lane3_ne_coreId hll)]
        exact hCtrl l
    obtain ⟨hObsR, hPcR⟩ := ih _ _ hIA' hIB' hCtrl' fun e h => hes e (List.mem_cons_of_mem _ h)
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · simp only [bioBusObsTrace]
      by_cases hcc : (laneCoreId cid == c) = true
      · have hEq := beq_iff_eq.mp hcc
        subst hEq
        simp only [hcc, ↓reduceIte, hObsA, hObsB, (hCtrl cid).1, (hCtrl cid).2,
          hObsR (laneCoreId cid) hc]
      · simp only [hcc, Bool.false_eq_true, ↓reduceIte, hObsR c hc]
    · simp only [corePcTrace, hPcR c hc, List.cons.injEq, and_true]
      obtain ⟨l, rfl⟩ := laneOfCore012 hc
      exact (hCtrl l).2

end

@[expose] public section

/-- **3-BIO ML-DSA `w5_ovl3_probe` Cluster-`012` Bundle (`mldsaOvl3Cluster012Bundle`).** -/
noncomputable def mldsaOvl3Cluster012Bundle (cfg : PartitionCfg3Plus1) :
    Cluster012Bundle cfg where
  Inst := Unit
  SamePub := fun _ _ => True
  Ready := fun _ s => Ovl3ProbeLoadedReady s
  Inv := fun _ s => MldsaOvl3Inv012 s
  Done := fun _ s => Ovl3ProbeDone s
  EvOk := isMldsaCore012Step
  ev_sub := fun _ ⟨c, _, hEq⟩ => by
    subst hEq
    rcases lane3_three_cases c with rfl | rfl | rfl <;> simp [isEvent012Cfg, laneCoreId]
  ready_to_inv := fun _ _ hR => mldsaOvl3Inv012_of_ready hR
  inv_eq := fun _ _ _ h012 hI => mldsaOvl3Inv012_eq012 cfg h012 hI
  inv_confined := fun _ _ hI cid hc3 => mldsaOvl3Inv012_confined cfg hI cid hc3
  inv_step := fun _ _ _ hI hev _ _ => mldsaOvl3Inv012_step hI hev
  inv_no_fifo3 := fun _ _ _ hI c hc3 => (mldsaOvl3Inv012_no_dev hI c hc3).2.2 3
  inv_demux_free := fun _ _ hI =>
    ⟨fun c₁ _ h1 _ hw => absurd hw (mldsaOvl3Inv012_no_dev hI c₁ h1).1,
     fun c₁ _ h1 _ hw => absurd hw (mldsaOvl3Inv012_no_dev hI c₁ h1).2.1⟩
  inv_fifo_free := fun _ _ hI f _ =>
    ⟨fun c₁ _ h1 _ hw => absurd hw ((mldsaOvl3Inv012_no_dev hI c₁ h1).2.2 f).1,
     fun c₁ _ h1 _ hr => absurd hr ((mldsaOvl3Inv012_no_dev hI c₁ h1).2.2 f).2⟩
  liveness := fun _ => mldsaOvl3LivenessCfg cfg
  liveness_done := fun _ => mldsaOvl3LivenessCfg_Done cfg
  ct := fun _ _ _ _ _ _ hR₁ hR₂ hevs => mldsaOvl3_universal_bus_ct hR₁ hR₂ hevs

/-! ## 3. One-Shot Live `MlDsa3Bio ⊗ Ghash` `3+1` Headlines & Constructive Non-Vacuity -/

/-- Permitted interleaved event for `MlDsa3Bio ⊗ Ghash`. -/
def IsMlDsaGhashEvent (ev : BioEvent) : Prop :=
  isMldsaCore012Step ev ∨ isCore3Step ev ∨ isEventNeutral ev = true

/-- **Master Live `MlDsa3Bio ⊗ Ghash` `3+1` Composition (`mldsa_ovl3_ghash_3plus1_all`):**
One-line instantiation of `compose_with_ghash_core3` proving ALL 8 `3+1` theorems simultaneously
for ANY `cfg : PartitionCfg3Plus1` with `cfg.en3 = true`. -/
theorem mldsa_ovl3_ghash_3plus1_all (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true) :
    Ghash3Plus1Package cfg hEn3 (mldsaOvl3Cluster012Bundle cfg) :=
  compose_with_ghash_core3 cfg hEn3 (mldsaOvl3Cluster012Bundle cfg)

/-- Direct 4-core universal-schedule CT + `qImemRam_obs_irrelevant` corollary. -/
theorem mldsa_ovl3_ghash_3plus1_universal_ct (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true)
    {t₁ t₂ : GhashCore3Task} {s₁ s₂ : BioSystem} (evs : List BioEvent)
    (hSh : GhashSamePublicShape t₁ t₂) (hFlt : s₁.shared.filter = s₂.shared.filter)
    (hR0₁ : Ovl3ProbeLoadedReady s₁) (hR0₂ : Ovl3ProbeLoadedReady s₂)
    (hR3₁ : GhashTaskReady t₁ s₁) (hR3₂ : GhashTaskReady t₂ s₂)
    (hfe₁ : FifoEventsOkCfg cfg s₁.shared.fifoEvents)
    (hfe₂ : FifoEventsOkCfg cfg s₂.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsMlDsaGhashEvent ev) :
    (∀ c : CoreId, bioBusObsTrace c s₁ evs = bioBusObsTrace c s₂ evs) ∧
    (∀ c : CoreId, corePcTrace c s₁ evs = corePcTrace c s₂ evs) ∧
    (∀ (stA stB : ImemRamState) (inp : ImemRamIn),
      (qImemRam.stepFn stA.toQ inp.toQ).2 = (qImemRam.stepFn stB.toQ inp.toQ).2) :=
  (mldsa_ovl3_ghash_3plus1_all cfg hEn3).2.2.2.2.1 () () t₁ t₂ s₁ s₂ evs trivial hSh hFlt
    hR0₁ hR0₂ hR3₁ hR3₂ hfe₁ hfe₂ hevs

/-- Direct joint 4-core `AllCoresFair` liveness corollary (`Ovl3ProbeDone ∧ GhashTaskDone`). -/
theorem mldsa_ovl3_ghash_3plus1_coreFair_liveness (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true)
    {task3 : GhashCore3Task} {s₀ : BioSystem} (sched : Nat → BioEvent)
    (hR0 : Ovl3ProbeLoadedReady s₀) (hR3 : GhashTaskReady task3 s₀)
    (hfe : FifoEventsOkCfg cfg s₀.shared.fifoEvents)
    (hSched : ∀ i, IsMlDsaGhashEvent (sched i)) (hFair : AllCoresFair sched) :
    let tr := schedTrace s₀ sched
    BioLeadsTo (fun _ => True) (fun i => Ovl3ProbeDone (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => GhashTaskDone task3 (ghashMbTagY s₀.shared) (tr i)) ∧
    BioLeadsTo (fun _ => True)
      (fun i => Ovl3ProbeDone (tr i) ∧ GhashTaskDone task3 (ghashMbTagY s₀.shared) (tr i)) :=
  (mldsa_ovl3_ghash_3plus1_all cfg hEn3).2.2.2.2.2.1 () task3 s₀ sched hR0 hR3 hfe hSched hFair

/-- **Constructive Joint Non-Vacuity Witness (`mldsa_ovl3_ghash_3plus1_init_exists`).** -/
theorem mldsa_ovl3_ghash_3plus1_init_exists (cfg : PartitionCfg3Plus1) :
    ∃ (sBoot sJob : BioSystem),
      Ovl3ProbeLoadedReady sBoot ∧ FifoEventsOkCfg cfg sBoot.shared.fifoEvents ∧
      GhashTaskReady .boot sBoot ∧
      Ovl3ProbeLoadedReady sJob ∧ FifoEventsOkCfg cfg sJob.shared.fifoEvents ∧
      GhashTaskReady
        (.job 0#32 0#32 none
          (.oneShot 1#32 0x50000080#32 (words4ToGhashBlock katTc2H)
            (katTc2Blocks.map words4ToGhashBlock) true true))
        sJob := by
  obtain ⟨c3B, c3J, im3B, im3J, extB, extJ, fltB, fltJ, hGhash⟩ := ghashCore3_init_components
  let imP : Imem :=
    (((({} : Imem).writeWord 0#10 0x000015b7#32).writeWord 1#10 0x80058593#32).writeWord
      2#10 0x00a5a023#32).writeWord 3#10 0x00000000#32
  have hImP : ImemMatchesImage imP w5_ovl3_probe := imemMatchesImage_write4Words_probe {}
  let mkSys (c3 : BioCoreState) (im3 : Imem) (ext : WordMem 30) (flt : FilterConfig) : BioSystem :=
    { cores := ⟨{}, {}, {}, c3⟩, coreEnabled := ⟨true, true, true, true⟩
      shared := { fifos := Vec4.replicate {}, gpio := {}, eventBits := 0#24, fifoEvents := {}
                  imems := ⟨imP, imP, imP, im3⟩, extMem := ext, filter := flt, irqCfg := {} } }
  have hR012 : ∀ c3 im3 ext flt, Ovl3ProbeLoadedReady (mkSys c3 im3 ext flt) := fun _ _ _ _ =>
    ⟨fun c => by rcases lane3_three_cases c with rfl | rfl | rfl <;> rfl,
     fun c => by rcases lane3_three_cases c with rfl | rfl | rfl <;> rfl,
     fun c => by rcases lane3_three_cases c with rfl | rfl | rfl <;> exact ⟨hImP, rfl, rfl, rfl⟩⟩
  obtain ⟨hBoot, hJob⟩ :=
    hGhash {} {} {} imP imP imP true true true (Vec4.replicate {}) 0#24 {}
  exact ⟨mkSys c3B im3B extB fltB, mkSys c3J im3J extJ fltJ,
    hR012 .., fifoEventsOkCfg_default cfg, hBoot,
    hR012 .., fifoEventsOkCfg_default cfg, hJob⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
