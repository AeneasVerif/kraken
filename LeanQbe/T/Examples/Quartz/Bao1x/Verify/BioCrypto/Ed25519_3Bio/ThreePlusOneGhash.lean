/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Core3ClusterBundle
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnExec
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Live End-to-End `3+1` Composition: `Ed25519_3Bio ⊗ Ghash` (`Ed25519_3Bio.ThreePlusOneGhash`)

Final simultaneous 4-core `3+1` BIO proof built directly on `KrakenKit.ParamThreePlusOne` and
single-source `Ghash.Core3ClusterBundle` for BaoWeb's `3+1` BIO partition (Cores `0..2`:
3-core Ed25519 `ed25519_3core_c{0,1,2}`, Core `3`: persistent Shoup-22 BDMA GHASH
`ghash_shoup22_dma_c3`):
1. `ed25519_3bio_cluster012Bundle cfg`: `Cluster012Bundle cfg` for **any** `cfg` (both
   `fifo3ToCluster3 = false` and `fifo3ToCluster3 = true`).
2. `ed25519_3bio_ghash_3plus1_all`: one-line instantiation of `compose_with_ghash_core3` (all 8
   `3+1` theorems: trace projection, `Safely`, HW contention-freedom, BDMA filter isolation,
   universal 4-core CT + `qImemRam_obs_irrelevant`, joint `AllCoresFair` liveness, `hostReload012`
   preservation, and Core `3` `qPicoRv32` RTL lift).
3. Direct corollaries for universal 4-core CT, joint `AllCoresFair` liveness, persistent multi-job
   NIST SP 800-38D GHASH across `ed25519_3core_c{0,1,2}` reloads, secret scalar input feeding
   (`feedEdBaseInputs_preserves_3plus1`), and constructive joint non-vacuity witness
   `ed25519_3bio_ghash_3plus1_init_exists`.

Zero Kraken TCB types appear anywhere in any exported signature.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Zero-Kraken-TCB Cluster-`012` Definitions (`Ed25519_3Bio`) -/

@[expose] public section

/-- Cluster-`012` step event predicate for 3-BIO Ed25519 (`Core 0`, `Core 1`, or `Core 2` step). -/
def isEd3Core012Step (ev : BioEvent) : Prop :=
  ∃ cid clk, cid ≠ 3 ∧ ev = .coreStep cid clk

/-- Exact 3-core finalize/shutdown invariant on the real linked `ed25519_3core_c{0,1,2}` binaries
(Core `3` completely unconstrained): Core `0` at halt trap `0x0736` (`trapped = false ∨ true`),
Core `1` parked at `0x06fa` (`c.j 0`), Core `2` parked at `0x072a` (`c.j 0`). -/
def Ed3FinalizeInv012 (s : BioSystem) : Prop :=
  s.coreEnabled.get 0 = true ∧ s.coreEnabled.get 1 = true ∧ s.coreEnabled.get 2 = true ∧
  TargetImemsLoaded .ed25519_3bio s.shared.imems ∧
  (s.cores.get 0).pendingWb = none ∧ (s.cores.get 0).pc = 0x0736#32 ∧
  (s.cores.get 1).pendingWb = none ∧ (s.cores.get 1).trapped = false ∧
    (s.cores.get 1).pc = 0x06fa#32 ∧
  (s.cores.get 2).pendingWb = none ∧ (s.cores.get 2).trapped = false ∧
    (s.cores.get 2).pc = 0x072a#32

/-- Ready finalize state for `ed25519_3bio` on Cluster `012`: Core `0` untrapped at halt trap
`0x0736`, Cores `1..2` parked at `0x06fa`/`0x072a`. -/
def Ed3FinalizeReady012 (s : BioSystem) : Prop :=
  Ed3FinalizeInv012 s ∧ (s.cores.get 0).trapped = false

/-- Finalized 3-core `ed25519_3bio` completion state: Core `0` cleanly halted at `0x0736`,
Cores `1..2` parked at `0x06fa`/`0x072a`, and all 3 linked IMEMs intact. -/
def Ed3Finalized (s : BioSystem) : Prop :=
  TargetImemsLoaded .ed25519_3bio s.shared.imems ∧
  Core3Done s ∧ (s.cores.get 0).pc = 0x0736#32 ∧
  (s.cores.get 1).trapped = false ∧ (s.cores.get 1).pc = 0x06fa#32 ∧
  (s.cores.get 2).trapped = false ∧ (s.cores.get 2).pc = 0x072a#32

/-- Exact countdown rank for `Ed3FinalizeInv012` (`≤ 1`, `= 0 → Ed3Finalized`). -/
def ed3FinalizeRank (s : BioSystem) : Nat :=
  if (s.cores.get 0).trapped then 0 else 1

end

/-! ## 2. Private Hardware Decode & Single-Step Confinement Helpers -/

private theorem ed3_finalize_certs :
    coreHwAt 0 (0x0736 / 2) = 0x0000#16 ∧ coreHwAt 1 (0x06fa / 2) = 0xa001#16 ∧
    coreHwAt 2 (0x072a / 2) = 0xa001#16 ∧ checkJalAt 1 0x06fa .x0 0 2 = true ∧
    checkJalAt 2 0x072a .x0 0 2 = true ∧ bioDecode 0x0000#16 (0#16 ++ 0x0000#16) = none := by
  decide +kernel

private theorem ed3_coreId_cases : ∀ c : CoreId, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr (.inl rfl)
  | ⟨2, _⟩ => .inr (.inr (.inl rfl))
  | ⟨3, _⟩ => .inr (.inr (.inr rfl))

private theorem ed3_targetImems_eq012 {cfg : PartitionCfg3Plus1} {s₁ s₂ : BioSystem}
    (h012 : StateEq012Cfg cfg s₁ s₂) (him : TargetImemsLoaded .ed25519_3bio s₁.shared.imems) :
    TargetImemsLoaded .ed25519_3bio s₂.shared.imems := fun cid img hImg => by
  rcases ed3_coreId_cases cid with rfl | rfl | rfl | rfl
  · exact h012.2.2.1 0 (by decide) ▸ him 0 img hImg
  · exact h012.2.2.1 1 (by decide) ▸ him 1 img hImg
  · exact h012.2.2.1 2 (by decide) ▸ him 2 img hImg
  · cases hImg

private theorem ed3FinalizeInv012_pc_eq {a b : BioSystem}
    (hIA : Ed3FinalizeInv012 a) (hIB : Ed3FinalizeInv012 b) {c : CoreId} (hc : c ≠ 3) :
    (a.cores.get c).pc = (b.cores.get c).pc := by
  rcases ed3_coreId_cases c with rfl | rfl | rfl | rfl
  · exact hIA.2.2.2.2.2.1.trans hIB.2.2.2.2.2.1.symm
  · exact hIA.2.2.2.2.2.2.2.2.1.trans hIB.2.2.2.2.2.2.2.2.1.symm
  · exact hIA.2.2.2.2.2.2.2.2.2.2.2.trans hIB.2.2.2.2.2.2.2.2.2.2.2.symm
  · exact absurd rfl hc

private noncomputable def ed3J0Instr : DecodedBioInstr :=
  (bioDecode 0xa001#16 (0#16 ++ 0xa001#16)).get (by decide +kernel)

private theorem ed3J0_props :
    bioDecode 0xa001#16 (0#16 ++ 0xa001#16) = some ed3J0Instr ∧
    bioFifoRdMask ed3J0Instr = 0#4 ∧ bioEventRd ed3J0Instr = false ∧
    ed3J0Instr.raddr1 = .x0 ∧ ed3J0Instr.raddr2 = .x0 ∧ ed3J0Instr.rd = none ∧
    ed3J0Instr.instr.op = .JAL .x0 (.int64 0) :=
  ⟨(Option.some_get _).symm, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, rfl⟩

private theorem bioDecode_at_hw16 (c : Fin 3) (pc : Nat) {sh : BioSharedState}
    (him : TargetImemsLoaded .ed25519_3bio sh.imems)
    (heven : pc % 2 = 0) (hlt : pc < coreTextBytes c) {hw : BitVec 16}
    (hhw : coreHwAt c (pc / 2) = hw) (hcomp : hw.extractLsb' 0 2 ≠ 3#2) :
    bioDecode (bioFetchHalf (activeCoreId c) sh (BitVec.ofNat 32 pc &&& ~~~1#32))
      (bioFetchWord32 (activeCoreId c) sh (BitVec.ofNat 32 pc &&& ~~~1#32)) =
    bioDecode hw (0#16 ++ hw) := by
  rw [bioFetchHalf_core c (coreImemLoaded_of_targetImemsLoaded c him) heven hlt, hhw]
  unfold bioDecode
  simp only [beq_false_of_ne hcomp, Bool.false_eq_true, ↓reduceIte]

private def ed3FinalizeExpectedObs (cid : CoreId) (tr0 : Bool) : BioObsEvent :=
  match cid.val with
  | 0 => { pc := 0x0736#32, memAddr? := none,
           status := if tr0 then .blocked .trapped else .trapped }
  | 1 => { pc := 0x06fa#32, memAddr? := none, status := .stepped }
  | _ => { pc := 0x072a#32, memAddr? := none, status := .stepped }

private def Ed3StepPost (cid : CoreId) (s : BioSystem) (clk : BitVec 30) : Prop :=
  Core012ConfinedAt cid (s.cores.get cid) s.shared ∧
  NoQuantumAccess cid (s.cores.get cid) s.shared ∧
  ((s.cores.get cid).trapped = false → (s.cores.get cid).pendingWb = none →
    ∀ d, bioDecode (bioFetchHalf cid s.shared ((s.cores.get cid).pc &&& ~~~1#32))
      (bioFetchWord32 cid s.shared ((s.cores.get cid).pc &&& ~~~1#32)) = some d →
      bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30 ∧
      bioFifoRdMask d = 0#4 ∧ d.rd = none) ∧
  Ed3FinalizeInv012 (stepSystem s (.coreStep cid clk)).1 ∧
  ed3FinalizeRank (stepSystem s (.coreStep cid clk)).1 ≤ ed3FinalizeRank s ∧
  (cid = 0 → (s.cores.get 0).trapped = false →
    ed3FinalizeRank (stepSystem s (.coreStep cid clk)).1 < ed3FinalizeRank s) ∧
  bioBusObs cid s clk = ed3FinalizeExpectedObs cid (s.cores.get 0).trapped ∧
  ((stepSystem s (.coreStep cid clk)).1.cores.get 0).trapped =
    (if cid = 0 then true else (s.cores.get 0).trapped)

private theorem ed3_busObs_of_noMem {s : BioSystem} {cid : CoreId} {clk : BitVec 30}
    {c' : BioCoreState} {sh' : BioSharedState} {st : StepStatus}
    (hen : s.coreEnabled.get cid = true)
    (hma : bioStepMemAddr? cid (s.cores.get cid) s.shared
      { quantum := false, clkCount := clk } = none)
    (hsc : stepCore cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk } =
      (c', sh', st)) :
    bioBusObs cid s clk = { pc := (s.cores.get cid).pc, memAddr? := none, status := st } := by
  unfold bioBusObs bioCoreObs
  rw [hen]
  dsimp only
  rw [hma, hsc]
  rfl

private theorem ed3_noQuantum_of_step {cid : CoreId} {c c' : BioCoreState}
    {sh sh' : BioSharedState} {st : StepStatus}
    (hstep : stepCore cid c sh { quantum := false, clkCount := 0#30 } = (c', sh', st))
    (h1 : st ≠ .blocked .quantum) (h2 : st ≠ .blockedWriteback .quantum) :
    NoQuantumAccess cid c sh := by
  unfold NoQuantumAccess isWaitingQuantum
  rw [hstep]
  dsimp only
  cases st with
  | blocked r => cases r <;> first | exact absurd rfl h1 | trivial
  | blockedWriteback r => cases r <;> first | exact absurd rfl h2 | trivial
  | _ => trivial

private theorem ed3Finalize_step_park (c : Fin 3) (hne0 : c.val ≠ 0) (pc : Nat) {s : BioSystem}
    (clk : BitVec 30) (hI : Ed3FinalizeInv012 s)
    (hen : s.coreEnabled.get (activeCoreId c) = true)
    (hnp : (s.cores.get (activeCoreId c)).pendingWb = none)
    (hnt : (s.cores.get (activeCoreId c)).trapped = false)
    (hpc : (s.cores.get (activeCoreId c)).pc = BitVec.ofNat 32 pc)
    (heven : pc % 2 = 0) (hlt : pc < coreTextBytes c)
    (hl0 : isLocalRamAddr (BitVec.ofNat 32 pc &&& ~~~1#32) = true)
    (hl2 : isLocalRamAddr ((BitVec.ofNat 32 pc &&& ~~~1#32) + 2#32) = true)
    (hhw : coreHwAt c (pc / 2) = 0xa001#16) (hjal : checkJalAt c pc .x0 0 2 = true)
    (htgt : (BitVec.ofNat 32 pc + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 pc)
    (hobs : ∀ tr0, ed3FinalizeExpectedObs (activeCoreId c) tr0 =
      { pc := BitVec.ofNat 32 pc, memAddr? := none, status := .stepped }) :
    Ed3StepPost (activeCoreId c) s clk := by
  have him := hI.2.2.2.1
  have hdec : bioDecode (bioFetchHalf (activeCoreId c) s.shared
      ((s.cores.get (activeCoreId c)).pc &&& ~~~1#32))
      (bioFetchWord32 (activeCoreId c) s.shared
        ((s.cores.get (activeCoreId c)).pc &&& ~~~1#32)) = some ed3J0Instr := by
    rw [hpc, bioDecode_at_hw16 c pc him heven hlt hhw (by decide)]
    exact ed3J0_props.1
  obtain ⟨_, hfm, hev, hr1, hr2, hrd, hop⟩ := ed3J0_props
  have hma : ∀ clk' : BitVec 30,
      bioStepMemAddr? (activeCoreId c) (s.cores.get (activeCoreId c)) s.shared
        { quantum := false, clkCount := clk' } = none := fun clk' => by
    unfold bioStepMemAddr?
    rw [hnt, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), hnp]
    dsimp only
    rw [hdec]
    dsimp only
    cases checkReadBlock (s.cores.get (activeCoreId c)) s.shared
        { quantum := false, clkCount := clk' } ed3J0Instr with
    | some _ => rfl
    | none =>
      dsimp only
      rw [hop]
  have hEnd := coreEndState_park c hne0 pc 2 (s.cores.get (activeCoreId c))
    (s.shared.imems.get (activeCoreId c)) hjal htgt
    (coreImemLoaded_of_targetImemsLoaded c him) hnt hnp hpc
  simp only [CoreEndState, hne0, ↓reduceIte] at hEnd
  obtain ⟨hNq, _, hSt⟩ := hEnd.2 s.shared rfl
  have hsc := hSt { quantum := false, clkCount := clk }
  have hsys : (stepSystem s (.coreStep (activeCoreId c) clk)).1 = s := by
    dsimp only [stepSystem]
    rw [hen, Bool.not_true, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    dsimp only
    rw [hsc, vec4_set_get_same]
  have hne : activeCoreId c ≠ 0 := fun h => hne0 (congrArg Fin.val h)
  refine ⟨?_, hNq, ?_, hsys.symm ▸ hI, hsys.symm ▸ Nat.le_refl _,
    fun h => absurd h hne,
    by rw [hobs, ← hpc, ed3_busObs_of_noMem hen (hma clk) hsc],
    by simp [hsys, hne]⟩
  · unfold Core012ConfinedAt
    rw [hnt, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), hnp]
    dsimp only
    rw [hdec]
    exact ⟨hpc.symm ▸ hl0, hpc.symm ▸ hl2, hfm.symm ▸ rfl, (hr1.symm ▸ by decide),
      (hr2.symm ▸ by decide), (hr1.symm ▸ by decide), (hr2.symm ▸ by decide),
      (fun _ h => nomatch (h.symm.trans hrd)),
      (fun clk' _ ha => nomatch ((hma clk').symm.trans ha))⟩
  · intro _ _ d hd
    rcases Option.some.inj (hd.symm.trans hdec) with rfl
    exact ⟨hev, hr1.symm ▸ by decide, hr2.symm ▸ by decide, hfm, hrd⟩

private theorem ed3Finalize_step_core {s : BioSystem} {cid : CoreId} (hc3 : cid ≠ 3)
    (clk : BitVec 30) (hI : Ed3FinalizeInv012 s) : Ed3StepPost cid s clk := by
  have hIOrig := hI
  rcases hI with ⟨he0, he1, he2, him, h0p, h0pc, h1p, h1t, h1pc, h2p, h2t, h2pc⟩
  rcases ed3_coreId_cases cid with rfl | rfl | rfl | rfl
  · unfold Ed3StepPost
    cases ht0 : (s.cores.get 0).trapped with
    | true =>
      have hsc : ∀ k, stepCore 0 (s.cores.get 0) s.shared { quantum := false, clkCount := k } =
          (s.cores.get 0, s.shared, .blocked .trapped) := fun _ => by
        unfold stepCore
        rw [ht0]
        rfl
      have hma : bioStepMemAddr? 0 (s.cores.get 0) s.shared
          { quantum := false, clkCount := clk } = none := by
        unfold bioStepMemAddr?
        rw [ht0]
        rfl
      have hsys : (stepSystem s (.coreStep 0 clk)).1 = s := by
        dsimp only [stepSystem]
        rw [he0, Bool.not_true, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
        dsimp only
        rw [hsc clk, vec4_set_get_same]
      refine ⟨(by
          unfold Core012ConfinedAt
          rw [ht0]
          trivial),
        ed3_noQuantum_of_step (hsc 0#30) (fun h => nomatch h) (fun h => nomatch h),
        fun h => Bool.noConfusion h, hsys.symm ▸ hIOrig, hsys.symm ▸ Nat.le_refl _,
        fun _ h => Bool.noConfusion h,
        (by
          rw [ed3_busObs_of_noMem he0 hma (hsc clk), h0pc]
          rfl),
        (by
          rw [hsys, ht0]
          rfl)⟩
    | false =>
      have hdec : bioDecode (bioFetchHalf 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32))
          (bioFetchWord32 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32)) = none := by
        rw [h0pc]
        exact (bioDecode_at_hw16 0 0x0736 him (by decide) (by decide)
          ed3_finalize_certs.1 (by decide)).trans ed3_finalize_certs.2.2.2.2.2
      have hsc : ∀ k, stepCore 0 (s.cores.get 0) s.shared { quantum := false, clkCount := k } =
          ({ s.cores.get 0 with trapped := true }, s.shared, .trapped) := fun _ => by
        unfold stepCore
        rw [ht0, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), h0p]
        dsimp only
        rw [hdec]
        dsimp only
        rw [h0p]
      have hma : bioStepMemAddr? 0 (s.cores.get 0) s.shared
          { quantum := false, clkCount := clk } = none := by
        unfold bioStepMemAddr?
        rw [ht0, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), h0p]
        dsimp only
        rw [hdec]
      have hsys : (stepSystem s (.coreStep 0 clk)).1 =
          { s with cores := s.cores.set 0 { s.cores.get 0 with trapped := true } } := by
        dsimp only [stepSystem]
        rw [he0, Bool.not_true, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
        dsimp only
        rw [hsc clk]
      refine ⟨?_, ed3_noQuantum_of_step (hsc 0#30) (fun h => nomatch h) (fun h => nomatch h),
        (fun _ _ d hd => nomatch (hd.symm.trans hdec)), ?_,
        (by
          rw [hsys]
          simp [ed3FinalizeRank, Vec4.get_set_same, ht0]),
        (fun _ _ => by
          rw [hsys]
          simp [ed3FinalizeRank, Vec4.get_set_same, ht0]),
        (by
          rw [ed3_busObs_of_noMem he0 hma (hsc clk), h0pc]
          rfl),
        (by
          rw [hsys]
          simp [Vec4.get_set_same])⟩
      · unfold Core012ConfinedAt
        rw [ht0, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), h0p]
        dsimp only
        rw [hdec]
        exact ⟨h0pc.symm ▸ by decide, h0pc.symm ▸ by decide, trivial⟩
      · rw [hsys]
        exact ⟨he0, he1, he2, him, by simp [Vec4.get_set_same, h0p],
          by simp [Vec4.get_set_same, h0pc], by simp [Vec4.get_set_of_ne, h1p],
          by simp [Vec4.get_set_of_ne, h1t], by simp [Vec4.get_set_of_ne, h1pc],
          by simp [Vec4.get_set_of_ne, h2p], by simp [Vec4.get_set_of_ne, h2t],
          by simp [Vec4.get_set_of_ne, h2pc]⟩
  · exact ed3Finalize_step_park 1 (by decide) 0x06fa clk hIOrig he1 h1p h1t h1pc (by decide)
      (by decide) (by decide) (by decide) ed3_finalize_certs.2.1 ed3_finalize_certs.2.2.2.1
      (by decide) (fun _ => rfl)
  · exact ed3Finalize_step_park 2 (by decide) 0x072a clk hIOrig he2 h2p h2t h2pc (by decide)
      (by decide) (by decide) (by decide) ed3_finalize_certs.2.2.1 ed3_finalize_certs.2.2.2.2.1
      (by decide) (fun _ => rfl)
  · exact absurd rfl hc3

/-! ## 3. Cluster-`012` Discharge Theorems & `ed25519_3bio_cluster012Bundle` -/

public section

theorem ed3FinalizeInv012_of_ready {s : BioSystem} (h : Ed3FinalizeReady012 s) :
    Ed3FinalizeInv012 s :=
  h.1

theorem ed3FinalizeInv012_eq012 (cfg : PartitionCfg3Plus1) {s₁ s₂ : BioSystem}
    (h012 : StateEq012Cfg cfg s₁ s₂) (hI : Ed3FinalizeInv012 s₁) : Ed3FinalizeInv012 s₂ :=
  let ⟨he0, he1, he2, him, h0p, h0pc, h1p, h1t, h1pc, h2p, h2t, h2pc⟩ := hI
  ⟨h012.2.1 0 (by decide) ▸ he0, h012.2.1 1 (by decide) ▸ he1, h012.2.1 2 (by decide) ▸ he2,
   ed3_targetImems_eq012 h012 him,
   h012.1 0 (by decide) ▸ h0p, h012.1 0 (by decide) ▸ h0pc,
   h012.1 1 (by decide) ▸ h1p, h012.1 1 (by decide) ▸ h1t, h012.1 1 (by decide) ▸ h1pc,
   h012.1 2 (by decide) ▸ h2p, h012.1 2 (by decide) ▸ h2t, h012.1 2 (by decide) ▸ h2pc⟩

theorem ed3FinalizeInv012_confined (cfg : PartitionCfg3Plus1) {s : BioSystem}
    (hI : Ed3FinalizeInv012 s) (cid : CoreId) (hc3 : cid ≠ 3) :
    Core012StepConfinedCfg cfg cid s ∧
    (s.coreEnabled.get cid = true → NoQuantumAccess cid (s.cores.get cid) s.shared) :=
  let hStep := ed3Finalize_step_core hc3 0#30 hI
  ⟨core012StepConfinedCfg_of_core012ConfinedAt_noEvRd hc3 hStep.1 fun ht hpw d hd =>
      let r := hStep.2.2.1 ht hpw d hd
      ⟨r.1, r.2.1, r.2.2.1⟩, fun _ => hStep.2.1⟩

theorem ed3FinalizeInv012_step {s : BioSystem} {ev : BioEvent}
    (hI : Ed3FinalizeInv012 s) (hev : isEd3Core012Step ev) :
    Ed3FinalizeInv012 (stepSystem s ev).1 := by
  rcases hev with ⟨_, clk, hc3, rfl⟩
  exact (ed3Finalize_step_core hc3 clk hI).2.2.2.1

theorem ed3FinalizeInv012_no_dev {s : BioSystem} (hI : Ed3FinalizeInv012 s) (cid : CoreId)
    (hc3 : cid ≠ 3) :
    ¬ CoreWritesEvSet cid s ∧ ¬ CoreWritesEvClr cid s ∧
    ∀ f : FifoId, ¬ CoreWritesFifo cid f s ∧ ¬ CoreReadsFifo cid f s := by
  have hnp : (s.cores.get cid).pendingWb = none := by
    rcases ed3_coreId_cases cid with rfl | rfl | rfl | rfl
    · exact hI.2.2.2.2.1
    · exact hI.2.2.2.2.2.2.1
    · exact hI.2.2.2.2.2.2.2.2.2.1
    · exact absurd rfl hc3
  have hNoDev := (ed3Finalize_step_core hc3 0#30 hI).2.2.1
  cases hdec : bioDecode (bioFetchHalf cid s.shared ((s.cores.get cid).pc &&& ~~~1#32))
      (bioFetchWord32 cid s.shared ((s.cores.get cid).pc &&& ~~~1#32)) with
  | none =>
    exact ⟨fun ⟨_, _, hw⟩ => by simp only [hnp, hdec] at hw,
      fun ⟨_, _, hw⟩ => by simp only [hnp, hdec] at hw,
      fun _ => ⟨fun ⟨_, _, hw⟩ => by simp only [hnp, hdec] at hw,
        fun ⟨_, _, _, hr⟩ => by simp only [hdec] at hr⟩⟩
  | some d =>
    refine ⟨(fun ⟨_, ht, hw⟩ => by
        simp only [hnp, hdec, (hNoDev ht hnp d hdec).2.2.2.2] at hw
        cases hw),
      (fun ⟨_, ht, hw⟩ => by
        simp only [hnp, hdec, (hNoDev ht hnp d hdec).2.2.2.2] at hw
        cases hw),
      fun f => ⟨(fun ⟨_, ht, hw⟩ => by simp only [hnp, hdec, (hNoDev ht hnp d hdec).2.2.2.2] at hw),
        (fun ⟨_, ht, _, hr⟩ => by
          simp only [hdec] at hr
          change (bioFifoRdMask d).getLsbD f.val = true at hr
          simp [(hNoDev ht hnp d hdec).2.2.2.1] at hr)⟩⟩

noncomputable def ed3FinalizeLivenessCfg (cfg : PartitionCfg3Plus1) :
    ParamClusterLiveness012 cfg isEd3Core012Step Ed3FinalizeInv012 where
  Done := Ed3Finalized
  rank := ed3FinalizeRank
  ReadyCore := fun cid s => cid = 0 ∧ (s.cores.get 0).trapped = false
  rank_eq012 := fun _ _ h012 => by simp [ed3FinalizeRank, h012.1 0 (by decide)]
  done_eq012 := fun _ _ h012 ⟨him, h0t, h0p, h1t, h1p, h2t, h2p⟩ =>
    ⟨ed3_targetImems_eq012 h012 him, by simpa [Core3Done, h012.1 0 (by decide)] using h0t,
     h012.1 0 (by decide) ▸ h0p, h012.1 1 (by decide) ▸ h1t, h012.1 1 (by decide) ▸ h1p,
     h012.1 2 (by decide) ▸ h2t, h012.1 2 (by decide) ▸ h2p⟩
  ready_eq012 := fun _ _ _ h012 ⟨hc0, hnt⟩ => ⟨hc0, h012.1 0 (by decide) ▸ hnt⟩
  done_of_zero := fun s hI hz => by
    have htr : (s.cores.get 0).trapped = true := by
      unfold ed3FinalizeRank at hz
      cases ht : (s.cores.get 0).trapped <;> simp_all
    exact ⟨hI.2.2.2.1, htr, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1,
      hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2⟩
  rank_noninc := fun _ _ hI ⟨_, clk, hc3, hEq⟩ => by
    subst hEq
    exact (ed3Finalize_step_core hc3 clk hI).2.2.2.2.1
  exists_ready := fun s _ hpos => by
    unfold ed3FinalizeRank at hpos
    cases ht : (s.cores.get 0).trapped with
    | true => simp [ht] at hpos
    | false => exact ⟨0, by decide, rfl, rfl⟩
  ready_persist := fun cid s _ hI ⟨hc0, hnt⟩ ⟨c, clk, hc3, hEq⟩ hRankEq => by
    subst hc0 hEq
    obtain ⟨_, _, _, _, _, hDec, _, hTr0⟩ := ed3Finalize_step_core hc3 clk hI
    refine ⟨rfl, ?_⟩
    by_cases hc : c = 0
    · subst hc
      have := hDec rfl hnt
      omega
    · simp [hc, hTr0, hnt]
  ready_dec := fun cid _ clk hI ⟨hc0, hnt⟩ => by
    subst hc0
    exact (ed3Finalize_step_core (by decide) clk hI).2.2.2.2.2.1 rfl hnt

theorem ed3FinalizeLivenessCfg_Done (cfg : PartitionCfg3Plus1) :
    (ed3FinalizeLivenessCfg cfg).Done = Ed3Finalized := by
  rfl

theorem ed3Finalize_universal_bus_ct {s₁ s₂ : BioSystem} {evs : List BioEvent}
    (hR₁ : Ed3FinalizeReady012 s₁) (hR₂ : Ed3FinalizeReady012 s₂)
    (hevs : ∀ ev ∈ evs, isEd3Core012Step ev) :
    (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c s₁ evs = bioBusObsTrace c s₂ evs) ∧
    (∀ c : CoreId, c ≠ 3 → corePcTrace c s₁ evs = corePcTrace c s₂ evs) := by
  suffices hGen : ∀ (es : List BioEvent) (a b : BioSystem),
      Ed3FinalizeInv012 a → Ed3FinalizeInv012 b →
      (a.cores.get 0).trapped = (b.cores.get 0).trapped →
      (∀ ev ∈ es, isEd3Core012Step ev) →
      (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c a es = bioBusObsTrace c b es) ∧
      (∀ c : CoreId, c ≠ 3 → corePcTrace c a es = corePcTrace c b es) from
    hGen evs s₁ s₂ hR₁.1 hR₂.1 (hR₁.2.trans hR₂.2.symm) hevs
  intro es
  induction es with
  | nil =>
    exact fun _ _ hIA hIB _ _ => ⟨fun _ _ => rfl, fun c hc => by
      simp [corePcTrace, ed3FinalizeInv012_pc_eq hIA hIB hc]⟩
  | cons ev rest ih =>
    intro a b hIA hIB hTr hes
    obtain ⟨cid, clk, hc3, rfl⟩ := hes ev (List.mem_cons_self ..)
    obtain ⟨_, _, _, hIA', _, _, hObsA, hTrA⟩ := ed3Finalize_step_core hc3 clk hIA
    obtain ⟨_, _, _, hIB', _, _, hObsB, hTrB⟩ := ed3Finalize_step_core hc3 clk hIB
    obtain ⟨hObsR, hPcR⟩ := ih _ _ hIA' hIB' (by rw [hTrA, hTrB, hTr])
      fun e h => hes e (List.mem_cons_of_mem _ h)
    refine ⟨fun c hc => ?_, fun c hc => by
      simp only [corePcTrace, hPcR c hc, ed3FinalizeInv012_pc_eq hIA hIB hc]⟩
    simp only [bioBusObsTrace]
    by_cases hcc : (cid == c) = true
    · have hEq := beq_iff_eq.mp hcc
      subst hEq
      simp only [hcc, ↓reduceIte, hObsA, hObsB, hTr, hObsR cid hc]
    · simp only [hcc, Bool.false_eq_true, ↓reduceIte, hObsR c hc]

/-- Feeding any secret Ed25519 scalar `rWords` onto FIFO `0` via `feedEdBaseInputs` leaves
Core `3` bit-for-bit untouched (`StateEq3Cfg cfg`) for ANY `cfg : PartitionCfg3Plus1` (both
`fifo3ToCluster3 = false` and `true`) and preserves `Ed3FinalizeInv012`. -/
theorem feedEdBaseInputs_preserves_3plus1 (cfg : PartitionCfg3Plus1)
    (rWords : List (BitVec 32)) (bio : BioSystem) :
    let s := feedEdBaseInputs rWords bio
    StateEq3Cfg cfg bio s ∧
    s.cores = bio.cores ∧ s.coreEnabled = bio.coreEnabled ∧
    s.shared.imems = bio.shared.imems ∧ s.shared.fifoEvents = bio.shared.fifoEvents ∧
    (Ed3FinalizeInv012 bio → Ed3FinalizeInv012 s) := by
  have hPush : ∀ (b : BioSystem) (ws : List (BitVec 32)),
      let s := hostPushFifoWords b 0 ws
      StateEq3Cfg cfg b s ∧ s.cores = b.cores ∧ s.coreEnabled = b.coreEnabled ∧
      s.shared.imems = b.shared.imems ∧ s.shared.fifoEvents = b.shared.fifoEvents := by
    intro b ws
    induction ws generalizing b with
    | nil => exact ⟨.refl cfg b, rfl, rfl, rfl, rfl⟩
    | cons w _ ih =>
      have h1 : StateEq3Cfg cfg b (hostPushFifo b 0 w) :=
        ⟨rfl, rfl, rfl, fun _ => (Vec4.get_set_of_ne b.shared.fifos (by decide) _).symm, rfl, rfl⟩
      obtain ⟨h3, hc, he, hi, hfe⟩ := ih (hostPushFifo b 0 w)
      exact ⟨h1.trans h3, hc, he, hi, hfe⟩
  have hS : feedEdBaseInputs rWords bio = hostPushFifoWords bio 0 rWords := rfl
  obtain ⟨h3, hc, he, hi, hfe⟩ := hPush bio rWords
  refine ⟨h3, hc, he, hi, hfe, fun hI => ?_⟩
  rw [hS]
  unfold Ed3FinalizeInv012 at hI ⊢
  rwa [hc, he, hi]

end

@[expose] public section

/-- **3-BIO Ed25519 Cluster-`012` Bundle (`ed25519_3bio_cluster012Bundle`):**
Valid for **any** `cfg : PartitionCfg3Plus1` (both `fifo3ToCluster3 = false` and `true`). -/
noncomputable def ed25519_3bio_cluster012Bundle (cfg : PartitionCfg3Plus1) :
    Cluster012Bundle cfg where
  Inst := Unit
  SamePub := fun _ _ => True
  Ready := fun _ s => Ed3FinalizeReady012 s
  Inv := fun _ s => Ed3FinalizeInv012 s
  Done := fun _ s => Ed3Finalized s
  EvOk := isEd3Core012Step
  ev_sub := fun _ ⟨cid, _, hc3, hEq⟩ => by
    subst hEq
    dsimp only [isEvent012Cfg]
    exact bne_iff_ne.mpr hc3
  ready_to_inv := fun _ _ hR => ed3FinalizeInv012_of_ready hR
  inv_eq := fun _ _ _ h012 hI => ed3FinalizeInv012_eq012 cfg h012 hI
  inv_confined := fun _ _ hI cid hc3 => ed3FinalizeInv012_confined cfg hI cid hc3
  inv_step := fun _ _ _ hI hev _ _ => ed3FinalizeInv012_step hI hev
  inv_no_fifo3 := fun _ _ _ hI c hc3 => (ed3FinalizeInv012_no_dev hI c hc3).2.2 3
  inv_demux_free := fun _ _ hI =>
    ⟨fun c₁ _ h1 _ hw => absurd hw (ed3FinalizeInv012_no_dev hI c₁ h1).1,
     fun c₁ _ h1 _ hw => absurd hw (ed3FinalizeInv012_no_dev hI c₁ h1).2.1⟩
  inv_fifo_free := fun _ _ hI f _ =>
    ⟨fun c₁ _ h1 _ hw => absurd hw ((ed3FinalizeInv012_no_dev hI c₁ h1).2.2 f).1,
     fun c₁ _ h1 _ hr => absurd hr ((ed3FinalizeInv012_no_dev hI c₁ h1).2.2 f).2⟩
  liveness := fun _ => ed3FinalizeLivenessCfg cfg
  liveness_done := fun _ => ed3FinalizeLivenessCfg_Done cfg
  ct := fun _ _ _ _ _ _ hR₁ hR₂ hevs => ed3Finalize_universal_bus_ct hR₁ hR₂ hevs

/-! ## 4. One-Shot Live `Ed25519_3Bio ⊗ Ghash` `3+1` Headlines & Constructive Non-Vacuity -/

/-- Permitted interleaved event for `Ed25519_3Bio ⊗ Ghash`. -/
def IsEd25519GhashEvent (ev : BioEvent) : Prop :=
  isEd3Core012Step ev ∨ isCore3Step ev ∨ isEventNeutral ev = true

/-- **Master Live `Ed25519_3Bio ⊗ Ghash` `3+1` Composition (`ed25519_3bio_ghash_3plus1_all`):**
One-line instantiation of `compose_with_ghash_core3` proving ALL 8 `3+1` theorems simultaneously
for ANY `cfg : PartitionCfg3Plus1` with `cfg.en3 = true`. -/
theorem ed25519_3bio_ghash_3plus1_all (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true) :
    Ghash3Plus1Package cfg hEn3 (ed25519_3bio_cluster012Bundle cfg) :=
  compose_with_ghash_core3 cfg hEn3 (ed25519_3bio_cluster012Bundle cfg)

/-- Direct 4-core universal-schedule CT + `qImemRam_obs_irrelevant` corollary. -/
theorem ed25519_3bio_ghash_3plus1_universal_ct (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true)
    {t₁ t₂ : GhashCore3Task} {s₁ s₂ : BioSystem} (evs : List BioEvent)
    (hSh : GhashSamePublicShape t₁ t₂) (hFlt : s₁.shared.filter = s₂.shared.filter)
    (hR0₁ : Ed3FinalizeReady012 s₁) (hR0₂ : Ed3FinalizeReady012 s₂)
    (hR3₁ : GhashTaskReady t₁ s₁) (hR3₂ : GhashTaskReady t₂ s₂)
    (hfe₁ : FifoEventsOkCfg cfg s₁.shared.fifoEvents)
    (hfe₂ : FifoEventsOkCfg cfg s₂.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsEd25519GhashEvent ev) :
    (∀ c : CoreId, bioBusObsTrace c s₁ evs = bioBusObsTrace c s₂ evs) ∧
    (∀ c : CoreId, corePcTrace c s₁ evs = corePcTrace c s₂ evs) ∧
    (∀ (stA stB : ImemRamState) (inp : ImemRamIn),
      (qImemRam.stepFn stA.toQ inp.toQ).2 = (qImemRam.stepFn stB.toQ inp.toQ).2) :=
  (ed25519_3bio_ghash_3plus1_all cfg hEn3).2.2.2.2.1 () () t₁ t₂ s₁ s₂ evs trivial hSh hFlt
    hR0₁ hR0₂ hR3₁ hR3₂ hfe₁ hfe₂ hevs

/-- Direct joint 4-core `AllCoresFair` liveness corollary (`Ed3Finalized ∧ GhashTaskDone`). -/
theorem ed25519_3bio_ghash_3plus1_coreFair_liveness
    (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true)
    {task3 : GhashCore3Task} {s₀ : BioSystem} (sched : Nat → BioEvent)
    (hR0 : Ed3FinalizeReady012 s₀) (hR3 : GhashTaskReady task3 s₀)
    (hfe : FifoEventsOkCfg cfg s₀.shared.fifoEvents)
    (hSched : ∀ i, IsEd25519GhashEvent (sched i)) (hFair : AllCoresFair sched) :
    let tr := schedTrace s₀ sched
    BioLeadsTo (fun _ => True) (fun i => Ed3Finalized (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => GhashTaskDone task3 (ghashMbTagY s₀.shared) (tr i)) ∧
    BioLeadsTo (fun _ => True)
      (fun i => Ed3Finalized (tr i) ∧ GhashTaskDone task3 (ghashMbTagY s₀.shared) (tr i)) :=
  (ed25519_3bio_ghash_3plus1_all cfg hEn3).2.2.2.2.2.1 () task3 s₀ sched hR0 hR3 hfe hSched hFair

/-- Direct persistent Core `3` multi-job NIST SP 800-38D GHASH corollary across Cluster `012`
host overlay reloads of `ed25519_3core_c{0,1,2}`. -/
theorem ed25519_3bio_ghash_3plus1_persistent_multijob
    (cfg : PartitionCfg3Plus1) (hEn3 : cfg.en3 = true)
    (hostPrep : BioSharedState → GhashJobSpec → BioSharedState)
    (hPrepSram : ∀ sh j, (hostPrep sh j).imems = sh.imems ∧ (hostPrep sh j).filter = sh.filter)
    (hPrepTag : ∀ sh j, ghashMbTagY (hostPrep sh j) = ghashMbTagY sh)
    (jobsList : List GhashJobSpec) (clksList : List (List (BitVec 30)))
    (s : BioSystem) (jobsDone lastAck : BitVec 32) (curH? : Option GhashBlock)
    (hEn : s.coreEnabled.get 3 = true) (hLen : jobsList.length = clksList.length)
    (hClkLens : ∀ (i : Nat) (hi : i < jobsList.length),
      (clksList[i]'(by omega)).length = ghashJobStepCount jobsList[i])
    (hPoll : GhashCore3PollReady (s.cores.get 3) s.shared jobsDone lastAck)
    (hKey : ∀ h, curH? = some h → GhashCore3KeyInstalled s.shared h)
    (hPreAll : ∀ (j : GhashJobSpec) (sh : BioSharedState) (lA : BitVec 32)
      (h? : Option GhashBlock), j ∈ jobsList → GhashJobPre (hostPrep sh j) lA h? j) :
    let sRel := runTrace s (hostReload012CfgEvs cfg
      (imemWordsOfImage ed25519_3core_c0)
      (imemWordsOfImage ed25519_3core_c1)
      (imemWordsOfImage ed25519_3core_c2))
    StateEq3Cfg cfg s sRel ∧
    ∃ (cFin : BioCoreState) (shFin : BioSharedState) (hFin? : Option GhashBlock)
      (lastAckFin : BitVec 32),
      GhashCore3PollReady cFin shFin (jobsDone + BitVec.ofNat 32 jobsList.length) lastAckFin ∧
      (∀ h, hFin? = some h → GhashCore3KeyInstalled shFin h) ∧
      (jobsList.foldl (fun (st : Option GhashBlock × GhashBlock) j =>
          ghashJobNextModel st.1 st.2 j) (curH?, ghashMbTagY s.shared)) =
        (hFin?, ghashMbTagY shFin) :=
  ghashCore3_persistent_multijob_nist cfg hEn3 hostPrep hPrepSram hPrepTag jobsList clksList s
    jobsDone lastAck curH?
    (imemWordsOfImage ed25519_3core_c0)
    (imemWordsOfImage ed25519_3core_c1)
    (imemWordsOfImage ed25519_3core_c2)
    hEn hLen hClkLens hPoll hKey hPreAll

private theorem ed3_loadWords_go_read (ws : List (BitVec 32)) (start : Nat) (acc : Imem)
    (hfit : start + ws.length ≤ 1024) :
    (∀ k < start, (WordMem.loadWords.go 0#10 start acc ws).readWord (BitVec.ofNat 10 k) =
      acc.readWord (BitVec.ofNat 10 k)) ∧
    (∀ (i : Nat) (hi : i < ws.length),
      (WordMem.loadWords.go 0#10 start acc ws).readWord (BitVec.ofNat 10 (start + i)) = ws[i]) := by
  induction ws generalizing start acc with
  | nil => exact ⟨fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons w rest ih =>
    simp only [WordMem.loadWords.go, BitVec.zero_add]
    obtain ⟨hPre, hAt⟩ := ih (start + 1) (acc.writeWord (BitVec.ofNat 10 start) w) (by
      simp only [List.length_cons] at hfit
      omega)
    refine ⟨fun k hk => (hPre k (by omega)).trans (WordMem.readWord_writeWord_ne acc (fun h => by
      have hv := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, List.length_cons] at hv hfit
      omega) w), fun i hi => ?_⟩
    cases i with
    | zero => simpa using (hPre start (by omega)).trans (WordMem.readWord_writeWord_same ..)
    | succ i' =>
      rw [show start + (i' + 1) = (start + 1) + i' by omega]
      exact hAt i' (by
        simp only [List.length_cons] at hi
        omega)

private theorem ed3_loadWords_imemMatchesImage (c : Fin 3) :
    ImemMatchesImage (({} : Imem).loadWords 0#10 (imemWordsOfImage (imgOfCore c)))
      (imgOfCore c) := by
  have hLen : (imemWordsOfImage (imgOfCore c)).length ≤ 1024 := by
    have h1 := coreImageWords_le_stackWord c
    have h2 := coreStackWord_lt_1024 c
    simp only [imemWordsOfImage, List.length_append, packHalfwordsToWords32_length,
      coreHwLen_exact c, coreRodataLen_exact c]
    unfold coreImageWords coreRodataWord at h1
    omega
  intro idx hidx
  simpa [WordMem.loadWords] using
    (ed3_loadWords_go_read (imemWordsOfImage (imgOfCore c)) 0 {} (by simpa using hLen)).2 idx hidx

private theorem ed3_targetImems_of_imems {im0 im1 im2 im3 : Imem}
    (h0 : ImemMatchesImage im0 (imgOfCore 0))
    (h1 : ImemMatchesImage im1 (imgOfCore 1))
    (h2 : ImemMatchesImage im2 (imgOfCore 2)) :
    TargetImemsLoaded .ed25519_3bio ⟨im0, im1, im2, im3⟩ := by
  intro cid img hImg
  rcases ed3_coreId_cases cid with rfl | rfl | rfl | rfl
  · dsimp only [BioCryptoTarget.coreImage] at hImg
    rcases Option.some.inj hImg with rfl
    exact h0
  · dsimp only [BioCryptoTarget.coreImage] at hImg
    rcases Option.some.inj hImg with rfl
    exact h1
  · dsimp only [BioCryptoTarget.coreImage] at hImg
    rcases Option.some.inj hImg with rfl
    exact h2
  · cases hImg

/-- **Constructive Joint Non-Vacuity Witness (`ed25519_3bio_ghash_3plus1_init_exists`).** -/
theorem ed25519_3bio_ghash_3plus1_init_exists (cfg : PartitionCfg3Plus1) :
    ∃ (sBoot sJob : BioSystem),
      Ed3FinalizeReady012 sBoot ∧ FifoEventsOkCfg cfg sBoot.shared.fifoEvents ∧
      GhashTaskReady .boot sBoot ∧
      Ed3FinalizeReady012 sJob ∧ FifoEventsOkCfg cfg sJob.shared.fifoEvents ∧
      GhashTaskReady
        (.job 0#32 0#32 none
          (.oneShot 1#32 0x50000080#32 (words4ToGhashBlock katTc2H)
            (katTc2Blocks.map words4ToGhashBlock) true true))
        sJob := by
  obtain ⟨c3B, c3J, im3B, im3J, extB, extJ, fltB, fltJ, hGhash⟩ := ghashCore3_init_components
  let c0 : BioCoreState := { ({} : BioCoreState) with pc := 0x0736#32 }
  let c1 : BioCoreState := { ({} : BioCoreState) with pc := 0x06fa#32 }
  let c2 : BioCoreState := { ({} : BioCoreState) with pc := 0x072a#32 }
  let im0 : Imem := ({} : Imem).loadWords 0#10 (imemWordsOfImage (imgOfCore 0))
  let im1 : Imem := ({} : Imem).loadWords 0#10 (imemWordsOfImage (imgOfCore 1))
  let im2 : Imem := ({} : Imem).loadWords 0#10 (imemWordsOfImage (imgOfCore 2))
  have hIm : ∀ im3, TargetImemsLoaded .ed25519_3bio ⟨im0, im1, im2, im3⟩ := fun _ =>
    ed3_targetImems_of_imems (ed3_loadWords_imemMatchesImage 0)
      (ed3_loadWords_imemMatchesImage 1) (ed3_loadWords_imemMatchesImage 2)
  let mkSys (c3 : BioCoreState) (im3 : Imem) (ext : WordMem 30) (flt : FilterConfig) : BioSystem :=
    { cores := ⟨c0, c1, c2, c3⟩, coreEnabled := ⟨true, true, true, true⟩
      shared := { fifos := Vec4.replicate {}, gpio := {}, eventBits := 0#24, fifoEvents := {}
                  imems := ⟨im0, im1, im2, im3⟩, extMem := ext, filter := flt, irqCfg := {} } }
  have hR012 : ∀ c3 im3 ext flt, Ed3FinalizeReady012 (mkSys c3 im3 ext flt) := fun _ im3 _ _ =>
    ⟨⟨rfl, rfl, rfl, hIm im3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨hBoot, hJob⟩ :=
    hGhash c0 c1 c2 im0 im1 im2 true true true (Vec4.replicate {}) 0#24 {}
  exact ⟨mkSys c3B im3B extB fltB, mkSys c3J im3J extJ fltJ,
    hR012 .., fifoEventsOkCfg_default cfg, hBoot,
    hR012 .., fifoEventsOkCfg_default cfg, hJob⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
