/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.Dma3Plus1
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.EndToEnd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.GhashIdlePoll
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Cluster `3` Adapter for Persistent `Ghash` (`BaoWeb3Plus1.GhashCluster3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Zero-Kraken-TCB Core 3 GHASH Task, Ready, Done & Invariant Predicates -/

def isCore3Step (ev : BioEvent) : Prop :=
  ∃ clk, ev = .coreStep 3 clk

theorem isCore3Step_to_dmaEvent3 (ev : BioEvent) (h : isCore3Step ev) :
    isDmaEvent3 ev = true := by
  rcases h with ⟨_, rfl⟩
  rfl

inductive GhashCore3Task where
  | boot
  | job (jobs lastAck : BitVec 32) (curH? : Option GhashBlock) (spec : GhashJobSpec)

def ghashTaskSteps : GhashCore3Task → Nat
  | .boot => ghashBootSteps
  | .job _ _ _ spec => ghashJobStepCount spec

def GhashSamePublicShape : GhashCore3Task → GhashCore3Task → Prop
  | .boot, .boot => True
  | .job _ _ _ (.setKey _ _), .job _ _ _ (.setKey _ _) => True
  | .job _ _ _ (.update _ d1 b1 r1), .job _ _ _ (.update _ d2 b2 r2) =>
    d1 = d2 ∧ b1.length = b2.length ∧ r1 = r2
  | .job _ _ _ (.oneShot _ d1 _ b1 rh1 ry1), .job _ _ _ (.oneShot _ d2 _ b2 rh2 ry2) =>
    d1 = d2 ∧ b1.length = b2.length ∧ rh1 = rh2 ∧ ry1 = ry2
  | _, _ => False

def GhashIdlePc (pc : BitVec 32) : Prop :=
  pc ∈ [0x10#32, 0x14#32, 0x16#32, 0x18#32, 0x1c#32, 0x1e#32, 0x20#32, 0x22#32]

def GhashTaskReady : GhashCore3Task → BioSystem → Prop
  | .boot, s =>
    s.coreEnabled.get 3 = true ∧
    (s.cores.get 3).trapped = false ∧ (s.cores.get 3).pendingWb = none ∧
    (s.cores.get 3).pc = 0#32 ∧
    GhashImemOk s.shared.imems ∧ Ifram0Window0Ok s.shared.filter ∧
    ghashMbCmd s.shared = 0#32
  | .job jobs lastAck curH? spec, s =>
    s.coreEnabled.get 3 = true ∧
    GhashCore3PollReady (s.cores.get 3) s.shared jobs lastAck ∧
    (∀ h, curH? = some h → GhashCore3KeyInstalled s.shared h) ∧
    GhashJobPre s.shared lastAck curH? spec

def GhashTaskDone (task : GhashCore3Task) (initTagY : GhashBlock) (s : BioSystem) : Prop :=
  match task with
  | .boot =>
    s.coreEnabled.get 3 = true ∧
    (s.cores.get 3).trapped = false ∧ (s.cores.get 3).pendingWb = none ∧
    GhashIdlePc (s.cores.get 3).pc ∧
    GhashImemOk s.shared.imems ∧ Ifram0Window0Ok s.shared.filter ∧
    ghashSramWord s.shared ⟨10, by decide⟩ = 0#32 ∧
    ghashSramWord s.shared ⟨11, by decide⟩ = 0#32
  | .job jobs _ curH? spec =>
    let (nextH?, nextTagY) := ghashJobNextModel curH? initTagY spec
    s.coreEnabled.get 3 = true ∧
    (s.cores.get 3).trapped = false ∧ (s.cores.get 3).pendingWb = none ∧
    GhashIdlePc (s.cores.get 3).pc ∧
    GhashImemOk s.shared.imems ∧ Ifram0Window0Ok s.shared.filter ∧
    ghashSramWord s.shared ⟨10, by decide⟩ = jobs + 1#32 ∧
    ghashSramWord s.shared ⟨11, by decide⟩ = ghashJobCmdSeq spec ∧
    (∀ h, nextH? = some h → GhashCore3KeyInstalled s.shared h) ∧
    ghashMbTagY s.shared = nextTagY ∧
    ghashMbBody s.shared ⟨1, by decide⟩ = 0#32 ∧
    ghashMbBody s.shared ⟨15, by decide⟩ = jobs + 1#32 ∧
    ghashMbAck s.shared = ghashJobCmdSeq spec

def GhashDmaInv3 (task : GhashCore3Task) (initTagY : GhashBlock) (s : BioSystem) : Prop :=
  ∃ (s₀ : BioSystem) (clks : List (BitVec 30)),
    GhashTaskReady task s₀ ∧ ghashMbTagY s₀.shared = initTagY ∧
    DmaStateEq3 s { s₀ with
      cores := s₀.cores.set 3
        (bioCoreSteps 3 (s₀.cores.get 3) s₀.shared
          (clks.map fun clk => { quantum := false, clkCount := clk })).1,
      shared :=
        (bioCoreSteps 3 (s₀.cores.get 3) s₀.shared
          (clks.map fun clk => { quantum := false, clkCount := clk })).2 }

end

/-! ## 2. Private Bridges from `Ghash.Driver` + `GhashObsBridge` + `GhashIdlePoll` -/

private noncomputable def ghashTaskPcs : GhashCore3Task → List (BitVec 32)
  | .boot => bootPcs
  | .job _ _ _ (.setKey _ _) => setKeyPcs
  | .job _ _ _ (.update _ _ blocks resetY) => updatePcs blocks.length resetY
  | .job _ _ _ (.oneShot _ _ _ blocks reloadH resetY) => oneShotPcs blocks.length reloadH resetY

private noncomputable def ghashTaskBdmaObs (cfg : FilterConfig) :
    GhashCore3Task → List BioObsEvent
  | .boot => ghashBootBdmaObs cfg
  | .job _ _ _ (.setKey _ _) => ghashSetKeyBdmaObs cfg
  | .job _ _ _ (.update _ dmaBase blocks resetY) =>
    ghashUpdateBdmaObs cfg dmaBase blocks.length resetY
  | .job _ _ _ (.oneShot _ dmaBase _ blocks reloadH resetY) =>
    ghashOneShotBdmaObs cfg dmaBase blocks.length reloadH resetY

private theorem ghashTaskPcs_length (task : GhashCore3Task) :
    (ghashTaskPcs task).length = ghashTaskSteps task := by
  have hP2 : ∀ base k, (fetchPcsOfLeak (btPow2Leak base k)).length = 23 * k := fun base k => by
    induction k with
    | zero => rfl
    | succ k' ih =>
      cases k' with
      | zero => simp [btPow2Leak, btPow2IterLeak, fetchPcsOfLeak]
      | succ _ =>
        simp only [btPow2Leak, fetchPcsOfLeak_append, List.length_append, ih, btPow2IterLeak,
          fetchPcsOfLeak, List.length_cons, List.length_nil]
        omega
  have hIn : ∀ base p j n, (fetchPcsOfLeak (btInnerLeak base p j n)).length = 15 * n :=
    fun base p j n => by
      induction n generalizing j with
      | zero => rfl
      | succ n' ih =>
        cases n' with
        | zero => simp [btInnerLeak, btInnerIterLeak, fetchPcsOfLeak]
        | succ _ =>
          simp only [btInnerLeak, fetchPcsOfLeak_append, List.length_append, ih, btInnerIterLeak,
            fetchPcsOfLeak, List.length_cons, List.length_nil]
          omega
  have hOut : ∀ base p cont,
      (fetchPcsOfLeak (btOuterIterLeak base p cont)).length = 11 + 15 * (p - 1) := fun _ _ _ => by
    simp only [btOuterIterLeak, fetchPcsOfLeak_append, List.length_append, hIn, fetchPcsOfLeak,
      List.length_cons, List.length_nil]
    omega
  have hB6 : ∀ base ra, (fetchPcsOfLeak (buildTableLeak base 6 ra)).length = 1064 := fun _ _ => by
    simp only [buildTableLeak, fetchPcsOfLeak_append, List.length_append, hP2,
      show 6 - 1 = 5 from rfl, btOuterLoopLeak, hOut, fetchPcsOfLeak, List.length_cons,
      List.length_nil]
  have hB4 : ∀ base ra, (fetchPcsOfLeak (buildTableLeak base 4 ra)).length = 306 := fun _ _ => by
    simp only [buildTableLeak, fetchPcsOfLeak_append, List.length_append, hP2,
      show 4 - 1 = 3 from rfl, btOuterLoopLeak, hOut, fetchPcsOfLeak, List.length_cons,
      List.length_nil]
  have hReb : (fetchPcsOfLeak rebuildTablesCoreLeak).length = 3521 := by
    simp only [rebuildTablesCoreLeak, fetchPcsOfLeak_append, List.length_append, hB6, hB4,
      fetchPcsOfLeak, List.length_cons, List.length_nil]
  cases task with
  | boot => exact bootPcs_length
  | job _ _ _ spec =>
    cases spec with
    | setKey _ _ =>
      simp only [ghashTaskPcs, ghashTaskSteps, ghashJobStepCount, setKeyPcs, pollGotCmdLeak,
        dispatchSetKeyLeak, rebuildEpilogueLeak, resetAndStoreTagYLeak, storeTagYLeak,
        finishOkPreAckLeak, commitAckLoopLeak, ghashSetKeySteps, fetchPcsOfLeak_append,
        List.length_append, List.length_cons, List.length_nil, hReb, fetchPcsOfLeak, ↓reduceIte]
    | update _ _ _ resetY =>
      cases resetY <;>
        simp only [ghashTaskPcs, ghashTaskSteps, ghashJobStepCount, updatePcs, pollGotCmdLeak,
          dispatchGhashValLeak, ghashBodyPcs, finishOkPreAckLeak, commitAckLoopLeak,
          ghashUpdateSteps, fetchPcsOfLeak_append, List.length_append, List.length_cons,
          List.length_nil, fetchPcsOfLeak, blockLoopPcs_length, Bool.false_eq_true,
          Bool.not_false, ↓reduceIte] <;>
        omega
    | oneShot _ _ _ _ reloadH resetY =>
      cases reloadH <;> cases resetY <;>
        simp only [ghashTaskPcs, ghashTaskSteps, ghashJobStepCount, oneShotPcs, pollGotCmdLeak,
          dispatchGhashValLeak, rebuildEpilogueLeak, ghashBodyPcs, finishOkPreAckLeak,
          commitAckLoopLeak, ghashOneShotSteps, fetchPcsOfLeak_append, List.length_append,
          List.length_cons, List.length_nil, hReb, fetchPcsOfLeak, blockLoopPcs_length,
          Bool.false_eq_true, ↓reduceIte] <;>
        omega

private theorem ghashTaskPcs_valid (task : GhashCore3Task) :
    ∀ pc ∈ ghashTaskPcs task, pc.toNat ∈ ghashValidPcs := by
  cases task with
  | boot => exact ghash_bootPcs_valid
  | job _ _ _ spec =>
    cases spec with
    | setKey _ _ => exact ghash_setKeyPcs_valid
    | update _ _ blocks resetY => exact ghash_updatePcs_valid blocks.length resetY
    | oneShot _ _ _ blocks reloadH resetY =>
      exact ghash_oneShotPcs_valid blocks.length reloadH resetY

private theorem ghashTask_sameShape_pcs_obs {t₁ t₂ : GhashCore3Task} (cfg : FilterConfig)
    (hSh : GhashSamePublicShape t₁ t₂) :
    ghashTaskPcs t₁ = ghashTaskPcs t₂ ∧
      ghashTaskBdmaObs cfg t₁ = ghashTaskBdmaObs cfg t₂ := by
  cases t₁ with
  | boot =>
    cases t₂ with
    | boot => exact ⟨rfl, rfl⟩
    | job _ _ _ _ => exact hSh.elim
  | job _ _ _ sp1 =>
    cases t₂ with
    | boot => cases sp1 <;> exact hSh.elim
    | job _ _ _ sp2 =>
      cases sp1 <;> cases sp2 <;> try exact hSh.elim
      · exact ⟨rfl, rfl⟩
      · rcases hSh with ⟨rfl, hlen, rfl⟩
        exact ⟨by simp [ghashTaskPcs, hlen], by simp [ghashTaskBdmaObs, hlen]⟩
      · rcases hSh with ⟨rfl, hlen, rfl, rfl⟩
        exact ⟨by simp [ghashTaskPcs, hlen], by simp [ghashTaskBdmaObs, hlen]⟩

private theorem ghashBlockToWords4_words4ToGhashBlock' (w : BioWords4) :
    ghashBlockToWords4 (words4ToGhashBlock w) = w :=
  words4ToBv128_inj (by
    rw [← ghashBlockToBv128_words4ToGhashBlock, ← ghashBlockToBv128_words4ToGhashBlock,
      words4ToGhashBlock_ghashBlockToWords4])

private theorem ghashCore3KeyInstalled_iff' {sh : BioSharedState} {h : GhashBlock} :
    GhashCore3KeyInstalled sh h ↔ GhashCore3KeyLoaded sh (ghashBlockToWords4 h) := by
  have hv : words4ToBv128 (ghashBlockToWords4 h) = ghashBlockToBv128 h := by
    rw [← ghashBlockToBv128_words4ToGhashBlock, words4ToGhashBlock_ghashBlockToWords4]
  unfold GhashCore3KeyInstalled GhashCore3KeyLoaded SramHasShoupTables SramHasTable
    shoupT0 shoupT1 shoupT2 shoupT3 sramWords4 ghashSramWord sramOfShared
  rw [hv]
  exact ⟨fun ⟨h0, h3, h2, h1⟩ =>
      ⟨fun i hi _ => h0 i hi, fun i hi _ => h3 i hi, fun i hi _ => h2 i hi, fun i hi _ => h1 i hi⟩,
    fun ⟨h0, h3, h2, h1⟩ =>
      ⟨fun i hi => h0 i hi (by omega), fun i hi => h3 i hi (by omega),
       fun i hi => h2 i hi (by omega), fun i hi => h1 i hi (by omega)⟩⟩

private theorem ghashBlocksToWords_eq' (bs : List GhashBlock) :
    ghashBlocksToWords bs = blocksToDmaWords (bs.map ghashBlockToWords4) := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [ghashBlocksToWords, blocksToDmaWords, ih]

private theorem ghashTask_ghashJob_exec_and_obs {isOneShot reloadH resetY : Bool}
    {jobs lastAck cmdSeq dmaBase : BitVec 32} {h initTagY : GhashBlock}
    {blocks : List GhashBlock} {s₀ : BioSystem}
    (hRelOk : reloadH = true → isOneShot = true) (hTag : ghashMbTagY s₀.shared = initTagY)
    (hPoll : GhashCore3AtPoll (s₀.cores.get 3) s₀.shared jobs lastAck)
    (hne : cmdSeq ≠ lastAck) (hcmd : mbCmdOfShared s₀.shared = cmdSeq)
    (hop : mbBodyOfShared s₀.shared ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hptr : mbBodyOfShared s₀.shared ⟨2, by decide⟩ = dmaBase)
    (hnum : mbBodyOfShared s₀.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hf0 : (mbBodyOfShared s₀.shared ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hf1 : (mbBodyOfShared s₀.shared ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hbuf : GhashDmaBufOk s₀.shared.filter dmaBase blocks.length)
    (hdmaMem : GhashExtHasBlocks s₀.shared dmaBase blocks)
    (hKeyCond : if reloadH then mbHKeyOfShared s₀.shared = ghashBlockToWords4 h
      else GhashCore3KeyLoaded s₀.shared (ghashBlockToWords4 h))
    (clks : List (BitVec 30))
    (hlen : clks.length =
      (if isOneShot then oneShotPcs (blocks.map ghashBlockToWords4).length reloadH resetY
       else updatePcs (blocks.map ghashBlockToWords4).length resetY).length) :
    let (c₁, sh₁) := bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks)
    BioCoreExec3 (s₀.cores.get 3) s₀.shared clks c₁ sh₁
      (if isOneShot then oneShotPcs blocks.length reloadH resetY
       else updatePcs blocks.length resetY) ∧
    bioBdmaObsList 3 (s₀.cores.get 3) s₀.shared clks =
      (if isOneShot then ghashOneShotBdmaObs s₀.shared.filter dmaBase blocks.length reloadH resetY
       else ghashUpdateBdmaObs s₀.shared.filter dmaBase blocks.length resetY) ∧
    (GhashCore3AtPoll c₁ sh₁ (jobs + 1#32) cmdSeq ∧ mbCmdOfShared sh₁ = cmdSeq) ∧
    GhashCore3KeyInstalled sh₁ h ∧
    ghashMbTagY sh₁ = ghashBlocksAcc h (if resetY then GhashBlock.zero else initTagY) blocks ∧
    ghashMbBody sh₁ ⟨1, by decide⟩ = 0#32 ∧ ghashMbBody sh₁ ⟨15, by decide⟩ = jobs + 1#32 ∧
    ghashMbAck sh₁ = cmdSeq := by
  have hBsLen : (blocks.map ghashBlockToWords4).length = blocks.length := List.length_map ..
  have hdmaV :
      GhashDmaValid s₀.shared.filter dmaBase
        (blocksToDmaWords (blocks.map ghashBlockToWords4)) := by
    refine ⟨hbuf.2.2.1, hbuf.2.2.2.1, ?_⟩
    rw [blocksToDmaWords_length, hBsLen]
    have := hbuf.2.2.2.2
    unfold ghashWindow0End at this
    unfold ifram0Window0End
    omega
  have hExtB : ExtHasDmaBlocks s₀.shared dmaBase (blocks.map ghashBlockToWords4) := fun i hi => by
    have hEq := ghashBlocksToWords_eq' blocks
    rw [hdmaMem i (hEq.symm ▸ hi)]
    grind
  have hNew : mbCmdOfShared s₀.shared ≠ lastAck := hcmd.symm ▸ hne
  have hNumB : mbBodyOfShared s₀.shared ⟨3, by decide⟩ =
      BitVec.ofNat 32 (blocks.map ghashBlockToWords4).length := hBsLen.symm ▸ hnum
  obtain ⟨c₁, sh₁, hEx, hPoll1, hKey1, hTag1, hStat1, hJobs1, hAck1, _, _⟩ :=
    ghash_core3_ghash_exec (isOneShot := isOneShot) (reloadH := reloadH) (resetY := resetY)
      (h := ghashBlockToWords4 h) (blocks := blocks.map ghashBlockToWords4)
      hRelOk clks hlen hPoll hNew hop hptr hNumB hf0 hf1 (hBsLen.symm ▸ hbuf.1)
      (hBsLen.symm ▸ hbuf.2.1) hdmaV hExtB hKeyCond
  obtain ⟨hObs, hCmdEq⟩ :=
    ghash_core3_ghash_bdmaObs (isOneShot := isOneShot) (reloadH := reloadH) (resetY := resetY)
      (h := ghashBlockToWords4 h) (blocks := blocks.map ghashBlockToWords4)
      hRelOk clks hlen hPoll hNew hop hptr hNumB hf0 hf1 (hBsLen.symm ▸ hbuf.1)
      (hBsLen.symm ▸ hbuf.2.1) hdmaV hExtB hKeyCond
  rw [hEx.run_eq] at hCmdEq ⊢
  simp only [hBsLen] at hEx hObs
  refine ⟨hEx, hObs, ⟨hcmd ▸ hPoll1, hCmdEq.trans hcmd⟩, ghashCore3KeyInstalled_iff'.mpr hKey1,
    ?_, hStat1, hJobs1, hAck1.trans hcmd⟩
  change words4ToGhashBlock (mbTagYOfShared sh₁) =
    ghashBlocksAcc h (if resetY then GhashBlock.zero else initTagY) blocks
  rw [hTag1, ghashBioWordsAcc_eq_spec, words4ToGhashBlock_ghashBlockToWords4, List.map_map,
    show (words4ToGhashBlock ∘ ghashBlockToWords4) = id from
      funext words4ToGhashBlock_ghashBlockToWords4, List.map_id]
  cases resetY
  · exact hTag ▸ rfl
  · simp [show words4ToGhashBlock BioWords4.zero = GhashBlock.zero from
      ghashBlockToBv128_inj (by
        rw [ghashBlockToBv128_words4ToGhashBlock, words4ToBv128_zero]
        decide)]

private theorem mkJobDone {s₀ : BioSystem} {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {jobs lastAck cmdSeq : BitVec 32} {curH? : Option GhashBlock} {initTagY h : GhashBlock}
    {spec : GhashJobSpec}
    (hen : s₀.coreEnabled.get 3 = true)
    (hP1 : GhashCore3AtPoll c₁ sh₁ (jobs + 1#32) cmdSeq) (hCmd : ghashJobCmdSeq spec = cmdSeq)
    (hMod : ghashJobNextModel curH? initTagY spec = (some h, ghashMbTagY sh₁))
    (hK : GhashCore3KeyInstalled sh₁ h)
    (hS : ghashMbBody sh₁ ⟨1, by decide⟩ = 0#32)
    (hJ : ghashMbBody sh₁ ⟨15, by decide⟩ = jobs + 1#32)
    (hA : ghashMbAck sh₁ = cmdSeq) :
    GhashTaskDone (.job jobs lastAck curH? spec) initTagY
      { s₀ with cores := s₀.cores.set 3 c₁, shared := sh₁ } := by
  dsimp only [GhashTaskDone]
  rw [hMod, hCmd]
  exact ⟨hen, by simp [Vec4.get_set_same, hP1.1], by simp [Vec4.get_set_same, hP1.2.1],
    by simp [Vec4.get_set_same, hP1.2.2.1, GhashIdlePc],
    hP1.2.2.2.2.1, hP1.2.2.2.2.2.1, hP1.2.2.2.2.2.2.1, hP1.2.2.2.2.2.2.2,
    fun _ hh' => by
      cases hh'
      exact hK, rfl, hS, hJ, hA⟩

private theorem ghashTask_full_exec_and_obs {task : GhashCore3Task} {initTagY : GhashBlock}
    {s₀ : BioSystem} (hR : GhashTaskReady task s₀) (hTag : ghashMbTagY s₀.shared = initTagY)
    (clks : List (BitVec 30)) (hlen : clks.length = ghashTaskSteps task) :
    let (c₁, sh₁) := bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks)
    BioCoreExec3 (s₀.cores.get 3) s₀.shared clks c₁ sh₁ (ghashTaskPcs task) ∧
    bioBdmaObsList 3 (s₀.cores.get 3) s₀.shared clks = ghashTaskBdmaObs s₀.shared.filter task ∧
    (∃ jobs' lastAck', GhashCore3AtPoll c₁ sh₁ jobs' lastAck' ∧ mbCmdOfShared sh₁ = lastAck') ∧
    GhashTaskDone task initTagY { s₀ with cores := s₀.cores.set 3 c₁, shared := sh₁ } := by
  have hlenP : clks.length = (ghashTaskPcs task).length :=
    hlen.trans (ghashTaskPcs_length task).symm
  cases task with
  | boot =>
    rcases hR with ⟨hen, hnt, hnp, hpc, him, hcfg, hcmd0⟩
    obtain ⟨c₁, sh₁, hEx, hPoll, hExtPres⟩ :=
      ghash_core3_boot_exec clks hlenP hnt hnp hpc him hcfg
    rw [hEx.run_eq]
    exact ⟨hEx, ghash_core3_boot_bdmaObs clks hlenP hnt hnp hpc him hcfg,
      ⟨0#32, 0#32, hPoll, (hExtPres ((0x50000004#32).extractLsb' 2 30) (by decide)).trans hcmd0⟩,
      hen, by simp [Vec4.get_set_same, hPoll.1], by simp [Vec4.get_set_same, hPoll.2.1],
      by simp [Vec4.get_set_same, hPoll.2.2.1, GhashIdlePc],
      hPoll.2.2.2.2.1, hPoll.2.2.2.2.2.1, hPoll.2.2.2.2.2.2.1, hPoll.2.2.2.2.2.2.2⟩
  | job jobs lastAck curH? spec =>
    rcases hR with ⟨hen, hPoll, hKeyInst, hPre⟩
    cases spec with
    | setKey cmdSeq h =>
      rcases hPre with ⟨hne, hcmd, hop, hhkey⟩
      change mbCmdOfShared s₀.shared = cmdSeq at hcmd
      have hKeyW : mbHKeyOfShared s₀.shared = ghashBlockToWords4 h := by
        have h1 : words4ToGhashBlock (mbHKeyOfShared s₀.shared) = h := hhkey
        rw [← h1, ghashBlockToWords4_words4ToGhashBlock']
      have hNew : mbCmdOfShared s₀.shared ≠ lastAck := hcmd.symm ▸ hne
      obtain ⟨c₁, sh₁, hEx, hPoll1, hKey1, hTag1, hStat1, hJobs1, hAck1, _⟩ :=
        ghash_core3_setKey_exec clks hlenP hPoll hNew hop hKeyW
      obtain ⟨hObs, hCmdEq⟩ := ghash_core3_setKey_bdmaObs clks hlenP hPoll hNew hop hKeyW
      rw [hEx.run_eq] at hCmdEq ⊢
      have hTagZ : ghashMbTagY sh₁ = GhashBlock.zero := by
        change words4ToGhashBlock (mbTagYOfShared sh₁) = GhashBlock.zero
        rw [hTag1]
        exact ghashBlockToBv128_inj (by
          rw [ghashBlockToBv128_words4ToGhashBlock, words4ToBv128_zero]
          decide)
      exact ⟨hEx, hObs, ⟨jobs + 1#32, cmdSeq, hcmd ▸ hPoll1, hCmdEq.trans hcmd⟩,
        mkJobDone hen (hcmd ▸ hPoll1) rfl (by simp [ghashJobNextModel, hTagZ])
          (ghashCore3KeyInstalled_iff'.mpr hKey1) hStat1 hJobs1 (hAck1.trans hcmd)⟩
    | update cmdSeq dmaBase blocks resetY =>
      rcases hPre with ⟨hne, hcmd, hop, hptr, hnum, hf0, hf1, hbuf, hdmaMem, hSome⟩
      cases curH? with
      | none => simp at hSome
      | some h =>
        have hRes := ghashTask_ghashJob_exec_and_obs (isOneShot := false) (reloadH := false)
          (resetY := resetY) (h := h) (fun h => nomatch h) hTag hPoll hne hcmd hop hptr hnum hf0
          hf1 hbuf hdmaMem (ghashCore3KeyInstalled_iff'.mp (hKeyInst h rfl)) clks
          (by simpa [ghashTaskPcs] using hlenP)
        rcases hRun : bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks) with
          ⟨c₁, sh₁⟩
        rw [hRun] at hRes
        obtain ⟨hEx, hObs, ⟨hP1, hCmd1⟩, hK1, hT1, hS1, hJ1, hA1⟩ := hRes
        exact ⟨hEx, hObs, ⟨jobs + 1#32, cmdSeq, hP1, hCmd1⟩,
          mkJobDone hen hP1 rfl (by simp [ghashJobNextModel, hT1]) hK1 hS1 hJ1 hA1⟩
    | oneShot cmdSeq dmaBase h blocks reloadH resetY =>
      rcases hPre with ⟨hne, hcmd, hop, hptr, hnum, hf0, hf1, hbuf, hdmaMem, hKC⟩
      have hKeyCond : if reloadH then mbHKeyOfShared s₀.shared = ghashBlockToWords4 h
          else GhashCore3KeyLoaded s₀.shared (ghashBlockToWords4 h) := by
        cases hr : reloadH
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hKC ⊢
          exact ghashCore3KeyInstalled_iff'.mp (hKeyInst h hKC)
        · simp only [hr, ↓reduceIte] at hKC ⊢
          have h1 : words4ToGhashBlock (mbHKeyOfShared s₀.shared) = h := hKC
          rw [← h1, ghashBlockToWords4_words4ToGhashBlock']
      have hRes := ghashTask_ghashJob_exec_and_obs (isOneShot := true) (reloadH := reloadH)
        (resetY := resetY) (h := h) (fun _ => rfl) hTag hPoll hne hcmd hop hptr hnum hf0 hf1 hbuf
        hdmaMem hKeyCond clks (by simpa [ghashTaskPcs] using hlenP)
      rcases hRun : bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks) with ⟨c₁, sh₁⟩
      rw [hRun] at hRes
      obtain ⟨hEx, hObs, ⟨hP1, hCmd1⟩, hK1, hT1, hS1, hJ1, hA1⟩ := hRes
      exact ⟨hEx, hObs, ⟨jobs + 1#32, cmdSeq, hP1, hCmd1⟩,
        mkJobDone hen hP1 rfl (by simp [ghashJobNextModel, hT1]) hK1 hS1 hJ1 hA1⟩

private theorem ghashTask_prefix_safe {task : GhashCore3Task} {initTagY : GhashBlock}
    {s₀ : BioSystem} (hR : GhashTaskReady task s₀) (hTag : ghashMbTagY s₀.shared = initTagY)
    (clks : List (BitVec 30)) :
    let (c, sh) := bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks)
    c.trapped = false ∧ c.pendingWb = none ∧ GhashImemOk sh.imems ∧ c.pc.toNat ∈ ghashValidPcs ∧
    NoQuantumAccess 3 c sh ∧
    (ghashTaskSteps task ≤ clks.length →
      GhashTaskDone task initTagY { s₀ with cores := s₀.cores.set 3 c, shared := sh }) := by
  by_cases hlt : clks.length < ghashTaskSteps task
  · let pad := clks ++ List.replicate (ghashTaskSteps task - clks.length) 0#30
    have hPadL : pad.length = ghashTaskSteps task := by
      simp [pad]
      omega
    obtain ⟨hEx, _, _, _⟩ := ghashTask_full_exec_and_obs hR hTag pad hPadL
    have hSafe := hEx.prefix_safe clks.length (by omega)
    have hPc := hEx.pcs_at clks.length (by omega)
    rw [show pad.take clks.length = clks by simp [pad]] at hSafe hPc
    rcases hRun : bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks) with ⟨c, sh⟩
    rw [hRun] at hSafe hPc
    exact ⟨hSafe.1, hSafe.2.1, hSafe.2.2.2.2.2.1,
      hPc ▸ ghashTaskPcs_valid task _ (List.getElem_mem _),
      hSafe.2.2.1, fun hge => absurd hge (by omega)⟩
  · let pre := clks.take (ghashTaskSteps task)
    let post := clks.drop (ghashTaskSteps task)
    obtain ⟨_, _, ⟨_, _, hPoll1, hIdle1⟩, hDone1⟩ :=
      ghashTask_full_exec_and_obs hR hTag pre (by
          simp [pre]
          omega)
    rw [show nonQuantumEnvs clks = nonQuantumEnvs pre ++ nonQuantumEnvs post by
      rw [← List.take_append_drop (ghashTaskSteps task) clks]
      simp [nonQuantumEnvs, pre, post], bioCoreSteps_append]
    rcases hRun1 : bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs pre) with ⟨c1, sh1⟩
    rw [hRun1] at hPoll1 hIdle1 hDone1
    dsimp only at hPoll1 hIdle1 hDone1 ⊢
    have hPost := ghash_core3_idle_prefix hPoll1 hIdle1 post
    rcases hRun2 : bioCoreSteps 3 c1 sh1 (nonQuantumEnvs post) with ⟨c2, sh2⟩
    rw [hRun2] at hPost
    dsimp only at hPost ⊢
    rcases hPost with ⟨hShEq, hnt2, hnp2, _, hInIdle, hNoQ2, _, _, _⟩
    refine ⟨hnt2, hnp2, hShEq.symm ▸ hPoll1.2.2.2.2.1, ghashIdleLoopPcs_valid c2.pc hInIdle,
      hNoQ2, fun _ => ?_⟩
    rw [hShEq]
    cases task with
    | boot =>
      rcases hDone1 with ⟨h1, _, _, _, h5, h6, h7, h8⟩
      exact ⟨h1, by simp [Vec4.get_set_same, hnt2], by simp [Vec4.get_set_same, hnp2],
        by simpa [Vec4.get_set_same, GhashIdlePc, ghashIdleLoopPcs] using hInIdle, h5, h6, h7, h8⟩
    | job _ _ _ _ =>
      rcases hDone1 with ⟨h1, _, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact ⟨h1, by simp [Vec4.get_set_same, hnt2], by simp [Vec4.get_set_same, hnp2],
        by simpa [Vec4.get_set_same, GhashIdlePc, ghashIdleLoopPcs] using hInIdle,
        h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

private theorem ghashTask_prefix_obs_and_pc {task : GhashCore3Task} {initTagY : GhashBlock}
    {s₀ : BioSystem} (hR : GhashTaskReady task s₀) (hTag : ghashMbTagY s₀.shared = initTagY)
    (clks : List (BitVec 30)) :
    let k := clks.length - ghashTaskSteps task
    bioBdmaObsList 3 (s₀.cores.get 3) s₀.shared clks =
      (if clks.length ≤ ghashTaskSteps task then
        (ghashTaskBdmaObs s₀.shared.filter task).take clks.length
       else ghashTaskBdmaObs s₀.shared.filter task ++
        (idlePollBdmaObs s₀.shared.filter (k + 1)).take k) ∧
    (bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks)).1.pc =
      (if h : clks.length < ghashTaskSteps task then
        (ghashTaskPcs task)[clks.length]'(ghashTaskPcs_length task ▸ h)
       else (idlePollPcs (k + 1))[k]'(by
           rw [idlePollPcs_length]
           omega)) := by
  intro k
  by_cases hle : clks.length ≤ ghashTaskSteps task
  · let pad := clks ++ List.replicate (ghashTaskSteps task - clks.length) 0#30
    have hPadL : pad.length = ghashTaskSteps task := by
      simp [pad]
      omega
    obtain ⟨hEx, hObsPad, ⟨_, _, hPoll1, _⟩, _⟩ := ghashTask_full_exec_and_obs hR hTag pad hPadL
    have htk : pad.take clks.length = clks := by simp [pad]
    have hObs := bioBdmaObsList_take 3 (s₀.cores.get 3) s₀.shared pad clks.length
    rw [htk, hObsPad] at hObs
    refine ⟨by simp [hle, hObs], ?_⟩
    by_cases hlt : clks.length < ghashTaskSteps task
    · simp only [hlt, ↓reduceDIte]
      have hPc := hEx.pcs_at clks.length (by omega)
      rwa [htk] at hPc
    · simp only [hlt, ↓reduceDIte]
      rw [show pad = clks by simp [pad, show ghashTaskSteps task - clks.length = 0 by omega]]
        at hPoll1
      have hz : k = 0 := by omega
      simp [hz, idlePollPcs, idlePollLeak, idleEntryLeak, fetchPcsOfLeak, hPoll1.2.2.1]
  · let pre := clks.take (ghashTaskSteps task)
    let post := clks.drop (ghashTaskSteps task)
    have hPostL : post.length = k := by simp [post, k]
    obtain ⟨hEx1, hObs1, ⟨_, _, hPoll1, hIdle1⟩, _⟩ :=
      ghashTask_full_exec_and_obs hR hTag pre (by
          simp [pre]
          omega)
    have hPost := ghash_core3_idle_prefix hPoll1 hIdle1 post
    have hFlt1 :
        (bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs pre)).2.filter =
          s₀.shared.filter := by
      rw [hEx1.run_eq]
      exact hEx1.filter_eq
    have hObsAll := bioBdmaObsList_append 3 (s₀.cores.get 3) s₀.shared pre post
    rw [List.take_append_drop, hObs1, hPost.2.2.2.2.2.2.2.1, hFlt1, hPostL] at hObsAll
    have hPcAll :
        (bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks)).1.pc =
          (idlePollPcs (k + 1))[k]'(by
              rw [idlePollPcs_length]
              omega) := by
      rw [show nonQuantumEnvs clks = nonQuantumEnvs pre ++ nonQuantumEnvs post by
        rw [← List.take_append_drop (ghashTaskSteps task) clks]
        simp [nonQuantumEnvs, pre, post], bioCoreSteps_append]
      simpa only [hPostL] using hPost.2.2.2.1
    exact ⟨by simp [hle, hObsAll],
      by simp [show ¬ clks.length < ghashTaskSteps task by omega, hPcAll]⟩

private theorem ghashCore3_clksOfEvs (evs : List BioEvent) (hevs : ∀ ev ∈ evs, isCore3Step ev) :
    ∃ clks : List (BitVec 30), evs = clks.map fun clk => BioEvent.coreStep 3 clk := by
  induction evs with
  | nil => exact ⟨[], rfl⟩
  | cons ev _ ih =>
    obtain ⟨clk, rfl⟩ := hevs ev (List.mem_cons_self ..)
    obtain ⟨tl, rfl⟩ := ih fun e h => hevs e (List.mem_cons_of_mem _ h)
    exact ⟨clk :: tl, rfl⟩

private theorem corePcTrace_core3Run (s : BioSystem) (clks : List (BitVec 30))
    (hen : s.coreEnabled.get 3 = true) :
    corePcTrace 3 s (clks.map fun clk => BioEvent.coreStep 3 clk) =
      (List.range (clks.length + 1)).map fun k =>
        (bioCoreSteps 3 (s.cores.get 3) s.shared (nonQuantumEnvs (clks.take k))).1.pc := by
  induction clks generalizing s with
  | nil => simp [corePcTrace, nonQuantumEnvs, bioCoreSteps]
  | cons clk rest ih =>
    simp only [List.map_cons, corePcTrace, List.range_succ_eq_map, List.map_map, Function.comp_def,
      List.take_zero, nonQuantumEnvs, List.map_nil, bioCoreSteps, List.cons.injEq, true_and]
    rw [show stepSystem s (.coreStep 3 clk) =
      let p := stepCore 3 (s.cores.get 3) s.shared { quantum := false, clkCount := clk }
      ({ s with cores := s.cores.set 3 p.1, shared := p.2.1 }, some p.2.2) by
        simp [stepSystem, hen]]
    rcases hsc : stepCore 3 (s.cores.get 3) s.shared { quantum := false, clkCount := clk } with
      ⟨c1, sh1, _⟩
    rw [ih { s with cores := s.cores.set 3 c1, shared := sh1 } hen]
    congr 1
    funext k
    simp [Vec4.get_set_same, nonQuantumEnvs, bioCoreSteps, hsc]

private def ghashRankPred (task : GhashCore3Task) (initTagY : GhashBlock)
    (s : BioSystem) (r : Nat) : Prop :=
  ∃ (s₀ : BioSystem) (clks : List (BitVec 30)),
    GhashTaskReady task s₀ ∧ ghashMbTagY s₀.shared = initTagY ∧
    DmaStateEq3 s { s₀ with
      cores := s₀.cores.set 3 (bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks)).1,
      shared := (bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks)).2 } ∧
    r = ghashTaskSteps task - clks.length

private noncomputable def ghashDmaRank (task : GhashCore3Task) (initTagY : GhashBlock)
    (s : BioSystem) : Nat :=
  dmaLeastNat (ghashRankPred task initTagY s)

private theorem ghashTaskDone_eq3 {task : GhashCore3Task} {initTagY : GhashBlock}
    {s₁ s₂ : BioSystem} (h3 : DmaStateEq3 s₁ s₂) (h : GhashTaskDone task initTagY s₁) :
    GhashTaskDone task initTagY s₂ := by
  cases task with
  | boot =>
    rcases h with ⟨h1, h2, h3', h4, h5, h6, h7, h8⟩
    exact ⟨h3.2.1 ▸ h1, h3.1 ▸ h2, h3.1 ▸ h3', h3.1 ▸ h4,
      by simpa [GhashImemOk, h3.2.2.1] using h5, h3.2.2.2.2 ▸ h6,
      by simpa [ghashSramWord, h3.2.2.1] using h7, by simpa [ghashSramWord, h3.2.2.1] using h8⟩
  | job _ _ _ _ =>
    rcases h with ⟨h1, h2, h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h3.2.1 ▸ h1, h3.1 ▸ h2, h3.1 ▸ h3', h3.1 ▸ h4,
      by simpa [GhashImemOk, h3.2.2.1] using h5, h3.2.2.2.2 ▸ h6,
      by simpa [ghashSramWord, h3.2.2.1] using h7, by simpa [ghashSramWord, h3.2.2.1] using h8,
      fun h' hh' => by simpa [GhashCore3KeyInstalled, ghashSramWord, h3.2.2.1] using h9 h' hh',
      by simpa [ghashMbTagY, ghashMbBody, h3.2.2.2.1] using h10,
      by simpa [ghashMbBody, h3.2.2.2.1] using h11, by simpa [ghashMbBody, h3.2.2.2.1] using h12,
      by simpa [ghashMbAck, h3.2.2.2.1] using h13⟩

private theorem ghashTaskReady_en3 {task : GhashCore3Task} {s : BioSystem}
    (h : GhashTaskReady task s) : s.coreEnabled.get 3 = true := by
  cases task with
  | boot => exact h.1
  | job _ _ _ _ => exact h.1

/-! ## 3. Public Zero-Kraken-TCB Theorems for Cluster `3` (`Ghash`) -/

@[expose] public section

theorem ghashDmaInv3_eq3 {task : GhashCore3Task} {initTagY : GhashBlock}
    {s₁ s₂ : BioSystem} (h3 : DmaStateEq3 s₁ s₂) (h : GhashDmaInv3 task initTagY s₁) :
    GhashDmaInv3 task initTagY s₂ := by
  rcases h with ⟨s₀, clks, hR, hTag, hEq⟩
  exact ⟨s₀, clks, hR, hTag, h3.symm.trans hEq⟩

theorem ghashDmaInv3_init {task : GhashCore3Task} {s : BioSystem} (hR : GhashTaskReady task s) :
    GhashDmaInv3 task (ghashMbTagY s.shared) s :=
  ⟨s, [], hR, rfl, ⟨by simp [bioCoreSteps, Vec4.get_set_same], rfl, rfl, rfl, rfl⟩⟩

theorem ghash_dma3_confined {task : GhashCore3Task} {initTagY : GhashBlock} {s : BioSystem}
    (h : GhashDmaInv3 task initTagY s) :
    DmaCore3ConfinedAt (s.cores.get 3) s.shared ∧ NoQuantumAccess 3 (s.cores.get 3) s.shared := by
  rcases h with ⟨s₀, clks, hR, hTag, hEq⟩
  have hSafe := ghashTask_prefix_safe hR hTag clks
  rcases hRun : bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks) with ⟨c, sh⟩
  rw [hRun] at hSafe
  dsimp only [nonQuantumEnvs] at hRun
  rw [hRun] at hEq
  dsimp only at hSafe
  have hcEq : s.cores.get 3 = c := by simpa [Vec4.get_set_same] using hEq.1
  have hConfS : DmaCore3ConfinedAt (s.cores.get 3) s.shared := by
    have hConf := ghash_confined_of_validPc hSafe.1 hSafe.2.1 hSafe.2.2.1 hSafe.2.2.2.1
    rw [hcEq]
    unfold DmaCore3ConfinedAt at hConf ⊢
    simp only [hSafe.1, Bool.false_eq_true, ↓reduceIte, hSafe.2.1] at hConf ⊢
    have hR3 : ∀ a, bioReadWord32 3 s.shared a = bioReadWord32 3 sh a := fun a => by
      unfold bioReadWord32
      rw [hEq.2.2.2.2]
      cases routeAddr sh.filter a <;> simp [hEq.2.2.1, hEq.2.2.2.1]
    simp only [bioFetchHalf, bioFetchWord32, bioReadHalf, hR3]
    exact hConf
  have hEn0 := ghashTaskReady_en3 hR
  have hStepEq := (stepCore_dma3_confined 0#30 hEq hConfS).1
  simp only [stepSystem, hEq.2.1.trans hEn0, hEn0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Vec4.get_set_same] at hStepEq
  exact ⟨hConfS, by
    unfold NoQuantumAccess isWaitingQuantum
    rw [Option.some.inj hStepEq]
    exact hSafe.2.2.2.2.1⟩

private theorem ghash_step_append_clks {s s₀ : BioSystem} {clks : List (BitVec 30)}
    (clk : BitVec 30) (hEn3 : s₀.coreEnabled.get 3 = true)
    (hConf : DmaCore3ConfinedAt (s.cores.get 3) s.shared)
    (hEq : DmaStateEq3 s
      (let p := bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks)
       { s₀ with cores := s₀.cores.set 3 p.1, shared := p.2 })) :
    DmaStateEq3 (stepSystem s (.coreStep 3 clk)).1
      (let p := bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs (clks ++ [clk]))
       { s₀ with cores := s₀.cores.set 3 p.1, shared := p.2 }) := by
  have hStep := (stepCore_dma3_confined clk hEq hConf).2.2.1
  rw [show nonQuantumEnvs (clks ++ [clk]) =
        nonQuantumEnvs clks ++ [{ quantum := false, clkCount := clk }] by simp [nonQuantumEnvs],
      bioCoreSteps_append]
  rcases hRun : bioCoreSteps 3 (s₀.cores.get 3) s₀.shared (nonQuantumEnvs clks) with ⟨c, sh⟩
  rw [hRun] at hStep
  have hSys2 : (stepSystem { s₀ with cores := s₀.cores.set 3 c, shared := sh }
      (.coreStep 3 clk)).1 =
      { s₀ with
        cores := s₀.cores.set 3 (stepCore 3 c sh { quantum := false, clkCount := clk }).1,
        shared := (stepCore 3 c sh { quantum := false, clkCount := clk }).2.1 } := by
    simp [stepSystem, hEn3, Vec4.get_set_same, vec4_set_set_same]
  rw [hSys2] at hStep
  simpa [bioCoreSteps] using hStep

theorem ghash_dma3_step_preserves {task : GhashCore3Task} {initTagY : GhashBlock}
    {s : BioSystem} {ev : BioEvent} (h : GhashDmaInv3 task initTagY s) (hev : isCore3Step ev) :
    GhashDmaInv3 task initTagY (stepSystem s ev).1 := by
  rcases hev with ⟨clk, rfl⟩
  have hConf := (ghash_dma3_confined h).1
  rcases h with ⟨s₀, clks, hR, hTag, hEq⟩
  exact ⟨s₀, clks ++ [clk], hR, hTag,
    ghash_step_append_clks clk (ghashTaskReady_en3 hR) hConf hEq⟩

theorem ghash_dma3_universal_ct {t₁ t₂ : GhashCore3Task} {s₁ s₂ : BioSystem}
    (hSh : GhashSamePublicShape t₁ t₂) (hFlt : s₁.shared.filter = s₂.shared.filter)
    (hR₁ : GhashTaskReady t₁ s₁) (hR₂ : GhashTaskReady t₂ s₂)
    (evs : List BioEvent) (hevs : ∀ ev ∈ evs, isCore3Step ev) :
    bioBdmaObsTrace 3 s₁ evs = bioBdmaObsTrace 3 s₂ evs ∧
      corePcTrace 3 s₁ evs = corePcTrace 3 s₂ evs := by
  obtain ⟨clks, rfl⟩ := ghashCore3_clksOfEvs evs hevs
  have ⟨hPcsEq, hObsEq⟩ := ghashTask_sameShape_pcs_obs s₁.shared.filter hSh
  have hStepsEq : ghashTaskSteps t₁ = ghashTaskSteps t₂ := by
    rw [← ghashTaskPcs_length t₁, ← ghashTaskPcs_length t₂, hPcsEq]
  refine ⟨by rw [bioBdmaObsTrace_coreRun 3 s₁ clks (ghashTaskReady_en3 hR₁),
              bioBdmaObsTrace_coreRun 3 s₂ clks (ghashTaskReady_en3 hR₂),
              (ghashTask_prefix_obs_and_pc hR₁ rfl clks).1,
              (ghashTask_prefix_obs_and_pc hR₂ rfl clks).1, ← hFlt, hStepsEq, hObsEq], ?_⟩
  rw [corePcTrace_core3Run s₁ clks (ghashTaskReady_en3 hR₁),
      corePcTrace_core3Run s₂ clks (ghashTaskReady_en3 hR₂)]
  congr 1
  funext k
  rw [(ghashTask_prefix_obs_and_pc hR₁ rfl (clks.take k)).2,
      (ghashTask_prefix_obs_and_pc hR₂ rfl (clks.take k)).2]
  by_cases hk : (clks.take k).length < ghashTaskSteps t₁
  · have hk2 : (clks.take k).length < ghashTaskSteps t₂ := hStepsEq ▸ hk
    simp only [hk, hk2, ↓reduceDIte]
    grind
  · have hk2 : ¬ (clks.take k).length < ghashTaskSteps t₂ := hStepsEq ▸ hk
    simp only [hk2, ↓reduceDIte, hStepsEq]

end

private theorem ghashDmaRank_step_le {task : GhashCore3Task} {initTagY : GhashBlock}
    {s : BioSystem} (clk : BitVec 30) (hInv : GhashDmaInv3 task initTagY s) :
    ghashDmaRank task initTagY (stepSystem s (.coreStep 3 clk)).1 ≤
      ghashDmaRank task initTagY s - 1 := by
  have hConf := (ghash_dma3_confined hInv).1
  rcases hInv with ⟨s₀, clks, hR, hTag, hEq⟩
  obtain ⟨s₀', clks', hR', hTag', hEq', hrEq⟩ :=
    dmaLeastNat_spec (P := ghashRankPred task initTagY s) ⟨_, s₀, clks, hR, hTag, hEq, rfl⟩
  have hLe := dmaLeastNat_min (P := ghashRankPred task initTagY (stepSystem s (.coreStep 3 clk)).1)
    ⟨s₀', clks' ++ [clk], hR', hTag',
      ghash_step_append_clks clk (ghashTaskReady_en3 hR') hConf hEq', rfl⟩
  change dmaLeastNat _ ≤ dmaLeastNat _ - 1
  simp only [List.length_append, List.length_cons, List.length_nil] at hLe
  omega

public section

noncomputable def ghash_dma3_liveness (task : GhashCore3Task) (initTagY : GhashBlock) :
    DmaClusterLivenessSpec3 isCore3Step (GhashDmaInv3 task initTagY) where
  Done := GhashTaskDone task initTagY
  rank := ghashDmaRank task initTagY
  rank_eq3 := fun s₁ s₂ h3 => by
    have hEq : ghashRankPred task initTagY s₁ = ghashRankPred task initTagY s₂ :=
      funext fun _ => propext
        ⟨fun ⟨s₀, clks, hR, hT, hE, hr⟩ => ⟨s₀, clks, hR, hT, h3.symm.trans hE, hr⟩,
         fun ⟨s₀, clks, hR, hT, hE, hr⟩ => ⟨s₀, clks, hR, hT, h3.trans hE, hr⟩⟩
    simp [ghashDmaRank, hEq]
  done_eq3 := fun _ _ h3 hD => ghashTaskDone_eq3 h3 hD
  done_of_zero := fun s ⟨s₀, clks, hR, hTag, hEq⟩ hz => by
    obtain ⟨s₀', clks', hR', hTag', hEq', hrEq⟩ :=
      dmaLeastNat_spec (P := ghashRankPred task initTagY s) ⟨_, s₀, clks, hR, hTag, hEq, rfl⟩
    change dmaLeastNat _ = 0 at hz
    exact ghashTaskDone_eq3 hEq'.symm
      ((ghashTask_prefix_safe hR' hTag' clks').2.2.2.2.2 (by omega))
  rank_noninc := fun _ _ hInv ⟨clk, hEq⟩ => by
    subst hEq
    have := ghashDmaRank_step_le clk hInv
    omega
  step_dec := fun _ clk hInv hPos => by
    have := ghashDmaRank_step_le clk hInv
    omega

theorem ghash_dma3_liveness_Done (task : GhashCore3Task) (initTagY : GhashBlock) :
    (ghash_dma3_liveness task initTagY).Done = GhashTaskDone task initTagY := by
  rfl

end

@[expose] public section

theorem ghash_dma3_qPicoRv32_core_lift {task : GhashCore3Task} {s : BioSystem}
    (hR : GhashTaskReady task s) (q₀ : PicoRv32State)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel 3 q₀ (s.cores.get 3) s.shared)
    (hNoQEnv : ∀ t, (envs t).quantum = false) :
    let steps := ghashTaskSteps task
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (c' : BioCoreState) (sh' : BioSharedState),
      K ≥ steps ∧ stepEnvs.length = steps ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps 3 (s.cores.get 3) s.shared stepEnvs = (c', sh') ∧
      runPicoCoreStream 3 q₀ s.shared envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel 3 q' c' sh' ∧
      DmaStateEq012 s { s with cores := s.cores.set 3 c', shared := sh' } ∧
      GhashTaskDone task (ghashMbTagY s.shared)
        { s with cores := s.cores.set 3 c', shared := sh' } := by
  intro steps
  let ReachLe : BioCoreState → BioSharedState → Prop := fun c sh =>
    ∃ clks : List (BitVec 30),
      bioCoreSteps 3 (s.cores.get 3) s.shared (nonQuantumEnvs clks) = (c, sh)
  have hPreLe : ∀ c sh t, ReachLe c sh → StepPrecondStream 3 c sh (envs t) := by
    rintro c sh t ⟨clks, hrun⟩
    have hEqEnv : envs t = { quantum := false, clkCount := (envs t).clkCount } := by
      cases he : envs t with
      | mk q clk =>
        have hq := hNoQEnv t
        rw [he] at hq
        subst hq
        rfl
    rw [hEqEnv]
    by_cases hlt : clks.length < steps
    · let pad := clks ++ List.replicate (steps - clks.length) 0#30
      have hPadL : pad.length = steps := by
        simp [pad]
        omega
      obtain ⟨hEx, _, _, _⟩ := ghashTask_full_exec_and_obs hR rfl pad hPadL
      have hSafe := hEx.prefix_safe clks.length (by omega)
      rw [show pad.take clks.length = clks by simp [pad], hrun] at hSafe
      exact hSafe.2.2.2.2.1 _
    · let pre := clks.take steps
      let post := clks.drop steps
      obtain ⟨_, _, ⟨_, _, hPoll1, hIdle1⟩, _⟩ :=
        ghashTask_full_exec_and_obs hR rfl pre (by
            simp [pre]
            omega)
      rw [show nonQuantumEnvs clks = nonQuantumEnvs pre ++ nonQuantumEnvs post by
        rw [← List.take_append_drop steps clks]
        simp [nonQuantumEnvs, pre, post], bioCoreSteps_append] at hrun
      have hIdle := ghash_core3_idle_prefix hPoll1 hIdle1 post
      rcases hRun1 : bioCoreSteps 3 (s.cores.get 3) s.shared (nonQuantumEnvs pre) with ⟨c1, sh1⟩
      rw [hRun1] at hrun hIdle
      dsimp only at hrun hIdle
      rw [hrun] at hIdle
      exact hIdle.2.2.2.2.2.2.1 (envs t).clkCount
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream 3 q₀ (s.cores.get 3) s.shared envs readys t0 steps
      hlive hrel ReachLe ⟨[], rfl⟩ hPreLe
      (fun c sh tRd tWb ⟨clks, hrun⟩ => by
        dsimp only
        rw [hNoQEnv tWb]
        exact ⟨clks ++ [(envs tRd).clkCount], by
          rw [show nonQuantumEnvs (clks ++ [(envs tRd).clkCount]) =
                nonQuantumEnvs clks ++ [{ quantum := false, clkCount := (envs tRd).clkCount }] by
                simp [nonQuantumEnvs],
              bioCoreSteps_append, hrun]
          rfl⟩)
  have hEqNq : stepEnvs = nonQuantumEnvs (stepEnvs.map fun e => e.clkCount) := by
    have hAux : ∀ (es : List BioCoreEnv) (t k : Nat), StreamSampleAligned envs t k es →
        es = nonQuantumEnvs (es.map fun e => e.clkCount) := by
      intro es
      induction es with
      | nil => exact fun _ _ _ => rfl
      | cons e0 _ ih =>
        intro t k ⟨k1, _, tWb, _, _, _, _, _, he0, hRest⟩
        simp only [List.map_cons, nonQuantumEnvs, List.cons.injEq]
        exact ⟨by
          rw [he0]
          simp [hNoQEnv tWb], ih (t + k1) (k - k1) hRest⟩
    exact hAux stepEnvs t0 K hAlign
  let clks := stepEnvs.map fun e => e.clkCount
  obtain ⟨hEx, _, _, hDone⟩ := ghashTask_full_exec_and_obs hR rfl clks (by simp [clks, hLen, steps])
  rcases hRes : bioCoreSteps 3 (s.cores.get 3) s.shared stepEnvs with ⟨c', sh'⟩
  have hResNq : bioCoreSteps 3 (s.cores.get 3) s.shared (nonQuantumEnvs clks) = (c', sh') := by
    rwa [← hEqNq]
  rw [hResNq] at hEx hDone
  rw [hRes] at hRun hRel'
  exact ⟨K, stepEnvs, q', c', sh', hK, hLen, hAlign, hRes, hRun, hRel',
    ⟨fun o ho => (Vec4.get_set_of_ne _ ho.symm _).symm, fun _ _ => rfl,
     fun o ho => (hEx.other_imem_eq o ho).symm, hEx.fifos_eq.symm, hEx.eventBits_eq.symm,
     hEx.fifoEvents_eq.symm⟩, hDone⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
