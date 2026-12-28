/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4.CoreLift
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness

/-!
# 4-Core Kahn Composition, `Safely` & `CoreFair` Liveness (`MlKemSplit4.KahnCompose`)

Composes all 4 cores (`c0..c3`) across ALL **24** ML-KEM binaries via
`KrakenKit.{KahnMultiCore,CoreFairLiveness}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. 4-Core Event-Step Alignment & Key-Injectivity Certificates (All 24 Binaries) -/

/-- Unique 24-bit event bit set by core `cid` in Bank 0 (`c1→bit0, c2→bit1, c3→bit2, c0→bit3`). -/
def coreEvSetMask24 (cid : CoreId) : BitVec 24 :=
  match cid.val with
  | 0 => 8#24 | 1 => 1#24 | 2 => 2#24 | _ => 4#24

/-- Exact `bio.shared.eventBits` determined by the 4-core step vector `p : Vec4 Nat`. -/
def expectedEventBits (fam : MlKem4BioFamily) (p : Vec4 Nat) : BitVec 24 :=
  (if evSetStep fam 1 < p.get 1 then 1#24 else 0#24) |||
  (if evSetStep fam 2 < p.get 2 then 2#24 else 0#24) |||
  (if evSetStep fam 3 < p.get 3 then 4#24 else 0#24) |||
  (if evSetStep fam 0 < p.get 0 then 8#24 else 0#24)

/-- Decidable verification of per-step alignment across `k < N(fam, cid)`. -/
noncomputable def checkSessionIoAlignment (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    (cid : CoreId) : Bool :=
  let n := mlkem4BioSessionLen fam cid
  decide (evSetStep fam cid < n) &&
  (List.range n).all fun k =>
    let io := (symStepInfoAt fam lvl cid k).1
    let cmds := symCmdsAt fam lvl cid k
    let cmds' := symCmdsAt fam lvl cid (k + 1)
    let s := symStateAt fam lvl cid k
    !s.trapped &&
    match io with
    | .pure => cmds' == cmds && k != evSetStep fam cid
    | .fifoPop fid cmd => fid == cid && cmds == cmd :: cmds' && k != evSetStep fam cid
    | .evSet m24 => cmds' == cmds && k == evSetStep fam cid && m24 == coreEvSetMask24 cid
    | .evClr m24 => cmds' == cmds && cid == 0 && m24 == 0xf0#24 && k != evSetStep fam cid
    | .evWait m32 =>
      cmds' == cmds && k != evSetStep fam cid &&
      ((m32 == 1#32 && cid == 2 && k < evSetStep fam 2) ||
       (m32 == 2#32 && cid == 3 && k < evSetStep fam 3) ||
       (m32 == 4#32 && cid == 0 && k < evSetStep fam 0) ||
       (m32 == 8#32 && cid != 0 && evSetStep fam cid < k))
    | .halt => cmds' == cmds && k + 1 == n && k != evSetStep fam cid

/-- Decidable check that distinct step indices `k₁ ≠ k₂ ≤ N` never collide on key. -/
noncomputable def checkSymKeyUnique (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    (cid : CoreId) : Bool :=
  let n := mlkem4BioSessionLen fam cid
  (List.range (n + 1)).all fun k₁ =>
    (List.range (n + 1)).all fun k₂ =>
      if k₁ == k₂ then true
      else
        let s₁ := symStateAt fam lvl cid k₁
        let s₂ := symStateAt fam lvl cid k₂
        let c₁ := (symCmdsAt fam lvl cid k₁).length
        let c₂ := (symCmdsAt fam lvl cid k₂).length
        let spCompat :=
          match s₁.sp0, s₂.sp0 with
          | some v₁, some v₂ => v₁ == v₂
          | _, _ => true
        !(s₁.pc == s₂.pc && s₁.trapped == s₂.trapped && c₁ == c₂ && spCompat)

theorem mlkem4Bio_io_and_key_cert (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId) :
    checkSessionIoAlignment fam lvl cid = true ∧ checkSymKeyUnique fam lvl cid = true :=
  ⟨by
     cases fam <;> cases lvl <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide,
   by
     cases fam <;> cases lvl <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide⟩

theorem evSetStep_lt_sessionLen (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId) :
    evSetStep fam cid < mlkem4BioSessionLen fam cid := by
  have ha := (mlkem4Bio_io_and_key_cert fam lvl cid).1
  unfold checkSessionIoAlignment at ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ha.1

theorem evWait_aligned_at {fam lvl cid k m32} (hk : k < mlkem4BioSessionLen fam cid)
    (heq : (symStepInfoAt fam lvl cid k).1 = .evWait m32) :
    (m32 = 1#32 ∧ cid = 2 ∧ k < evSetStep fam 2) ∨
    (m32 = 2#32 ∧ cid = 3 ∧ k < evSetStep fam 3) ∨
    (m32 = 4#32 ∧ cid = 0 ∧ k < evSetStep fam 0) ∨
    (m32 = 8#32 ∧ cid ≠ 0 ∧ evSetStep fam cid < k) := by
  have ha := (mlkem4Bio_io_and_key_cert fam lvl cid).1
  unfold checkSessionIoAlignment at ha
  simp only [Bool.and_eq_true] at ha
  have hk' := List.all_eq_true.mp ha.2 k (List.mem_range.mpr hk)
  rw [heq] at hk'
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at hk'
  rcases hk'.2.2 with ((h1 | h2) | h3) | h4
  · exact .inl ⟨h1.1.1, h1.1.2, h1.2⟩
  · exact .inr (.inl ⟨h2.1.1, h2.1.2, h2.2⟩)
  · exact .inr (.inr (.inl ⟨h3.1.1, h3.1.2, h3.2⟩))
  · exact .inr (.inr (.inr ⟨h4.1.1, h4.1.2, h4.2⟩))

theorem vec4_set_get_self {α : Type} (v : Vec4 α) (cid : CoreId) :
    v.set cid (v.get cid) = v := by
  rcases v with ⟨a, b, c, d⟩
  rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> rfl

/-! ## 2. 4-Core System Invariant & View-Invariant Computable Rank -/

/-- Exact 4-core invariant at step-vector `p : Vec4 Nat`. -/
def MlKem4BioSysAt (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    (p : Vec4 Nat) (bio : BioSystem) : Prop :=
  (∀ cid : CoreId, bio.coreEnabled.get cid = true) ∧
  (∀ cid : CoreId, p.get cid ≤ mlkem4BioSessionLen fam cid) ∧
  (∀ cid : CoreId,
    SymStateMatches fam lvl cid (symStateAt fam lvl cid (p.get cid))
      (bio.cores.get cid) (bio.shared.imems.get cid)) ∧
  (∀ cid : CoreId, (bio.shared.fifos.get cid).entries = symCmdsAt fam lvl cid (p.get cid)) ∧
  bio.shared.eventBits = expectedEventBits fam p

/-- Existential 4-core Kahn invariant `MlKem4BioSysInv`. -/
def MlKem4BioSysInv (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (bio : BioSystem) : Prop :=
  ∃ p : Vec4 Nat, MlKem4BioSysAt fam lvl p bio

/-- Exact remaining-steps rank for a step vector `p`. -/
def vec4Rank (fam : MlKem4BioFamily) (p : Vec4 Nat) : Nat :=
  (mlkem4BioSessionLen fam 0 - p.get 0) + (mlkem4BioSessionLen fam 1 - p.get 1) +
  (mlkem4BioSessionLen fam 2 - p.get 2) + (mlkem4BioSessionLen fam 3 - p.get 3)

/-- Pure, view-invariant test matching a concrete `(c, im, fifo)` against step `k`. -/
noncomputable def coreMatchesStepKey (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
    (c : BioCoreState) (im : Imem) (fifo : BioFifo) (k : Nat) : Bool :=
  let spW := (4096 - mlkem4BioStackBytes fam lvl) / 4
  let s := symStateAt fam lvl cid k
  c.pc == BitVec.ofNat 32 s.pc && c.trapped == s.trapped &&
  fifo.entries.length == (symCmdsAt fam lvl cid k).length &&
  match s.sp0 with
  | none => true
  | some v => im.readWord (BitVec.ofNat 10 spW) == v

/-- Pure step-index extractor for core `cid` from concrete `BioSystem`. -/
noncomputable def coreStepIdxOf (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
    (bio : BioSystem) : Nat :=
  let n := mlkem4BioSessionLen fam cid
  match (List.range (n + 1)).find?
      (coreMatchesStepKey fam lvl cid (bio.cores.get cid)
        (bio.shared.imems.get cid) (bio.shared.fifos.get cid)) with
  | some k => k
  | none => n

/-- Pure, view-invariant 4-core progress rank on `BioSystem`. -/
noncomputable def mlkem4BioSysRank (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    (bio : BioSystem) : Nat :=
  (mlkem4BioSessionLen fam 0 - coreStepIdxOf fam lvl 0 bio) +
  (mlkem4BioSessionLen fam 1 - coreStepIdxOf fam lvl 1 bio) +
  (mlkem4BioSessionLen fam 2 - coreStepIdxOf fam lvl 2 bio) +
  (mlkem4BioSessionLen fam 3 - coreStepIdxOf fam lvl 3 bio)

private theorem symStateAt_pc_lt (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
    (k : Nat) (hk : k ≤ mlkem4BioSessionLen fam cid) :
    (symStateAt fam lvl cid k).pc < 2 ^ 32 := by
  have hchk : (List.range (mlkem4BioSessionLen fam cid + 1)).all
      (fun i => decide ((symStateAt fam lvl cid i).pc < 2 ^ 32)) = true := by
    cases fam <;> cases lvl <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hchk k (List.mem_range.mpr (by omega)))

theorem coreStepIdxOf_eq_of_sysAt {fam lvl p bio} (h : MlKem4BioSysAt fam lvl p bio)
    (cid : CoreId) : coreStepIdxOf fam lvl cid bio = p.get cid := by
  have hle := h.2.1 cid
  have hm := h.2.2.1 cid
  have hf := h.2.2.2.1 cid
  have huniq := (mlkem4Bio_io_and_key_cert fam lvl cid).2
  let pred := coreMatchesStepKey fam lvl cid (bio.cores.get cid)
    (bio.shared.imems.get cid) (bio.shared.fifos.get cid)
  have hpredTrue : pred (p.get cid) = true := by
    unfold pred coreMatchesStepKey
    simp only [hm.pc, hm.trapped, hf, beq_self_eq_true, Bool.true_and]
    cases hsp : (symStateAt fam lvl cid (p.get cid)).sp0 with
    | none => rfl
    | some v =>
      have hsp0 : (bio.shared.imems.get cid).readWord
          (BitVec.ofNat 10 ((4096 - mlkem4BioStackBytes fam lvl) / 4)) = v := hm.sp 0 v hsp
      rw [hsp0]
      exact beq_self_eq_true v
  have hpredOnly : ∀ k, k ≤ mlkem4BioSessionLen fam cid → pred k = true → k = p.get cid := by
    intro k hk hpk
    refine Classical.byContradiction fun hne => ?_
    have h1 := List.all_eq_true.mp huniq k (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (p.get cid) (List.mem_range.mpr (by omega))
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h2
    unfold pred coreMatchesStepKey at hpk
    simp only [Bool.and_eq_true, beq_iff_eq] at hpk
    have hpcNat : (symStateAt fam lvl cid k).pc = (symStateAt fam lvl cid (p.get cid)).pc := by
      have hn := congrArg BitVec.toNat (hm.pc.symm.trans hpk.1.1.1)
      have hlt1 := symStateAt_pc_lt fam lvl cid k hk
      have hlt2 := symStateAt_pc_lt fam lvl cid (p.get cid) hle
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hn
      exact hn.symm
    have htrEq : (symStateAt fam lvl cid k).trapped =
        (symStateAt fam lvl cid (p.get cid)).trapped := hm.trapped.symm.trans hpk.1.1.2 |>.symm
    have hlenEq : (symCmdsAt fam lvl cid k).length =
        (symCmdsAt fam lvl cid (p.get cid)).length := by rw [← hpk.1.2, hf]
    cases hs1 : (symStateAt fam lvl cid k).sp0 with
    | none => simp [hpcNat, htrEq, hlenEq, hs1] at h2
    | some v₁ =>
      cases hs2 : (symStateAt fam lvl cid (p.get cid)).sp0 with
      | none => simp [hpcNat, htrEq, hlenEq, hs1, hs2] at h2
      | some v₂ =>
        have hp2 := hpk.2
        rw [hs1] at hp2
        have hvEq : v₁ = v₂ := (beq_iff_eq.mp hp2).symm.trans (hm.sp 0 v₂ hs2)
        simp [hpcNat, htrEq, hlenEq, hs1, hs2, hvEq] at h2
  unfold coreStepIdxOf
  change (match (List.range (mlkem4BioSessionLen fam cid + 1)).find? pred with
    | some k => k | none => mlkem4BioSessionLen fam cid) = p.get cid
  cases hfind : (List.range (mlkem4BioSessionLen fam cid + 1)).find? pred with
  | none =>
    exact absurd hpredTrue (List.find?_eq_none.mp hfind (p.get cid) (List.mem_range.mpr (by omega)))
  | some k =>
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    exact hpredOnly k (by omega) (List.find?_some hfind)

theorem mlkem4BioSysRank_eq_vec4Rank {fam lvl p bio} (h : MlKem4BioSysAt fam lvl p bio) :
    mlkem4BioSysRank fam lvl bio = vec4Rank fam p := by
  unfold mlkem4BioSysRank vec4Rank
  rw [coreStepIdxOf_eq_of_sysAt h 0, coreStepIdxOf_eq_of_sysAt h 1,
    coreStepIdxOf_eq_of_sysAt h 2, coreStepIdxOf_eq_of_sysAt h 3]

theorem mlkem4BioSysAt_viewEq {fam lvl p s₁ s₂} (hv : BioCryptoViewEq s₁ s₂)
    (h : MlKem4BioSysAt fam lvl p s₁) : MlKem4BioSysAt fam lvl p s₂ :=
  ⟨fun cid => hv.2.1 ▸ h.1 cid, h.2.1,
    fun cid => by rw [← hv.1, ← hv.2.2.1]; exact h.2.2.1 cid,
    fun cid => by rw [← hv.2.2.2.1]; exact h.2.2.2.1 cid,
    by rw [← hv.2.2.2.2.1]; exact h.2.2.2.2⟩

theorem symStateMatches_init {fam lvl cid c im}
    (him : ImemMatchesBioImg (mlkem4BioImg fam lvl cid) im)
    (hc : c.pc = 0#32 ∧ c.trapped = false ∧ c.pendingWb = none) :
    SymStateMatches fam lvl cid (symStateAt fam lvl cid 0) c im := by
  refine
    { imem := him, pc := hc.1, trapped := hc.2.1, pending := hc.2.2,
      regs := ?_, evMask := (fun _ h => nomatch h), sp := ?_ }
  · intro r v hr
    cases r with
    | x0 =>
      cases hr
      rfl
    | _ => cases hr
  · intro sl _ h
    rcases sl with ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => cases h

theorem mlkem4BioSysAt_init (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) {bio0 : BioSystem}
    (hR : CryptoBioReadyState 15#4 (MlKem4BioImemsLoaded fam lvl) bio0) :
    MlKem4BioSysAt fam lvl ⟨0, 0, 0, 0⟩ (feedMlKem4BioSession bio0) := by
  refine ⟨fun cid => by
      change bio0.coreEnabled.get cid = true
      rw [hR.1 cid]
      rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide,
    fun cid => by rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _,
    fun cid => by
      have hc := hR.2.1 cid (by rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      have hz0 : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid = 0 := by
        rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> rfl
      rw [hz0]
      exact symStateMatches_init (hR.2.2.2.2.2.2 cid) ⟨hc.1, hc.2.1, hc.2.2.1⟩,
    fun cid => by
      have hpush : ∀ (f : BioFifo) (a b : BitVec 32), f.entries = [] →
          ((f.push a).push b).entries = [a, b] := fun f a b he => by
        unfold BioFifo.push BioFifo.writable Bio.Verify.BioIsa.bioFifoDepth
        simp [he]
      unfold feedMlKem4BioSession symCmdsAt runSymPrefix mlkem4BioSessionCmds
      rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> exact hpush _ _ _ (hR.2.2.2.1 _),
    by
      have hev0 : expectedEventBits fam ⟨0, 0, 0, 0⟩ = 0#24 := by
        unfold expectedEventBits
        simp [Vec4.get]
      rw [hev0]
      exact hR.2.2.2.2.1⟩

theorem mlkem4BioSysAt_rank_zero_done {fam lvl p bio} (h : MlKem4BioSysAt fam lvl p bio)
    (hz : vec4Rank fam p = 0) : MlKem4BioAllDone fam lvl bio := by
  unfold vec4Rank at hz
  have hp : ∀ cid : CoreId, p.get cid = mlkem4BioSessionLen fam cid := fun cid => by
    have hle := h.2.1 cid
    rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> omega
  have hev : expectedEventBits fam p = 0x0f#24 := by
    unfold expectedEventBits
    rw [hp 0, hp 1, hp 2, hp 3]
    simp [evSetStep_lt_sessionLen fam lvl 0, evSetStep_lt_sessionLen fam lvl 1,
      evSetStep_lt_sessionLen fam lvl 2, evSetStep_lt_sessionLen fam lvl 3]
  refine ⟨fun cid => (h.2.2.1 cid).imem, h.2.2.2.2.trans hev, fun cid => ?_⟩
  have hsym := mlkem4Bio_symTrace_cert fam lvl cid
  have hm := h.2.2.1 cid
  have hf := h.2.2.2.1 cid
  rw [hp cid] at hm hf
  exact ⟨hm.trapped.trans hsym.2.1, hm.regs .x3 3329#32 hsym.2.2.2.2.1,
    hm.sp 0 4#32 hsym.2.2.2.1, hm.sp 2 0x6ba8f301#32 hsym.2.2.2.2.2.1, hf.trans hsym.2.2.1⟩

/-! ## 3. Universal Step Preservation, Deadlock-Freedom & `CoreFair` Liveness -/

private theorem expectedEventBits_and_not_f0 (fam : MlKem4BioFamily) (p : Vec4 Nat) :
    expectedEventBits fam p &&& ~~~0xf0#24 = expectedEventBits fam p := by
  unfold expectedEventBits
  by_cases h1 : evSetStep fam 1 < p.get 1 <;> by_cases h2 : evSetStep fam 2 < p.get 2 <;>
  by_cases h3 : evSetStep fam 3 < p.get 3 <;> by_cases h0 : evSetStep fam 0 < p.get 0 <;>
  simp only [h1, h2, h3, h0, ↓reduceIte] <;> decide

private theorem expectedEventBits_or_set (fam : MlKem4BioFamily) (p : Vec4 Nat) (cid : CoreId) :
    expectedEventBits fam p ||| coreEvSetMask24 cid =
      expectedEventBits fam (p.set cid (evSetStep fam cid + 1)) := by
  unfold expectedEventBits coreEvSetMask24
  rcases p with ⟨p0, p1, p2, p3⟩
  rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> (
    simp only [Vec4.get, Vec4.set, Nat.lt_succ_self, ↓reduceIte]
    by_cases h0 : evSetStep fam 0 < p0 <;> by_cases h1 : evSetStep fam 1 < p1 <;>
    by_cases h2 : evSetStep fam 2 < p2 <;> by_cases h3 : evSetStep fam 3 < p3 <;>
    simp [h0, h1, h2, h3])

private theorem expectedEventBits_same_of_ne (fam : MlKem4BioFamily) (p : Vec4 Nat) (cid : CoreId)
    (hne : p.get cid ≠ evSetStep fam cid) :
    expectedEventBits fam (p.set cid (p.get cid + 1)) = expectedEventBits fam p := by
  have hiff : evSetStep fam cid < p.get cid + 1 ↔ evSetStep fam cid < p.get cid := by omega
  unfold expectedEventBits
  rcases p with ⟨p0, p1, p2, p3⟩
  rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;>
    simp [Vec4.get, Vec4.set] at hiff ⊢ <;> simp [hiff]

theorem agg_ev_bit_iff (sh : BioSharedState) (i : Nat) (hi : i < 4) :
    ((1#32 <<< i) &&& sh.aggregatedEvents) ≠ 0#32 ↔ sh.eventBits.getLsbD i = true := by
  unfold BioSharedState.aggregatedEvents
  have h1i : (1#32 <<< i : BitVec 32).getLsbD i = true := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have h0jDec : ∀ (a b : Fin 32), a.val < 4 → b.val ≠ a.val →
      (1#32 <<< a.val : BitVec 32).getLsbD b.val = false := by decide
  constructor
  · intro hne
    refine Classical.byContradiction fun hf => hne ?_
    have hxf : sh.eventBits.getLsbD i = false := by cases hxi : sh.eventBits.getLsbD i <;> simp_all
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases hij : j = i
    · subst hij
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append, show j < 24 by omega,
        ↓reduceIte, hxf, Bool.and_false, BitVec.getLsbD_zero]
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero,
        h0jDec ⟨i, by omega⟩ ⟨j, hj⟩ hi hij, Bool.false_and]
  · intro ht heq
    have h0 := congrArg (fun v : BitVec 32 => v.getLsbD i) heq
    simp only [BitVec.getLsbD_and, h1i, BitVec.getLsbD_append, show i < 24 by omega,
      ↓reduceIte, ht, Bool.and_self, BitVec.getLsbD_zero] at h0
    exact Bool.noConfusion h0

theorem evMask_and_agg_iff {fam : MlKem4BioFamily} {p : Vec4 Nat}
    (sh : BioSharedState) (b : Fin 4) (hb : sh.eventBits = expectedEventBits fam p) :
    ((1#32 <<< b.val) &&& sh.aggregatedEvents) ≠ 0#32 ↔
      match b.val with
      | 0 => evSetStep fam 1 < p.get 1
      | 1 => evSetStep fam 2 < p.get 2
      | 2 => evSetStep fam 3 < p.get 3
      | _ => evSetStep fam 0 < p.get 0 := by
  rw [agg_ev_bit_iff sh b.val b.isLt, hb]
  unfold expectedEventBits
  by_cases h0 : evSetStep fam 0 < p.get 0 <;> by_cases h1 : evSetStep fam 1 < p.get 1 <;>
  by_cases h2 : evSetStep fam 2 < p.get 2 <;> by_cases h3 : evSetStep fam 3 < p.get 3 <;>
  (rcases b with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => simp [h0, h1, h2, h3])

private theorem vec4Rank_set_succ {fam p cid} (hlt : p.get cid < mlkem4BioSessionLen fam cid) :
    vec4Rank fam (p.set cid (p.get cid + 1)) + 1 = vec4Rank fam p := by
  unfold vec4Rank
  rcases p with ⟨p0, p1, p2, p3⟩
  rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;>
    (simp [Vec4.get, Vec4.set] at hlt ⊢; omega)

/-- Core `cid` at step `p.get cid` is ready to advance on `.coreStep cid clk`. -/
def CoreCanAdvance (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) (cid : CoreId)
    (p : Vec4 Nat) (bio : BioSystem) : Prop :=
  p.get cid < mlkem4BioSessionLen fam cid ∧
  match (symStepInfoAt fam lvl cid (p.get cid)).1 with
  | .evWait m32 => (m32 &&& bio.shared.aggregatedEvents) ≠ 0#32
  | _ => True

/-- **Exact Per-Core Step Dichotomy (`mlkem4BioSysAt_coreStep`):** -/
theorem mlkem4BioSysAt_coreStep {fam lvl p bio} (h : MlKem4BioSysAt fam lvl p bio)
    (cid : CoreId) (clk : BitVec 30) :
    (CoreCanAdvance fam lvl cid p bio →
      MlKem4BioSysAt fam lvl (p.set cid (p.get cid + 1))
        (stepSystem bio (.coreStep cid clk)).1 ∧
      (stepSystem bio (.coreStep cid clk)).2 = (symStepInfoAt fam lvl cid (p.get cid)).2.status ∧
      bioCoreStepObs cid (bio.cores.get cid) bio.shared { quantum := false, clkCount := clk } =
        (symStepInfoAt fam lvl cid (p.get cid)).2 ∧
      (∀ o, o ≠ cid → (stepSystem bio (.coreStep cid clk)).1.cores.get o = bio.cores.get o) ∧
      (∀ o, o ≠ cid → (stepSystem bio (.coreStep cid clk)).1.shared.imems.get o =
        bio.shared.imems.get o) ∧
      (stepSystem bio (.coreStep cid clk)).1.shared.filter = bio.shared.filter ∧
      (stepSystem bio (.coreStep cid clk)).1.shared.extMem = bio.shared.extMem ∧
      (∀ c w, (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 ≤ w → w < 1024 →
        ((stepSystem bio (.coreStep cid clk)).1.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
          (bio.shared.imems.get c).readWord (BitVec.ofNat 10 w))) ∧
    (¬ CoreCanAdvance fam lvl cid p bio →
      (stepSystem bio (.coreStep cid clk)).1 = bio) := by
  have hen := h.1 cid
  have hle := h.2.1 cid
  have hstut : ∀ st,
      stepCore cid (bio.cores.get cid) bio.shared { quantum := false, clkCount := clk } =
        (bio.cores.get cid, bio.shared, st) →
      (stepSystem bio (.coreStep cid clk)).1 = bio := fun st hsc => by
    unfold stepSystem
    simp only [hen, hsc, vec4_set_get_self]
    cases bio
    rfl
  by_cases hlt : p.get cid < mlkem4BioSessionLen fam cid
  · have halign := (mlkem4Bio_io_and_key_cert fam lvl cid).1
    unfold checkSessionIoAlignment at halign
    simp only [Bool.and_eq_true, decide_eq_true_eq] at halign
    have hkAl := List.all_eq_true.mp halign.2 (p.get cid) (List.mem_range.mpr hlt)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkAl
    have hsnd := mlkem4Bio_step_at_sound fam lvl cid hlt (h.2.2.1 cid)
    dsimp only at hsnd
    have hle' : ∀ o : CoreId, (p.set cid (p.get cid + 1)).get o ≤ mlkem4BioSessionLen fam o :=
      fun o => by
        by_cases ho : o = cid
        · subst ho
          rw [Vec4.get_set_same]
          omega
        · rw [Vec4.get_set_of_ne _ (Ne.symm ho)]
          exact h.2.1 o
    have hotherSym : ∀ (c' : BioCoreState) (sh' : BioSharedState),
        (∀ o, o ≠ cid → sh'.imems.get o = bio.shared.imems.get o) →
        SymStateMatches fam lvl cid (symStateAt fam lvl cid (p.get cid + 1)) c'
          (sh'.imems.get cid) →
        ∀ o, SymStateMatches fam lvl o
          (symStateAt fam lvl o ((p.set cid (p.get cid + 1)).get o))
          ((bio.cores.set cid c').get o) (sh'.imems.get o) := fun c' sh' ho hself o => by
      by_cases eqo : o = cid
      · subst eqo
        simpa [Vec4.get_set_same] using hself
      · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo), ho o eqo]
        exact h.2.2.1 o
    have hotherFifo : ∀ (sh' : BioSharedState),
        (∀ o, o ≠ cid → sh'.fifos.get o = bio.shared.fifos.get o) →
        (sh'.fifos.get cid).entries = symCmdsAt fam lvl cid (p.get cid + 1) →
        ∀ o, (sh'.fifos.get o).entries =
          symCmdsAt fam lvl o ((p.set cid (p.get cid + 1)).get o) := fun sh' ho hself o => by
      by_cases eqo : o = cid
      · subst eqo
        simpa [Vec4.get_set_same] using hself
      · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), ho o eqo]
        exact h.2.2.2.1 o
    have hobsEq : ∀ {c' sh' ops obs},
        CoreObsExec cid (bio.cores.get cid) bio.shared [clk] c' sh' ops
          [(bio.cores.get cid).pc] [obs] →
        (stepSystem bio (.coreStep cid clk)).1 =
          { bio with cores := bio.cores.set cid c', shared := sh' } ∧
        (stepSystem bio (.coreStep cid clk)).2 = obs.status ∧
        bioCoreStepObs cid (bio.cores.get cid) bio.shared { quantum := false, clkCount := clk } =
          obs := by
      intro c' sh' ops obs hobs
      have hsc := hobs.io.run_eq
      have hot := hobs.obs_eq
      simp only [nonQuantumEnvs, bioCoreSteps, bioCoreObsTrace,
        List.map_cons, List.map_nil] at hsc hot
      rcases hstep : stepCore cid (bio.cores.get cid) bio.shared
        { quantum := false, clkCount := clk } with ⟨c1, sh1, st1⟩
      rw [hstep] at hsc hot
      simp only [List.cons.injEq, and_true] at hot
      cases hsc
      exact ⟨by unfold stepSystem; simp [hen, hstep],
        by unfold stepSystem; simp [hen, hstep, ← hot],
        by unfold bioCoreStepObs; rw [hstep]; exact hot⟩
    generalize hinfo : symStepInfoAt fam lvl cid (p.get cid) = info at hsnd hkAl ⊢
    rcases info with ⟨io, obs⟩
    dsimp only at hsnd hkAl ⊢
    have hcanNonWait : (match io with | .evWait _ => False | _ => True) →
        CoreCanAdvance fam lvl cid p bio := fun hn =>
      ⟨hlt, by rw [hinfo]; cases io <;> first | trivial | exact False.elim hn⟩
    have mkSimple : ∀ {c' sh' ops}
        (hobs : CoreObsExec cid (bio.cores.get cid) bio.shared [clk] c' sh' ops
          [(bio.cores.get cid).pc] [obs])
        (hm' : SymStateMatches fam lvl cid (symStateAt fam lvl cid (p.get cid + 1)) c'
          (sh'.imems.get cid))
        (hImEq : sh'.imems = bio.shared.imems)
        (hFltEq : sh'.filter = bio.shared.filter) (hExtEq : sh'.extMem = bio.shared.extMem)
        (hFo : ∀ o, o ≠ cid → sh'.fifos.get o = bio.shared.fifos.get o)
        (hFc : (sh'.fifos.get cid).entries = symCmdsAt fam lvl cid (p.get cid + 1))
        (hEv : sh'.eventBits = expectedEventBits fam (p.set cid (p.get cid + 1))),
        MlKem4BioSysAt fam lvl (p.set cid (p.get cid + 1))
          (stepSystem bio (.coreStep cid clk)).1 ∧
        (stepSystem bio (.coreStep cid clk)).2 = obs.status ∧
        bioCoreStepObs cid (bio.cores.get cid) bio.shared { quantum := false, clkCount := clk } =
          obs ∧
        (∀ o, o ≠ cid → (stepSystem bio (.coreStep cid clk)).1.cores.get o = bio.cores.get o) ∧
        (∀ o, o ≠ cid → (stepSystem bio (.coreStep cid clk)).1.shared.imems.get o =
          bio.shared.imems.get o) ∧
        (stepSystem bio (.coreStep cid clk)).1.shared.filter = bio.shared.filter ∧
        (stepSystem bio (.coreStep cid clk)).1.shared.extMem = bio.shared.extMem ∧
        (∀ c w, (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 ≤ w → w < 1024 →
          ((stepSystem bio (.coreStep cid clk)).1.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
            (bio.shared.imems.get c).readWord (BitVec.ofNat 10 w)) := by
      intro c' sh' ops hobs hm' hImEq hFltEq hExtEq hFo hFc hEv
      have ⟨hsys, hst, hstepObs⟩ := hobsEq hobs
      rw [hsys]
      exact ⟨⟨h.1, hle', hotherSym c' sh' (fun _ _ => by rw [hImEq]) hm',
          hotherFifo sh' hFo hFc, hEv⟩,
        hst, hstepObs, fun o ho => Vec4.get_set_of_ne _ (Ne.symm ho) _,
        fun _ _ => by rw [hImEq], hFltEq, hExtEq, fun _ _ _ _ => by rw [hImEq]⟩
    cases io with
    | pure =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkAl
      obtain ⟨c', sh', hobs, hm', hsec, hoIm, hfi, hev⟩ := hsnd clk
      have ⟨hsys, hst, hstepObs⟩ := hobsEq hobs
      refine ⟨fun _ => ?_, fun hn => absurd (hcanNonWait trivial) hn⟩
      rw [hsys]
      exact ⟨⟨h.1, hle', hotherSym c' sh' hoIm hm',
          hotherFifo sh' (fun _ _ => by rw [hfi]) (by rw [hfi, h.2.2.2.1 cid, hkAl.2.1]),
          by rw [hev, h.2.2.2.2, expectedEventBits_same_of_ne fam p cid hkAl.2.2]⟩,
        hst, hstepObs, fun o ho => Vec4.get_set_of_ne _ (Ne.symm ho) _, hoIm,
        hobs.io.comm_eq.2.2.2.2.1, hobs.io.comm_eq.2.2.2.1, fun o w hge hw => by
          by_cases ho : o = cid
          · subst ho
            exact hsec w hge hw
          · rw [hoIm o ho]⟩
    | fifoPop fid cmd =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkAl
      rcases hkAl.2 with ⟨⟨rfl, hcmds⟩, hneEv⟩
      have hent : (bio.shared.fifos.get fid).entries =
          cmd :: symCmdsAt fam lvl fid (p.get fid + 1) := (h.2.2.2.1 fid).trans hcmds
      obtain ⟨c', hobs, hm'⟩ := hsnd.2 _ hent clk
      have hpopEnt : ((bio.shared.fifos.get fid).pop.2).entries =
          symCmdsAt fam lvl fid (p.get fid + 1) := by
        cases hf : bio.shared.fifos.get fid with
        | mk es lr =>
          simp only [hf] at hent
          simp [BioFifo.pop, hent]
      exact ⟨fun _ => mkSimple hobs hm' rfl rfl rfl
          (fun o ho => Vec4.get_set_of_ne _ (Ne.symm ho) _)
          (by rw [Vec4.get_set_same]; exact hpopEnt)
          (by rw [h.2.2.2.2, expectedEventBits_same_of_ne fam p fid hneEv]),
        fun hn => absurd (hcanNonWait trivial) hn⟩
    | evSet m24 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hkAl
      rcases hkAl.2 with ⟨⟨hcmds, hkEq⟩, rfl⟩
      obtain ⟨c', hobs, hm'⟩ := hsnd clk
      exact ⟨fun _ => mkSimple hobs hm' rfl rfl rfl (fun _ _ => rfl)
          (by rw [h.2.2.2.1 cid, hcmds])
          (by dsimp only; rw [h.2.2.2.2, hkEq, expectedEventBits_or_set]),
        fun hn => absurd (hcanNonWait trivial) hn⟩
    | evClr m24 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkAl
      rcases hkAl.2 with ⟨⟨⟨hcmds, _⟩, rfl⟩, hneEv⟩
      obtain ⟨c', hobs, hm'⟩ := hsnd clk
      exact ⟨fun _ => mkSimple hobs hm' rfl rfl rfl (fun _ _ => rfl)
          (by rw [h.2.2.2.1 cid, hcmds])
          (by dsimp only; rw [h.2.2.2.2, expectedEventBits_and_not_f0,
            expectedEventBits_same_of_ne fam p cid hneEv]),
        fun hn => absurd (hcanNonWait trivial) hn⟩
    | evWait m32 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkAl
      rcases hkAl.2 with ⟨⟨hcmds, hneEv⟩, _⟩
      refine ⟨fun hcan => ?_, fun hncan => ?_⟩
      · have hrdy : (m32 &&& bio.shared.aggregatedEvents) ≠ 0#32 := by
          have hc := hcan.2
          rw [hinfo] at hc
          exact hc
        obtain ⟨c', hobs, hm'⟩ := hsnd.2.2.2 hrdy clk
        exact mkSimple hobs hm' rfl rfl rfl (fun _ _ => rfl)
          (by rw [h.2.2.2.1 cid, hcmds])
          (by rw [h.2.2.2.2, expectedEventBits_same_of_ne fam p cid hneEv])
      · have hblk : (m32 &&& bio.shared.aggregatedEvents) = 0#32 :=
          Classical.byContradiction fun hne => hncan ⟨hlt, by rw [hinfo]; exact hne⟩
        exact hstut _ (hsnd.2.2.1 hblk _)
    | halt =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkAl
      rcases hkAl.2 with ⟨⟨hcmds, _⟩, hneEv⟩
      obtain ⟨hobs, hm'⟩ := hsnd clk
      exact ⟨fun _ => mkSimple hobs hm' rfl rfl rfl (fun _ _ => rfl)
          (by rw [h.2.2.2.1 cid, hcmds])
          (by rw [h.2.2.2.2, expectedEventBits_same_of_ne fam p cid hneEv]),
        fun hn => absurd (hcanNonWait trivial) hn⟩
  · have heq : p.get cid = mlkem4BioSessionLen fam cid := by omega
    have htr : (bio.cores.get cid).trapped = true := by
      have hm := h.2.2.1 cid
      rw [heq] at hm
      exact hm.trapped.trans (mlkem4Bio_symTrace_cert fam lvl cid).2.1
    exact ⟨fun hcan => absurd hcan.1 hlt,
      fun _ => hstut (.blocked .trapped) (by unfold stepCore; simp [htr])⟩

/-- **Universal `NoQuantumAccess` across All 4 Cores:** -/
theorem mlkem4BioSysAt_noQuantum {fam lvl p bio} (h : MlKem4BioSysAt fam lvl p bio)
    (cid : CoreId) : NoQuantumAccess cid (bio.cores.get cid) bio.shared := by
  by_cases hlt : p.get cid < mlkem4BioSessionLen fam cid
  · have hsnd := mlkem4Bio_step_at_sound fam lvl cid hlt (h.2.2.1 cid)
    dsimp only at hsnd
    generalize hinfo : symStepInfoAt fam lvl cid (p.get cid) = info at hsnd
    rcases info with ⟨io, obs⟩
    have hnoQ : ∀ {c' sh' ops obs'},
        CoreObsExec cid (bio.cores.get cid) bio.shared [0#30] c' sh' ops
          [(bio.cores.get cid).pc] [obs'] →
        NoQuantumAccess cid (bio.cores.get cid) bio.shared :=
      fun hobs => (hobs.io.prefix_safe 0 (by simp)).2.1
    cases io with
    | pure =>
      obtain ⟨_, _, hobs, _⟩ := hsnd 0#30
      exact hnoQ hobs
    | fifoPop fid cmd =>
      have halign := (mlkem4Bio_io_and_key_cert fam lvl cid).1
      unfold checkSessionIoAlignment at halign
      simp only [Bool.and_eq_true] at halign
      have hkAl := List.all_eq_true.mp halign.2 (p.get cid) (List.mem_range.mpr hlt)
      rw [hinfo] at hkAl
      simp only [Bool.and_eq_true, beq_iff_eq] at hkAl
      rcases hkAl.2.1 with ⟨rfl, hcmds⟩
      obtain ⟨_, hobs, _⟩ := hsnd.2 _ ((h.2.2.2.1 fid).trans hcmds) 0#30
      exact hnoQ hobs
    | evSet _ | evClr _ =>
      obtain ⟨_, hobs, _⟩ := hsnd 0#30
      exact hnoQ hobs
    | halt =>
      obtain ⟨hobs, _⟩ := hsnd 0#30
      exact hnoQ hobs
    | evWait m32 =>
      by_cases hblk : (m32 &&& bio.shared.aggregatedEvents) = 0#32
      · exact noQuantumAccess_of_stepCore_nonQuantum cid (bio.cores.get cid) bio.shared 0#30
          (by rw [hsnd.2.2.1 hblk]; intro hc; cases hc)
          (by rw [hsnd.2.2.1 hblk]; intro hc; cases hc)
      · obtain ⟨_, hobs, _⟩ := hsnd.2.2.2 hblk 0#30
        exact hnoQ hobs
  · have heq : p.get cid = mlkem4BioSessionLen fam cid := by
      have := h.2.1 cid
      omega
    have hm := h.2.2.1 cid
    rw [heq] at hm
    exact noQuantumAccess_of_trapped cid (bio.cores.get cid) bio.shared
      (hm.trapped.trans (mlkem4Bio_symTrace_cert fam lvl cid).2.1)

/-- **Universal Crypto-Environment Event Preservation & Monotonicity:** -/
theorem mlkem4BioSysAt_env_step {fam lvl p bio} (h : MlKem4BioSysAt fam lvl p bio)
    {ev : BioEvent} (hEv : IsCryptoEnvBioEvent ev) :
    (MlKem4BioSysAt fam lvl p (stepSystem bio ev).1 ∧
      BioCryptoViewEq (stepSystem bio ev).1 bio) ∨
    (∃ cid : CoreId, p.get cid < mlkem4BioSessionLen fam cid ∧
      MlKem4BioSysAt fam lvl (p.set cid (p.get cid + 1)) (stepSystem bio ev).1) := by
  cases ev with
  | host _ | dmaReqSet _ => cases hEv
  | pinChange rawPins =>
    have hv := stepSystem_pinChange_viewEq bio rawPins
    exact .inl ⟨mlkem4BioSysAt_viewEq hv.symm h, hv.symm⟩
  | quantumTick mask qclks =>
    have hv := stepSystem_quantumTick_viewEq bio mask qclks fun cid _ =>
      mlkem4BioSysAt_noQuantum h cid
    exact .inl ⟨mlkem4BioSysAt_viewEq hv h, hv.symm⟩
  | coreStep cid clk =>
    have hs := mlkem4BioSysAt_coreStep h cid clk
    by_cases hcan : CoreCanAdvance fam lvl cid p bio
    · exact .inr ⟨cid, hcan.1, (hs.1 hcan).1⟩
    · rw [hs.2 hcan]
      exact .inl ⟨h, BioCryptoViewEq.refl bio⟩

/-- **Universal Deadlock-Freedom (`mlkem4Bio_kahn_progress`, All 24 Binaries):** -/
theorem mlkem4Bio_kahn_progress {fam lvl p bio} (h : MlKem4BioSysAt fam lvl p bio)
    (hpos : 0 < vec4Rank fam p) : ∃ cid : CoreId, CoreCanAdvance fam lvl cid p bio := by
  have hcanOf : ∀ (cid : CoreId) (hlt : p.get cid < mlkem4BioSessionLen fam cid)
      (hwait : ∀ m32, (symStepInfoAt fam lvl cid (p.get cid)).1 = .evWait m32 →
        (m32 &&& bio.shared.aggregatedEvents) ≠ 0#32),
      CoreCanAdvance fam lvl cid p bio := fun cid hlt hwait =>
    ⟨hlt, by cases heq : (symStepInfoAt fam lvl cid (p.get cid)).1 with
      | evWait m32 => exact hwait m32 heq
      | _ => trivial⟩
  have hltEv := evSetStep_lt_sessionLen fam lvl
  by_cases h1 : p.get 1 ≤ evSetStep fam 1
  · have hlt1 : p.get 1 < mlkem4BioSessionLen fam 1 := by
      have := hltEv 1
      omega
    refine ⟨1, hcanOf 1 hlt1 fun m32 heq => ?_⟩
    rcases evWait_aligned_at hlt1 heq with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hlt1'⟩ <;>
      first | exact absurd hc (by decide) | omega
  · have h1gt : evSetStep fam 1 < p.get 1 := by omega
    by_cases h2 : p.get 2 ≤ evSetStep fam 2
    · have hlt2 : p.get 2 < mlkem4BioSessionLen fam 2 := by
        have := hltEv 2
        omega
      refine ⟨2, hcanOf 2 hlt2 fun m32 heq => ?_⟩
      rcases evWait_aligned_at hlt2 heq with ⟨rfl, _, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hlt2'⟩
      · exact (evMask_and_agg_iff bio.shared ⟨0, by decide⟩ h.2.2.2.2).mpr h1gt
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · omega
    · have h2gt : evSetStep fam 2 < p.get 2 := by omega
      by_cases h3 : p.get 3 ≤ evSetStep fam 3
      · have hlt3 : p.get 3 < mlkem4BioSessionLen fam 3 := by
          have := hltEv 3
          omega
        refine ⟨3, hcanOf 3 hlt3 fun m32 heq => ?_⟩
        rcases evWait_aligned_at hlt3 heq with ⟨_, hc, _⟩ | ⟨rfl, _, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hlt3'⟩
        · exact absurd hc (by decide)
        · exact (evMask_and_agg_iff bio.shared ⟨1, by decide⟩ h.2.2.2.2).mpr h2gt
        · exact absurd hc (by decide)
        · omega
      · have h3gt : evSetStep fam 3 < p.get 3 := by omega
        by_cases h0 : p.get 0 < mlkem4BioSessionLen fam 0
        · refine ⟨0, hcanOf 0 h0 fun m32 heq => ?_⟩
          rcases evWait_aligned_at h0 heq with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨rfl, _, _⟩ | ⟨_, hc, _⟩
          · exact absurd hc (by decide)
          · exact absurd hc (by decide)
          · exact (evMask_and_agg_iff bio.shared ⟨2, by decide⟩ h.2.2.2.2).mpr h3gt
          · exact absurd rfl hc
        · have h0gt : evSetStep fam 0 < p.get 0 := by
            have := hltEv 0
            omega
          have ⟨cid, hcid⟩ : ∃ cid : CoreId, p.get cid < mlkem4BioSessionLen fam cid := by
            unfold vec4Rank at hpos
            by_cases hc1 : p.get 1 < mlkem4BioSessionLen fam 1
            · exact ⟨1, hc1⟩
            · by_cases hc2 : p.get 2 < mlkem4BioSessionLen fam 2
              · exact ⟨2, hc2⟩
              · exact ⟨3, by omega⟩
          refine ⟨cid, hcanOf cid hcid fun m32 heq => ?_⟩
          rcases evWait_aligned_at hcid heq with
            ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, _, _⟩
          · exact (evMask_and_agg_iff bio.shared ⟨0, by decide⟩ h.2.2.2.2).mpr h1gt
          · exact (evMask_and_agg_iff bio.shared ⟨1, by decide⟩ h.2.2.2.2).mpr h2gt
          · exact (evMask_and_agg_iff bio.shared ⟨2, by decide⟩ h.2.2.2.2).mpr h3gt
          · exact (evMask_and_agg_iff bio.shared ⟨3, by decide⟩ h.2.2.2.2).mpr h0gt

/-- **4-Core `CoreFair` Scheduler-Fair Termination Theorem:** -/
theorem mlkem4Bio_fair_terminates_coreFair (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    {bio0 : BioSystem} (hR : CryptoBioReadyState 15#4 (MlKem4BioImemsLoaded fam lvl) bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedMlKem4BioSession bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : ActiveCoresFair evs 15#4) :
    LeadsTo (fun _ => True) (fun i => MlKem4BioAllDone fam lvl (tr i)) := by
  exact fair_terminates_of_coreFair_done (Inv := MlKem4BioSysInv fam lvl)
    (Done := MlKem4BioAllDone fam lvl) (rank := mlkem4BioSysRank fam lvl)
    (EvOk := IsCryptoEnvBioEvent) (activeMask := 15#4)
    (h0 ▸ ⟨⟨0, 0, 0, 0⟩, mlkem4BioSysAt_init fam lvl hR⟩) hEv hStep
    (by
      rintro s ev ⟨p, hp⟩ hev
      rcases mlkem4BioSysAt_env_step hp hev with ⟨h1, _⟩ | ⟨cid, _, h2⟩
      · exact ⟨p, h1⟩
      · exact ⟨p.set cid (p.get cid + 1), h2⟩)
    (by
      rintro s ev ⟨p, hp⟩ hev
      rw [mlkem4BioSysRank_eq_vec4Rank hp]
      rcases mlkem4BioSysAt_env_step hp hev with ⟨h1, _⟩ | ⟨cid, hlt, h2⟩
      · rw [mlkem4BioSysRank_eq_vec4Rank h1]
        exact Nat.le_refl _
      · rw [mlkem4BioSysRank_eq_vec4Rank h2]; have := vec4Rank_set_succ hlt; omega)
    (by
      rintro s ⟨p, hp⟩ hpos
      rw [mlkem4BioSysRank_eq_vec4Rank hp] at hpos
      obtain ⟨cid, hcan⟩ := mlkem4Bio_kahn_progress hp hpos
      refine ⟨cid, by rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide,
        fun clk => ?_⟩
      rw [mlkem4BioSysRank_eq_vec4Rank hp,
        mlkem4BioSysRank_eq_vec4Rank ((mlkem4BioSysAt_coreStep hp cid clk).1 hcan).1]
      have := vec4Rank_set_succ hcan.1
      omega)
    (by
      rintro s ev cid ⟨p, hp⟩ hev hltS hEq clk
      rcases mlkem4BioSysAt_env_step hp hev with ⟨h1, hv⟩ | ⟨c', hlt', h2⟩
      · have hcan : CoreCanAdvance fam lvl cid p s :=
          Classical.byContradiction fun hnc => by
            have hlt0 := hltS 0#30
            rw [(mlkem4BioSysAt_coreStep hp cid 0#30).2 hnc] at hlt0
            exact Nat.lt_irrefl _ hlt0
        have hcan' : CoreCanAdvance fam lvl cid p (stepSystem s ev).1 := by
          refine ⟨hcan.1, ?_⟩
          have hagg : (stepSystem s ev).1.shared.aggregatedEvents = s.shared.aggregatedEvents := by
            unfold BioSharedState.aggregatedEvents
            rw [hv.2.2.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1]
          rw [hagg]
          exact hcan.2
        rw [mlkem4BioSysRank_eq_vec4Rank h1,
          mlkem4BioSysRank_eq_vec4Rank ((mlkem4BioSysAt_coreStep h1 cid clk).1 hcan').1]
        have := vec4Rank_set_succ hcan.1
        omega
      · rw [mlkem4BioSysRank_eq_vec4Rank hp, mlkem4BioSysRank_eq_vec4Rank h2] at hEq
        have := vec4Rank_set_succ hlt'
        omega)
    hFair fun s ⟨p, hp⟩ hz =>
      mlkem4BioSysAt_rank_zero_done hp ((mlkem4BioSysRank_eq_vec4Rank hp).symm.trans hz)

/-- **4-Core `Safely` Theorem (`mlkem4Bio_safely`, All 24 Binaries):** -/
theorem mlkem4Bio_safely (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) {bio0 : BioSystem}
    (hR : CryptoBioReadyState 15#4 (MlKem4BioImemsLoaded fam lvl) bio0) :
    Safely cryptoEnvStepTrans (MlKem4BioAllDone fam lvl) (feedMlKem4BioSession bio0) :=
  ⟨MlKem4BioSysInv fam lvl, ⟨⟨0, 0, 0, 0⟩, mlkem4BioSysAt_init fam lvl hR⟩, fun _ ⟨p, hp⟩ =>
    if hz : vec4Rank fam p = 0 then .inl (mlkem4BioSysAt_rank_zero_done hp hz)
    else
      .inr ⟨MlKem4BioSysInv fam lvl, fun _ hEv =>
        match mlkem4BioSysAt_env_step hp hEv with
        | .inl ⟨h1, _⟩ => ⟨p, h1⟩
        | .inr ⟨cid, _, h2⟩ => ⟨p.set cid (p.get cid + 1), h2⟩,
        fun _ => id⟩⟩

/-- **Universal Multi-Step IMEM, NoQuantum & Secret-SRAM Preservation (All 24 Binaries):** -/
theorem mlkem4Bio_steps_preserve_imem_and_secrets (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    {bio0 bio1 : BioSystem} {evs : List BioEvent}
    (hR : CryptoBioReadyState 15#4 (MlKem4BioImemsLoaded fam lvl) bio0)
    (hSteps : BioSystemSteps evs (feedMlKem4BioSession bio0) bio1)
    (hEvs : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    MlKem4BioImemsLoaded fam lvl bio1.shared.imems ∧
    (∀ cid : CoreId, NoQuantumAccess cid (bio1.cores.get cid) bio1.shared) ∧
    (∀ (cid : CoreId) (w : Nat),
      (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 ≤ w → w < 1024 →
      (bio1.shared.imems.get cid).readWord (BitVec.ofNat 10 w) =
        (bio0.shared.imems.get cid).readWord (BitVec.ofNat 10 w)) := by
  have hgo : ∀ (s0 s1 : BioSystem) (es : List BioEvent),
      BioSystemSteps es s0 s1 → (∀ ev ∈ es, IsCryptoEnvBioEvent ev) →
      MlKem4BioSysInv fam lvl s0 →
      MlKem4BioSysInv fam lvl s1 ∧
      (∀ (c : CoreId) (w : Nat), (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 ≤ w → w < 1024 →
        (s1.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
          (s0.shared.imems.get c).readWord (BitVec.ofNat 10 w)) := by
    intro s0 s1 es hst hevs hinv
    induction hst with
    | nil _ => exact ⟨hinv, fun _ _ _ _ => rfl⟩
    | @cons ev rest sA sMid sB h1 _ ih =>
      have hev1 := hevs ev (List.mem_cons_self ..)
      rcases hinv with ⟨p, hp⟩
      have hStep1 : MlKem4BioSysInv fam lvl sMid ∧
          (∀ (c : CoreId) (w : Nat), (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 ≤ w → w < 1024 →
            (sMid.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
              (sA.shared.imems.get c).readWord (BitVec.ofNat 10 w)) := by
        rw [← h1]
        cases ev with
        | host _ | dmaReqSet _ => cases hev1
        | pinChange rawPins =>
          have hv := stepSystem_pinChange_viewEq sA rawPins
          exact ⟨⟨p, mlkem4BioSysAt_viewEq hv.symm hp⟩, fun _ _ _ _ => by rw [← hv.2.2.1]⟩
        | quantumTick mask qclks =>
          have hv := stepSystem_quantumTick_viewEq sA mask qclks fun o _ =>
            mlkem4BioSysAt_noQuantum hp o
          exact ⟨⟨p, mlkem4BioSysAt_viewEq hv hp⟩, fun _ _ _ _ => by rw [hv.2.2.1]⟩
        | coreStep cid clk =>
          have hs := mlkem4BioSysAt_coreStep hp cid clk
          by_cases hcan : CoreCanAdvance fam lvl cid p sA
          · exact ⟨⟨p.set cid (p.get cid + 1), (hs.1 hcan).1⟩, (hs.1 hcan).2.2.2.2.2.2.2⟩
          · rw [hs.2 hcan]
            exact ⟨⟨p, hp⟩, fun _ _ _ _ => rfl⟩
      obtain ⟨hinv', hsec'⟩ := ih (fun e hm => hevs e (List.mem_cons_of_mem _ hm)) hStep1.1
      exact ⟨hinv', fun c w hge hw => (hsec' c w hge hw).trans (hStep1.2 c w hge hw)⟩
  obtain ⟨⟨p1, hp1⟩, hsec⟩ := hgo _ _ _ hSteps hEvs ⟨⟨0, 0, 0, 0⟩, mlkem4BioSysAt_init fam lvl hR⟩
  exact ⟨fun c => (hp1.2.2.1 c).imem, fun c => mlkem4BioSysAt_noQuantum hp1 c, hsec⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4
