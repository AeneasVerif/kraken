/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ `lkTempStateLe_dec` (`SingleFile/UnivMpzBoundLeLvlDec`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) unconditional OOM-safe
temporary-handle `lk_dec` step `lkTempStateLe_dec` over `LkTempStateLe`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlDec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base (lkLevelMemDet_of_nat_det)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (liveCtor_objTag liveCtor_ctorGet)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LiveLevelsIn liveLevelsIn_mono_on)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLvlDec leaked arch imports: {arch.toList}"

private theorem lkDecRc1_st_props_b (hdr : LeanObjHdr) :
    (hdr.rc = lkRcStuckSt → lkDecRc1 hdr = hdr ∧ lkRcIsLastRef hdr.rc = false) ∧
    (1 ≤ hdr.rc.toNat → hdr.rc.toNat < 2 ^ 31 →
      (lkRcIsLastRef hdr.rc = true ↔ hdr.rc.toNat = 1) ∧
      (lkRcIsLastRef hdr.rc = false →
        (lkDecRc1 hdr).rc.toNat = hdr.rc.toNat - 1 ∧
        1 ≤ (lkDecRc1 hdr).rc.toNat ∧ (lkDecRc1 hdr).rc.toNat < 2 ^ 31 ∧
        (lkDecRc1 hdr).tag = hdr.tag ∧ (lkDecRc1 hdr).other = hdr.other ∧
        (lkDecRc1 hdr).csSz = hdr.csSz)) := by
  constructor
  · intro hst; refine ⟨?_, by rw [hst]; decide⟩
    unfold lkDecRc1; rw [hst]
    have h1 : ¬ (1 < lkRcStuckSt.toNat ∧ lkRcStuckSt.toNat < 2 ^ 31) := by decide
    have h2 : ¬ (lkRcStickyDrop.toNat < lkRcStuckSt.toNat ∧ lkRcStuckSt.toNat < 0xFFFFFFFF) := by
      decide
    rw [ite_eq_right h1, ite_eq_right h2]
  · intro h1 hlt
    have hlast : lkRcIsLastRef hdr.rc = true ↔ hdr.rc.toNat = 1 := by
      unfold lkRcIsLastRef lkRcLastMt; simp only [Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (h | h)
        · rw [h]; rfl
        · rw [h] at hlt; exfalso; revert hlt; decide
      · intro heq; left; exact BitVec.eq_of_toNat_eq heq
    refine ⟨hlast, fun hnf => ?_⟩
    have hne1 : hdr.rc.toNat ≠ 1 := fun h => by rw [hlast.mpr h] at hnf; cases hnf
    have hcond : 1 < hdr.rc.toNat ∧ hdr.rc.toNat < 2 ^ 31 := ⟨by omega, hlt⟩
    unfold lkDecRc1; rw [ite_eq_left hcond]
    have hsub : (hdr.rc - 1#32).toNat = hdr.rc.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact ⟨hsub, by dsimp only; rw [hsub]; omega, by dsimp only; rw [hsub]; omega, rfl, rfl, rfl⟩

private theorem lkInDegNew_zero_same (H0 : LkHeapMap) (addrs : List (BitVec 64)) (q : BitVec 64) :
    lkInDegNew H0 H0 addrs q = 0 := by
  induction addrs with
  | nil => rfl
  | cons p ps ih =>
    simp only [lkInDegNew, ih, Nat.add_zero]
    cases h : H0 p <;> simp

private theorem lkInDegNew_congr {H0 H1 H2 : LkHeapMap} {addrs : List (BitVec 64)} {q : BitVec 64}
    (h : ∀ p ∈ addrs, H0 p = none →
      (match H1 p with | some o => o.pay.children.count q | none => 0) =
      (match H2 p with | some o => o.pay.children.count q | none => 0)) :
    lkInDegNew H0 H1 addrs q = lkInDegNew H0 H2 addrs q := by
  induction addrs with
  | nil => rfl
  | cons p ps ih =>
    simp only [lkInDegNew]
    have htl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases h0 : H0 p with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte, htl]
      congr 1; exact h p List.mem_cons_self h0
    | some _ => simp [htl]

private theorem lkInDegNew_erase {H0 H : LkHeapMap} {addrs : List (BitVec 64)} {p q : BitVec 64}
    (hnd : addrs.Nodup) (hmem : p ∈ addrs) :
    lkInDegNew H0 H addrs q =
      (if (H0 p).isNone then match H p with | some o => o.pay.children.count q | none => 0 else 0) +
      lkInDegNew H0 H (addrs.erase p) q := by
  induction addrs with
  | nil => cases hmem
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨_, hnd'⟩
    by_cases hxp : x = p
    · subst hxp; rw [List.erase_cons_head]; rfl
    · have hmem' : p ∈ xs := (List.mem_cons.mp hmem).elim (fun h => absurd h.symm hxp) id
      simp only [List.erase_cons, beq_eq_false_iff_ne.mpr hxp, Bool.false_eq_true, ↓reduceIte,
        lkInDegNew]
      rw [ih hnd' hmem']; omega

private theorem lkInDegNew_eq_zero_forall {H0 H : LkHeapMap} {addrs : List (BitVec 64)}
    {q : BitVec 64} (h : lkInDegNew H0 H addrs q = 0) :
    ∀ p ∈ addrs, H0 p = none → ∀ o, H p = some o → q ∉ o.pay.children := by
  induction addrs with
  | nil => intro _ hp; cases hp
  | cons x xs ih =>
    simp only [lkInDegNew] at h
    intro p hp h0p o ho
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [h0p, Option.isNone_none, ↓reduceIte, ho] at h
      exact List.count_eq_zero.mp (by omega)
    · exact ih (by omega) p hp' h0p o ho


private theorem twoZoneEdge_to_child {H : LkHeapMap} {p q : BitVec 64}
    (he : TwoZoneEdge H LkPersistMap.empty p q) :
    ∃ o, H p = some o ∧ q ∈ o.pay.children := by
  rcases he with ⟨_, objs, _, ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hne, _⟩⟩, hm⟩ |
    ⟨elems, ⟨_, _, ⟨o, _, ho, _, hp⟩ | ⟨_, _, _, hne, _⟩⟩, hm⟩
  · exact ⟨o, ho, by rw [hp]; exact hm⟩
  · cases hne
  · exact ⟨o, ho, by rw [hp]; exact hm⟩
  · cases hne

private def LkTempWorklistOk (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (budget : Nat)
    (H_init H_curr : LkHeapMap) (Q : List (BitVec 64)) (H_queued : LkHeapMap)
    (pending : List (BitVec 64)) (T_rest : BitVec 64 → Nat) : Prop :=
  LkAlgLevelHeapInvLe H0 R0 ∧
  LkHeapWf H_curr ∧ LkHeapNoDanglingH H_curr ∧
  (∀ p, rcSupp T_rest p → LkLiveObjAtH H_curr p) ∧
  (∀ p o, H0 p = none → H_curr p = some o → LkTempLvlObj o) ∧
  LkHeapLeOn (LkProtected H0 H_init T_rest) H_init H_curr ∧
  (∀ p, LkProtected H0 H_init T_rest p → LkProtected H0 H_curr T_rest p) ∧
  Q.Nodup ∧ (∀ p, (∃ o, H_queued p = some o) ↔ p ∈ Q) ∧
  (∀ p, H_curr p = none ∨ H_queued p = none) ∧
  (∀ p o, H_queued p = some o → H0 p = none ∧ ∀ c ∈ o.pay.children, LkLiveObjAtH H_curr c) ∧
  (∀ c ∈ pending, LkLiveObjAtH H_curr c) ∧
  ∃ addrs : List (BitVec 64),
    addrs.Nodup ∧ (∀ p, (∃ o, H_curr p = some o) ↔ p ∈ addrs) ∧
    (addrs.filter (fun p => (H0 p).isNone)).length + Q.length ≤ budget ∧
    (∀ p o0, H0 p = some o0 →
      ∃ o, H_curr p = some o ∧
        o.pay = o0.pay ∧ o.cap = o0.cap ∧ o.hdr.tag = o0.hdr.tag ∧
        o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
        (o.hdr.rc = lkRcStuckSt ∨
          (o0.hdr.rc ≠ lkRcStuckSt ∧
            o0.hdr.rc.toNat + lkInDegNew H0 H_curr addrs p +
              lkInDegNew H0 H_queued Q p + pending.count p + T_rest p ≤ o.hdr.rc.toNat ∧
            o.hdr.rc.toNat < 2 ^ 31))) ∧
    (∀ p o, H0 p = none → H_curr p = some o →
      o.hdr.rc = lkRcStuckSt ∨
        (lkInDegNew H0 H_curr addrs p + lkInDegNew H0 H_queued Q p +
          pending.count p + T_rest p ≤ o.hdr.rc.toNat ∧
          0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31))

private theorem lkTempWorklist_to_state {H0 R0 budget H_init H_curr T_rest}
    (hwl : LkTempWorklistOk H0 R0 budget H_init H_curr [] LkHeapMap.empty [] T_rest) :
    LkTempStateLe H0 R0 H_curr T_rest ∧
      LkHeapLeOn (LkProtected H0 H_init T_rest) H_init H_curr := by
  obtain ⟨h0, hwf, hnd, hTl, hLvl, hleP, _, _, _, _, _, _, addrs, hndA, hdomA, _, hOld, hNew⟩ := hwl
  refine ⟨⟨h0, hwf, hnd, hTl, hLvl, addrs, hndA, hdomA, fun p o0 hp0 => ?_, fun p o h0p hp => ?_⟩,
    hleP⟩
  · obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
    refine ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle, hlt⟩ => ?_⟩
    simp [lkInDegNew] at hle; exact ⟨hne, hle, hlt⟩
  · exact (hNew p o h0p hp).imp id fun ⟨hle, hpos, hlt⟩ => by
      simp [lkInDegNew] at hle; exact ⟨hle, hpos, hlt⟩

private theorem list_filter_erase_len_b {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (p : α → Bool) (hnd : xs.Nodup) (hmem : a ∈ xs) (hp : p a = true) :
    ((xs.erase a).filter p).length + 1 = (xs.filter p).length := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨_, hnd'⟩
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, hp]
    · have hmem' : a ∈ xs := (List.mem_cons.mp hmem).elim (fun h => absurd h.symm hxa) id
      simp only [List.erase_cons, beq_eq_false_iff_ne.mpr hxa, Bool.false_eq_true, ↓reduceIte,
        List.filter_cons]
      cases p x <;> simp [ih hnd' hmem']

/-- Shared in-place header-update helper for `LkTempWorklistOk` (covers both non-free `lkDecRc1`
and OOM sticky-freeze `lkRcStuckSt`). -/
private theorem lkTempWorklist_upd_hdr {H0 R0 budget H_init H_curr Q H_queued c cs T_rest}
    {oc : LkHeapObj} {hdr' : LeanObjHdr}
    (hwl : LkTempWorklistOk H0 R0 budget H_init H_curr Q H_queued (c :: cs) T_rest)
    (hHc : H_curr c = some oc)
    (hfl : hdr'.tag = oc.hdr.tag ∧ hdr'.other = oc.hdr.other ∧ hdr'.csSz = oc.hdr.csSz)
    (hOldC : ∀ o0, H0 c = some o0 →
      (oc.hdr.rc = lkRcStuckSt ∨
        (o0.hdr.rc ≠ lkRcStuckSt ∧
          ∀ k, o0.hdr.rc.toNat + k + 1 ≤ oc.hdr.rc.toNat → oc.hdr.rc.toNat < 2 ^ 31 →
            hdr'.rc = lkRcStuckSt ∨ (o0.hdr.rc.toNat + k ≤ hdr'.rc.toNat ∧
              hdr'.rc.toNat < 2 ^ 31))) ∧
      (oc.hdr.rc = lkRcStuckSt → hdr'.rc = lkRcStuckSt))
    (hNewC : H0 c = none →
      (oc.hdr.rc = lkRcStuckSt → hdr'.rc = lkRcStuckSt) ∧
      (∀ k, k + 1 ≤ oc.hdr.rc.toNat → oc.hdr.rc.toNat < 2 ^ 31 →
        hdr'.rc = lkRcStuckSt ∨ (k ≤ hdr'.rc.toNat ∧ 0 < hdr'.rc.toNat ∧ hdr'.rc.toNat < 2 ^ 31))) :
    LkTempWorklistOk H0 R0 budget H_init (H_curr.insert c { oc with hdr := hdr' }) Q H_queued
      cs T_rest := by
  obtain ⟨hInv0, hwf, hnd, hTl, hLvl, hleP, hSubP, hqnd, hdomQ, hdisj, hQwf, hPend,
    addrs, hndA, hdomA, hBud, hOld, hNew⟩ := hwl
  let oc' : LkHeapObj := { oc with hdr := hdr' }
  have hleC : H_curr ⊆_heap (H_curr.insert c oc') := fun p o _ hp => by
    by_cases hpc : p = c
    · subst hpc; rw [hHc] at hp; cases hp
      exact ⟨oc', by simp [LkHeapMap.insert], rfl, hfl.1, hfl.2.1, hfl.2.2⟩
    · exact ⟨o, by simp [LkHeapMap.insert, hpc, hp], rfl, rfl, rfl, rfl⟩
  have hup : ∀ q, LkLiveObjAtH H_curr q → LkLiveObjAtH (H_curr.insert c oc') q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hleC q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hinEq : ∀ q, lkInDegNew H0 (H_curr.insert c oc') addrs q = lkInDegNew H0 H_curr addrs q :=
    fun q => lkInDegNew_congr fun x _ _ => by by_cases hxc : x = c <;> simp [LkHeapMap.insert,
      hxc, hHc, oc']
  have hSubP' : ∀ p, LkProtected H0 H_init T_rest p →
      LkProtected H0 (H_curr.insert c oc') T_rest p := fun p hp =>
    (hSubP p hp).elim Or.inl fun hR =>
      Or.inr (heapReach_of_heapLeOn (liveFootprint_reach hnd hTl) hleC.to_on
        (fun _ hr => TwoZoneReach.root hr) p hR)
  refine ⟨hInv0, ?_, ?_, fun p hp => hup p (hTl p hp), ?_,
    LkHeapLeOn.trans hleP hleC.to_on, hSubP', hqnd, hdomQ, ?_,
    fun p o hp => ⟨(hQwf p o hp).1, fun ch hch => hup ch ((hQwf p o hp).2 ch hch)⟩,
    fun x hx => hup x (hPend x (List.mem_cons_of_mem _ hx)), addrs, hndA, ?_, hBud, ?_, ?_⟩
  · intro p o hp; by_cases hpc : p = c
    · subst hpc; exact hwf p oc hHc
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hwf p o hp
  · intro p o hp ch hch; by_cases hpc : p = c
    · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact hup ch (hnd p oc hHc ch hch)
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hup ch (hnd p o hp ch hch)
  · intro p o h0p hp; by_cases hpc : p = c
    · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      have hlv := hLvl p oc h0p hHc
      exact ⟨fun objs sc hpy => by dsimp only [oc']; rw [hfl.2.2]; exact hlv.1 objs sc hpy,
        by dsimp only [oc']; rw [hfl.1]; exact hlv.2⟩
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hLvl p o h0p hp
  · intro p; by_cases hpc : p = c
    · subst hpc; exact (hdisj p).elim (fun h => by rw [h] at hHc; cases hHc) Or.inr
    · simpa [LkHeapMap.insert, hpc] using hdisj p
  · intro p; rw [← hdomA p]; by_cases hpc : p = c <;> simp [LkHeapMap.insert, hpc, hHc]
  · intro p o0 hp0; rw [hinEq p]
    obtain ⟨o, hp, hpay, hcap, htag, hoth, hcs, hrc⟩ := hOld p o0 hp0
    by_cases hpc : p = c
    · subst hpc; rw [hHc] at hp; cases hp
      refine ⟨oc', by simp [LkHeapMap.insert, oc'], hpay, hcap,
        by dsimp only [oc']; rw [hfl.1]; exact htag,
        by dsimp only [oc']; rw [hfl.2.1]; exact hoth,
        by dsimp only [oc']; rw [hfl.2.2]; exact hcs, ?_⟩
      obtain ⟨hO1, hO2⟩ := hOldC o0 hp0
      rcases hrc with hsk | ⟨hne, hle1, hlt1⟩
      · exact Or.inl (hO2 hsk)
      · rcases hO1 with hsk | ⟨_, hstep⟩
        · exact Or.inl (hO2 hsk)
        · simp only [List.count_cons_self] at hle1
          exact (hstep (lkInDegNew H0 H_curr addrs p + lkInDegNew H0 H_queued Q p +
            cs.count p + T_rest p) (by omega) hlt1).imp id fun ⟨hl, hu⟩ =>
            ⟨hne, by dsimp only [oc']; omega, hu⟩
    · refine ⟨o, by simp [LkHeapMap.insert, hpc, hp], hpay, hcap, htag, hoth, hcs,
        hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
          simp only [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle1
          exact ⟨hne, hle1, hlt1⟩⟩
  · intro p o h0p hp; rw [hinEq p]; by_cases hpc : p = c
    · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      obtain ⟨hN1, hN2⟩ := hNewC h0p
      rcases hNew p oc h0p hHc with hsk | ⟨hle1, _, hlt1⟩
      · exact Or.inl (hN1 hsk)
      · simp only [List.count_cons_self] at hle1
        exact hN2 (lkInDegNew H0 H_curr addrs p + lkInDegNew H0 H_queued Q p +
          cs.count p + T_rest p) (by omega) hlt1
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp
      exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
        simp only [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle1
        exact ⟨hle1, hpos1, hlt1⟩

private theorem lkTempWorklist_child_step {H0 R0 budget H_init H_curr Q H_queued c cs T_rest}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hwl : LkTempWorklistOk H0 R0 budget H_init H_curr Q H_queued (c :: cs) T_rest)
    (hCont : ∀ H1 Q1 Hq1, LkTempWorklistOk H0 R0 budget H_init H1 Q1 Hq1 cs T_rest → P H1 Q1 Hq1) :
    LkDecChildOomPost H_curr H_queued LkPersistMap.empty Q c P := by
  obtain ⟨hInv0, hwf, hnd, hTl, hLvl, hleP, hSubP, hqnd, hdomQ, hdisj, hQwf, hPend,
    addrs, hndA, hdomA, hBud, hOld, hNew⟩ := hwl
  have hwl0 : LkTempWorklistOk H0 R0 budget H_init H_curr Q H_queued (c :: cs) T_rest :=
    ⟨hInv0, hwf, hnd, hTl, hLvl, hleP, hSubP, hqnd, hdomQ, hdisj, hQwf, hPend,
      addrs, hndA, hdomA, hBud, hOld, hNew⟩
  rcases hPend c List.mem_cons_self with rfl | hsc | ⟨oc, hHc⟩
  · unfold LkDecChildOomPost; rw [ite_eq_left (Or.inl rfl)]
    refine hCont H_curr Q H_queued ⟨hInv0, hwf, hnd, hTl, hLvl, hleP, hSubP, hqnd, hdomQ, hdisj,
      hQwf, fun x hx => hPend x (List.mem_cons_of_mem _ hx), addrs, hndA, hdomA, hBud,
      fun p o0 hp0 => ?_, fun p o h0p hp => ?_⟩
    · obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
      have hp0' := (hwf p o hp).1
      exact ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle, hlt⟩ => by
        simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hp0')] at hle
        exact ⟨hne, hle, hlt⟩⟩
    · exact (hNew p o h0p hp).imp id fun ⟨hle, hpos, hlt⟩ => by
        have hp0' := (hwf p o hp).1
        simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hp0')] at hle
        exact ⟨hle, hpos, hlt⟩
  · unfold LkDecChildOomPost; rw [ite_eq_left (Or.inr hsc)]
    refine hCont H_curr Q H_queued ⟨hInv0, hwf, hnd, hTl, hLvl, hleP, hSubP, hqnd, hdomQ, hdisj,
      hQwf, fun x hx => hPend x (List.mem_cons_of_mem _ hx), addrs, hndA, hdomA, hBud,
      fun p o0 hp0 => ?_, fun p o h0p hp => ?_⟩
    · obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
      have hpc : p ≠ c := fun h => by subst h; rw [(hwf p o hp).2] at hsc; cases hsc
      exact ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle, hlt⟩ => by
        simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle; exact ⟨hne, hle, hlt⟩⟩
    · exact (hNew p o h0p hp).imp id fun ⟨hle, hpos, hlt⟩ => by
        have hpc : p ≠ c := fun h => by subst h; rw [(hwf p o hp).2] at hsc; cases hsc
        simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle; exact ⟨hle, hpos, hlt⟩
  · have hc0 : c ≠ 0#64 := (hwf c oc hHc).1
    have hcns : isTaggedScalar c = false := (hwf c oc hHc).2
    have hnskip : ¬ (c = 0#64 ∨ isTaggedScalar c = true) := fun h =>
      h.elim hc0 (fun hs => by rw [hcns] at hs; cases hs)
    unfold LkDecChildOomPost
    rw [ite_eq_right hnskip, show LkPersistMap.empty c = none from rfl, hHc]
    dsimp only
    have hstC := lkDecRc1_st_props_b oc.hdr
    by_cases hlast : lkRcIsLastRef oc.hdr.rc = true
    · rw [ite_eq_left hlast]
      have hH0c : H0 c = none := by
        cases h0c : H0 c with
        | none => rfl
        | some oc0 =>
          obtain ⟨o', ho', _, _, _, _, _, hrc'⟩ := hOld c oc0 h0c
          rw [ho'] at hHc; cases hHc
          rcases hrc' with hsk | ⟨hne, hle1, hlt1⟩
          · rw [(hstC.1 hsk).2] at hlast; cases hlast
          · have hpos0 : 0 < oc0.hdr.rc.toNat := by
              obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
              rcases hacc0 c oc0 h0c with hsk0 | ⟨_, hp0', _⟩
              · exact absurd hsk0 hne
              · exact hp0'
            have hrc1 := (hstC.2 (by omega) hlt1).1.mp hlast
            simp only [List.count_cons_self] at hle1; omega
      have hZero : lkInDegNew H0 H_curr addrs c = 0 ∧ lkInDegNew H0 H_queued Q c = 0 ∧
          cs.count c = 0 ∧ T_rest c = 0 := by
        rcases hNew c oc hH0c hHc with hsk | ⟨hle1, hpos1, hlt1⟩
        · rw [(hstC.1 hsk).2] at hlast; cases hlast
        · have hrc1 := (hstC.2 hpos1 hlt1).1.mp hlast
          simp only [List.count_cons_self] at hle1
          exact ⟨by omega, by omega, by omega, by omega⟩
      have hcNotCs : c ∉ cs := List.count_eq_zero.mp hZero.2.2.1
      have hcNotQ : c ∉ Q := fun h => by
        obtain ⟨oq, hoq⟩ := (hdomQ c).mpr h
        exact (hdisj c).elim (fun h1 => by rw [h1] at hHc; cases hHc)
          (fun h2 => by rw [h2] at hoq; cases hoq)
      have hcNotChCurr : ∀ q o, H_curr q = some o → c ∉ o.pay.children := fun q o hq => by
        cases h0q : H0 q with
        | some o0 =>
          obtain ⟨o', ho', hpay', _⟩ := hOld q o0 h0q; rw [ho'] at hq; cases hq; rw [hpay']
          intro hm
          rcases hInv0.2.1 q o0 h0q c hm with rfl | hsc | ⟨oc0, hoc0⟩
          · exact hc0 rfl
          · rw [hcns] at hsc; cases hsc
          · rw [hH0c] at hoc0; cases hoc0
        | none => exact lkInDegNew_eq_zero_forall hZero.1 q ((hdomA q).mp ⟨o, hq⟩) h0q o hq
      have hcNotChQ : ∀ q o, H_queued q = some o → c ∉ o.pay.children := fun q o hq =>
        lkInDegNew_eq_zero_forall hZero.2.1 q ((hdomQ q).mp ⟨o, hq⟩) (hQwf q o hq).1 o hq
      have hNotProt : ¬ LkProtected H0 H_curr T_rest c := by
        intro hp; rcases hp with h0 | hR
        · rcases h0 with rfl | hsc | ⟨oc0, hoc0⟩
          · exact hc0 rfl
          · rw [hcns] at hsc; cases hsc
          · rw [hH0c] at hoc0; cases hoc0
        · cases hR with
          | root hr => unfold rcSupp at hr; omega
          | step _ hedge =>
            obtain ⟨o', ho', hch⟩ := twoZoneEdge_to_child hedge
            exact hcNotChCurr _ o' ho' hch
      have hliveErase : ∀ q, q ≠ c → LkLiveObjAtH H_curr q → LkLiveObjAtH (H_curr.erase c) q :=
        fun q hqc hq => hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          Or.inr (Or.inr ⟨oq, by simp [LkHeapMap.erase, hqc, hoq]⟩)
      have hleErase : LkHeapLeOn (LkProtected H0 H_curr T_rest) H_curr (H_curr.erase c) :=
        fun q o hqP hq => by
          have hqc : q ≠ c := fun h => hNotProt (h ▸ hqP)
          exact ⟨o, by simp [LkHeapMap.erase, hqc, hq], rfl, rfl, rfl, rfl⟩
      have hSubErase : ∀ p, LkProtected H0 H_init T_rest p →
          LkProtected H0 (H_curr.erase c) T_rest p := fun p hp =>
        (hSubP p hp).elim Or.inl fun hR =>
          Or.inr (heapReach_of_heapLeOn (liveFootprint_reach hnd hTl)
            (LkHeapLeOn.anti (fun _ h => Or.inr h) hleErase)
            (fun _ hr => TwoZoneReach.root hr) p hR)
      constructor
      · have hcMemA : c ∈ addrs := (hdomA c).mp ⟨oc, hHc⟩
        have hQnd' : (Q ++ [c]).Nodup :=
          List.nodup_append.mpr ⟨hqnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
            fun a ha b hb heq => hcNotQ (by simp at hb; subst hb; rwa [← heq])⟩
        have hinQ' : ∀ p, lkInDegNew H0 (H_queued.insert c oc) (Q ++ [c]) p =
            lkInDegNew H0 H_queued Q p + oc.pay.children.count p := fun p => by
          have haux : ∀ l : List (BitVec 64), c ∉ l →
              lkInDegNew H0 (H_queued.insert c oc) (l ++ [c]) p =
                lkInDegNew H0 H_queued l p + oc.pay.children.count p := fun l hnl => by
            induction l with
            | nil => simp [lkInDegNew, hH0c, LkHeapMap.insert]
            | cons x xs ih =>
              have hxc : x ≠ c := fun h => hnl (h ▸ List.mem_cons_self)
              have hnl' : c ∉ xs := fun h => hnl (List.mem_cons_of_mem _ h)
              simp only [List.cons_append, lkInDegNew, ih hnl', LkHeapMap.insert, hxc, ↓reduceIte]
              omega
          exact haux Q hcNotQ
        have hinCurr' : ∀ p, lkInDegNew H0 H_curr addrs p =
            oc.pay.children.count p + lkInDegNew H0 (H_curr.erase c) (addrs.erase c) p :=
              fun p => by
          rw [lkInDegNew_erase hndA hcMemA]
          simp only [hH0c, Option.isNone_none, ↓reduceIte, hHc]
          congr 1; refine lkInDegNew_congr fun x hx _ => ?_
          have hxc : x ≠ c := fun h => hndA.not_mem_erase (h ▸ hx)
          simp [LkHeapMap.erase, hxc]
        have hBud' : ((addrs.erase c).filter (fun p => (H0 p).isNone)).length +
            (Q ++ [c]).length ≤ budget := by
          have hfl := list_filter_erase_len_b (fun p => (H0 p).isNone) hndA hcMemA (by simp [hH0c])
          simp only [List.length_append, List.length_singleton]; omega
        refine hCont (H_curr.erase c) (Q ++ [c]) (H_queued.insert c oc)
          ⟨hInv0, ?_, ?_, ?_, ?_,
            LkHeapLeOn.trans hleP (LkHeapLeOn.anti hSubP hleErase), hSubErase,
            hQnd', ?_, ?_, ?_, ?_, addrs.erase c, hndA.erase c, ?_, hBud', ?_, ?_⟩
        · intro p o hp; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp; exact hwf p o hp
        · intro p o hp ch hch; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp
            exact hliveErase ch (fun h => hcNotChCurr p o hp (h ▸ hch)) (hnd p o hp ch hch)
        · intro p hp
          exact hliveErase p (fun h => by subst h; unfold rcSupp at hp; omega) (hTl p hp)
        · intro p o h0p hp; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp; exact hLvl p o h0p hp
        · intro p; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.insert]
          · simp [LkHeapMap.insert, hpc, hdomQ p]
        · intro p; by_cases hpc : p = c
          · subst hpc; left; simp [LkHeapMap.erase]
          · simpa [LkHeapMap.erase, LkHeapMap.insert, hpc] using hdisj p
        · intro p o hp; by_cases hpc : p = c
          · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
            exact ⟨hH0c, fun ch hch =>
              hliveErase ch (fun h => hcNotChCurr p oc hHc (h ▸ hch)) (hnd p oc hHc ch hch)⟩
          · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp
            exact ⟨(hQwf p o hp).1, fun ch hch =>
              hliveErase ch (fun h => hcNotChQ p o hp (h ▸ hch)) ((hQwf p o hp).2 ch hch)⟩
        · intro x hx
          exact hliveErase x (fun h => hcNotCs (h ▸ hx)) (hPend x (List.mem_cons_of_mem _ hx))
        · intro p; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase, hndA.not_mem_erase]
          · rw [List.mem_erase_of_ne hpc, ← hdomA p]; simp [LkHeapMap.erase, hpc]
        · intro p o0 hp0
          have hpc : p ≠ c := fun h => by rw [h, hH0c] at hp0; cases hp0
          obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
          refine ⟨o, by simp [LkHeapMap.erase, hpc, hp], a1, a2, a3, a4, a5, ?_⟩
          rw [hinQ' p]; have hcS := hinCurr' p
          exact hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
            simp only [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle1
            exact ⟨hne, by omega, hlt1⟩
        · intro p o h0p hp; by_cases hpc : p = c
          · subst hpc; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp
            rw [hinQ' p]; have hcS := hinCurr' p
            exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
              simp only [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hpc)] at hle1
              exact ⟨by omega, hpos1, hlt1⟩
      · exact hCont (H_curr.insert c { oc with hdr := { oc.hdr with rc :=
        lkRcStuckSt } }) Q H_queued
          (lkTempWorklist_upd_hdr hwl0 hHc ⟨rfl, rfl, rfl⟩
            (fun o0 h0 => by rw [hH0c] at h0; cases h0)
            (fun _ => ⟨fun _ => rfl, fun _ _ _ => Or.inl rfl⟩))
    · have hnf : lkRcIsLastRef oc.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      rw [ite_eq_right hlast]
      have hdecEq : H_curr.decSharedAt c = H_curr.insert c { oc with hdr := lkDecRc1 oc.hdr } := by
        unfold LkHeapMap.decSharedAt; rw [hHc]
      rw [hdecEq]
      have hflC : (lkDecRc1 oc.hdr).tag = oc.hdr.tag ∧ (lkDecRc1 oc.hdr).other = oc.hdr.other ∧
          (lkDecRc1 oc.hdr).csSz = oc.hdr.csSz := by
        cases h0c : H0 c with
        | some oc0 =>
          obtain ⟨o', ho', _, _, _, _, _, hrc'⟩ := hOld c oc0 h0c; rw [ho'] at hHc; cases hHc
          rcases hrc' with hsk | ⟨hne, hle1, hlt1⟩
          · rw [(hstC.1 hsk).1]; exact ⟨rfl, rfl, rfl⟩
          · have hpos0 : 0 < oc0.hdr.rc.toNat := by
              obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
              rcases hacc0 c oc0 h0c with hsk0 | ⟨_, hp0', _⟩
              · exact absurd hsk0 hne
              · exact hp0'
            have hd := (hstC.2 (by omega) hlt1).2 hnf
            exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩
        | none =>
          rcases hNew c oc h0c hHc with hsk | ⟨_, hpos1, hlt1⟩
          · rw [(hstC.1 hsk).1]; exact ⟨rfl, rfl, rfl⟩
          · have hd := (hstC.2 hpos1 hlt1).2 hnf
            exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩
      refine hCont _ Q H_queued (lkTempWorklist_upd_hdr hwl0 hHc hflC (fun o0 h0 => ?_) fun _ => ?_)
      · refine ⟨?_, fun hsk => by rw [(hstC.1 hsk).1]; exact hsk⟩
        obtain ⟨o', ho', _, _, _, _, _, hrc'⟩ := hOld c o0 h0; rw [ho'] at hHc; cases hHc
        rcases hrc' with hsk | ⟨hne, _, _⟩
        · exact Or.inl hsk
        · right; refine ⟨hne, fun k hle1 hlt1 => ?_⟩
          have hpos0 : 0 < o0.hdr.rc.toNat := by
            obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
            rcases hacc0 c o0 h0 with hsk0 | ⟨_, hp0', _⟩
            · exact absurd hsk0 hne
            · exact hp0'
          have hd := (hstC.2 (by omega) hlt1).2 hnf
          exact Or.inr ⟨by rw [hd.1]; omega, hd.2.2.1⟩
      · exact ⟨fun hsk => by rw [(hstC.1 hsk).1]; exact hsk, fun k hle1 hlt1 =>
          let hd := (hstC.2 (by omega) hlt1).2 hnf
          Or.inr ⟨by rw [hd.1]; omega, hd.2.1, hd.2.2.1⟩⟩

private theorem lkTempWorklist_children_step {H0 R0 budget H_init}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop} :
    ∀ (cs : List (BitVec 64)) (H_curr : LkHeapMap) (Q : List (BitVec 64)) (H_queued : LkHeapMap)
      (T_rest : BitVec 64 → Nat),
      LkTempWorklistOk H0 R0 budget H_init H_curr Q H_queued cs T_rest →
      (∀ H1 Q1 Hq1, LkTempWorklistOk H0 R0 budget H_init H1 Q1 Hq1 [] T_rest → P H1 Q1 Hq1) →
      LkDecChildrenOomPost LkPersistMap.empty H_curr Q H_queued cs P
  | [], H_curr, Q, H_queued, _, hwl, hCont => hCont H_curr Q H_queued hwl
  | _ :: cs, _, _, _, T_rest, hwl, hCont =>
    lkTempWorklist_child_step hwl fun H1 Q1 Hq1 hwl1 =>
      lkTempWorklist_children_step cs H1 Q1 Hq1 T_rest hwl1 hCont

private theorem lkInDegNew_snoc {H0 Hq : LkHeapMap} {Q' : List (BitVec 64)} {nxt q : BitVec 64}
    {onxt : LkHeapObj} (hnxtNot : nxt ∉ Q') (h0n : H0 nxt = none) (hqn : Hq nxt = some onxt) :
    lkInDegNew H0 Hq (Q' ++ [nxt]) q =
      lkInDegNew H0 (Hq.erase nxt) Q' q + onxt.pay.children.count q := by
  induction Q' with
  | nil => simp [lkInDegNew, h0n, hqn]
  | cons x xs ih =>
    have hxn : x ≠ nxt := fun h => hnxtNot (h ▸ List.mem_cons_self)
    have hnot' : nxt ∉ xs := fun h => hnxtNot (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, lkInDegNew, ih hnot', LkHeapMap.erase, hxn, ↓reduceIte]
    omega

private theorem lkTempWorklist_drop_ok {H0 R0 H_init T_rest} :
    ∀ (steps : Nat) (cur : BitVec 64) (o_cur : LkHeapObj)
      (H_curr : LkHeapMap) (Q : List (BitVec 64)) (H_queued : LkHeapMap),
      LkTempWorklistOk H0 R0 steps H_init H_curr Q H_queued o_cur.pay.children T_rest →
      LkWorklistDropOomSafe LkPersistMap.empty
        (fun H' => LkTempStateLe H0 R0 H' T_rest ∧
          LkHeapLeOn (LkProtected H0 H_init T_rest) H_init H')
        steps cur o_cur H_curr Q H_queued
  | 0, _, o_cur, H_curr, Q, H_queued, hwl => by
    refine lkTempWorklist_children_step o_cur.pay.children H_curr Q H_queued T_rest hwl
      fun H1 Q1 Hq1 hwl1 => ?_
    have hwl1' := hwl1
    obtain ⟨_, _, _, _, _, _, _, _, hdomQ1, _, _, _, _, _, _, hBud1, _, _⟩ := hwl1
    have hQ1Nil : Q1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hQ1Nil
    have hHq1 : Hq1 = LkHeapMap.empty := by
      funext p; cases h : Hq1 p with
      | none => rfl
      | some o => exact False.elim (by simpa using (hdomQ1 p).mp ⟨o, h⟩)
    subst hHq1; exact ⟨rfl, rfl, lkTempWorklist_to_state hwl1'⟩
  | k + 1, _, o_cur, H_curr, Q, H_queued, hwl => by
    refine lkTempWorklist_children_step o_cur.pay.children H_curr Q H_queued T_rest hwl
      fun H1 Q1 Hq1 hwl1 => ?_
    cases hQ1 : Q1.reverse with
    | nil =>
      have hnil : Q1 = [] := List.reverse_eq_nil_iff.mp hQ1
      subst hnil
      have hwl1' := hwl1
      obtain ⟨_, _, _, _, _, _, _, _, hdomQ1, _, _, _, _, _, _, _, _, _⟩ := hwl1
      have hHq1 : Hq1 = LkHeapMap.empty := by
        funext p; cases h : Hq1 p with
        | none => rfl
        | some o => exact False.elim (by simpa using (hdomQ1 p).mp ⟨o, h⟩)
      subst hHq1; exact Or.inl ⟨rfl, rfl, lkTempWorklist_to_state hwl1'⟩
    | cons nxt rrest =>
      have hQ1Eq : Q1 = rrest.reverse ++ [nxt] := by
        have := congrArg List.reverse hQ1; simpa using this
      subst hQ1Eq
      obtain ⟨hInv0, hwf1, hnd1, hTl1, hLvl1, hleP1, hSubP1, hqnd1, hdomQ1, hdisj1, hQwf1, _,
        addrs1, hndA1, hdomA1, hBud1, hOld1, hNew1⟩ := hwl1
      obtain ⟨o_nxt, ho_nxt⟩ := (hdomQ1 nxt).mpr (by simp)
      obtain ⟨hndR, _, hdisjR⟩ := List.nodup_append.mp hqnd1
      have hnxtNot : nxt ∉ rrest.reverse := fun hm => hdisjR nxt hm nxt List.mem_cons_self rfl
      have h0n : H0 nxt = none := (hQwf1 nxt o_nxt ho_nxt).1
      refine Or.inr ⟨rrest.reverse, nxt, o_nxt, rfl, ho_nxt,
        lkTempWorklist_drop_ok k nxt o_nxt H1 rrest.reverse (Hq1.erase nxt) ?_⟩
      refine ⟨hInv0, hwf1, hnd1, hTl1, hLvl1, hleP1, hSubP1, hndR, ?_, ?_, ?_,
        (hQwf1 nxt o_nxt ho_nxt).2, addrs1, hndA1, hdomA1, ?_, ?_, ?_⟩
      · intro p; by_cases hpn : p = nxt
        · subst hpn; simp [LkHeapMap.erase, hnxtNot]
        · have := hdomQ1 p; simp [LkHeapMap.erase, hpn] at this ⊢; exact this
      · intro p; by_cases hpn : p = nxt
        · subst hpn; right; simp [LkHeapMap.erase]
        · simpa [LkHeapMap.erase, hpn] using hdisj1 p
      · intro p o hp; by_cases hpn : p = nxt
        · subst hpn; simp [LkHeapMap.erase] at hp
        · simp only [LkHeapMap.erase, hpn, ↓reduceIte] at hp; exact hQwf1 p o hp
      · simp only [List.length_append, List.length_singleton] at hBud1; omega
      · intro p o0 hp0
        obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld1 p o0 hp0
        refine ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle1, hlt1⟩ => ?_⟩
        rw [lkInDegNew_snoc hnxtNot h0n ho_nxt] at hle1; simp only [List.count_nil] at hle1
        exact ⟨hne, by omega, hlt1⟩
      · intro p o h0p hp
        refine (hNew1 p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => ?_
        rw [lkInDegNew_snoc hnxtNot h0n ho_nxt] at hle1; simp only [List.count_nil] at hle1
        exact ⟨by omega, hpos1, hlt1⟩

public section

/-- **Unconditional OOM-Safe Temporary-Handle `lk_dec` (`lkTempStateLe_dec`):**
drops ANY handle `x` owned in `rcAdd1 T_rest x` using `lkDecExtUncondSpec` (ZERO `LkHasDelCap`,
ZERO `HeapReach` on borrowed inputs!). -/
theorem lkTempStateLe_dec {rt x : BitVec 64} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T_rest : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hs : LkTempStateLe H0 R0 H (rcAdd1 T_rest x))
    (hExtFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkTempStateLe H0 R0 H' T_rest →
      LkHeapLeOn (LkProtected H0 H T_rest) H H' →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, x, ()) m Q X := by
  obtain ⟨hInv0, hwf, hnd, hTlive, hLvl, addrs, hndA, hdomA, hOld, hNew⟩ := hs
  have hTrestLive : ∀ p, rcSupp T_rest p → LkLiveObjAtH H p := fun p hp =>
    hTlive p (rcSupp_sub_add1 T_rest x p hp)
  rcases hTlive x (rcAdd1_self_pos T_rest x) with rfl | hsc | ⟨ox, hHx⟩
  · have hnone : H 0#64 = none := by
      cases h : H 0#64 with | none => rfl | some o => exact False.elim ((hwf 0#64 o h).1 rfl)
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inl rfl) fun m' hm' => ?_
    have hdec : H.decSharedAt 0#64 = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    rw [hdec] at hm'
    refine hQ 0#32 H m' ⟨hInv0, hwf, hnd, hTrestLive, hLvl, addrs, hndA, hdomA,
      fun p o0 hp0 => ?_, fun p o h0p hp => ?_⟩ (LkHeapLeOn.refl _ H) hm'
    · obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
      have hp0' := (hwf p o hp).1
      exact ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
        unfold rcAdd1 at hle1; simp [hp0'] at hle1; exact ⟨hne, hle1, hlt1⟩⟩
    · exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
        have hp0' := (hwf p o hp).1; unfold rcAdd1 at hle1; simp [hp0'] at hle1
        exact ⟨hle1, hpos1, hlt1⟩
  · have hnone : H x = none := by
      cases h : H x with | none => rfl | some o => rw [(hwf x o h).2] at hsc; cases hsc
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inr (Or.inl hsc)) fun m' hm' => ?_
    have hdec : H.decSharedAt x = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    rw [hdec] at hm'
    refine hQ 0#32 H m' ⟨hInv0, hwf, hnd, hTrestLive, hLvl, addrs, hndA, hdomA,
      fun p o0 hp0 => ?_, fun p o h0p hp => ?_⟩ (LkHeapLeOn.refl _ H) hm'
    · obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
      have hpx : p ≠ x := fun h => by subst h; rw [(hwf p o hp).2] at hsc; cases hsc
      exact ⟨o, hp, a1, a2, a3, a4, a5, hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
        unfold rcAdd1 at hle1; simp [hpx] at hle1; exact ⟨hne, hle1, hlt1⟩⟩
    · exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
        have hpx : p ≠ x := fun h => by subst h; rw [(hwf p o hp).2] at hsc; cases hsc
        unfold rcAdd1 at hle1; simp [hpx] at hle1; exact ⟨hle1, hpos1, hlt1⟩
  · have hstX := lkDecRc1_st_props_b ox.hdr
    have hx0 := (hwf x ox hHx).1; have hxns := (hwf x ox hHx).2
    by_cases hlast : lkRcIsLastRef ox.hdr.rc = true
    · have hH0x : H0 x = none := by
        cases h0x : H0 x with
        | none => rfl
        | some ox0 =>
          obtain ⟨o', ho', _, _, _, _, _, hrc'⟩ := hOld x ox0 h0x; rw [ho'] at hHx; cases hHx
          rcases hrc' with hsk | ⟨hne, hle1, hlt1⟩
          · rw [(hstX.1 hsk).2] at hlast; cases hlast
          · have hpos0 : 0 < ox0.hdr.rc.toNat := by
              obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
              rcases hacc0 x ox0 h0x with hsk0 | ⟨_, hp0', _⟩
              · exact absurd hsk0 hne
              · exact hp0'
            have hrc1 := (hstX.2 (by omega) hlt1).1.mp hlast
            unfold rcAdd1 at hle1; simp at hle1; omega
      have hZero : lkInDegNew H0 H addrs x = 0 ∧ T_rest x = 0 := by
        rcases hNew x ox hH0x hHx with hsk | ⟨hle1, hpos1, hlt1⟩
        · rw [(hstX.1 hsk).2] at hlast; cases hlast
        · have hrc1 := (hstX.2 hpos1 hlt1).1.mp hlast
          unfold rcAdd1 at hle1; simp at hle1; exact ⟨by omega, by omega⟩
      have hxNotCh : ∀ q o, H q = some o → x ∉ o.pay.children := fun q o hq => by
        cases h0q : H0 q with
        | some o0 =>
          obtain ⟨o', ho', hpay', _⟩ := hOld q o0 h0q; rw [ho'] at hq; cases hq; rw [hpay']
          intro hm
          rcases hInv0.2.1 q o0 h0q x hm with rfl | hsc | ⟨ox0, hox0⟩
          · exact hx0 rfl
          · rw [hxns] at hsc; cases hsc
          · rw [hH0x] at hox0; cases hox0
        | none => exact lkInDegNew_eq_zero_forall hZero.1 q ((hdomA q).mp ⟨o, hq⟩) h0q o hq
      have hNotProt : ¬ LkProtected H0 H T_rest x := by
        intro hp; rcases hp with h0 | hR
        · rcases h0 with rfl | hsc | ⟨ox0, hox0⟩
          · exact hx0 rfl
          · rw [hxns] at hsc; cases hsc
          · rw [hH0x] at hox0; cases hox0
        · cases hR with
          | root hr => unfold rcSupp at hr; omega
          | step _ hedge =>
            obtain ⟨o', ho', hch⟩ := twoZoneEdge_to_child hedge
            exact hxNotCh _ o' ho' hch
      have hliveErase : ∀ q, q ≠ x → LkLiveObjAtH H q → LkLiveObjAtH (H.erase x) q :=
        fun q hqx hq => hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          Or.inr (Or.inr ⟨oq, by simp [LkHeapMap.erase, hqx, hoq]⟩)
      have hleErase : LkHeapLeOn (LkProtected H0 H T_rest) H (H.erase x) := fun q o hqP hq => by
        have hqx : q ≠ x := fun h => hNotProt (h ▸ hqP)
        exact ⟨o, by simp [LkHeapMap.erase, hqx, hq], rfl, rfl, rfl, rfl⟩
      have hSubErase : ∀ p, LkProtected H0 H T_rest p → LkProtected H0 (H.erase x) T_rest p :=
        fun p hp => hp.elim Or.inl fun hR =>
          Or.inr (heapReach_of_heapLeOn (liveFootprint_reach hnd hTrestLive)
            (LkHeapLeOn.anti (fun _ h => Or.inr h) hleErase)
            (fun _ hr => TwoZoneReach.root hr) p hR)
      have hxMemA : x ∈ addrs := (hdomA x).mp ⟨ox, hHx⟩
      have hinSplit : ∀ p, lkInDegNew H0 H addrs p =
          ox.pay.children.count p + lkInDegNew H0 (H.erase x) (addrs.erase x) p := fun p => by
        rw [lkInDegNew_erase hndA hxMemA]
        simp only [hH0x, Option.isNone_none, ↓reduceIte, hHx]
        congr 1; refine lkInDegNew_congr fun q hq _ => ?_
        have hqx : q ≠ x := fun h => hndA.not_mem_erase (h ▸ hq)
        simp [LkHeapMap.erase, hqx]
      let steps := ((addrs.erase x).filter (fun p => (H0 p).isNone)).length
      have hwl0 : LkTempWorklistOk H0 R0 steps H (H.erase x) [] LkHeapMap.empty ox.pay.children
          T_rest := by
        refine ⟨hInv0, ?_, ?_, ?_, ?_, hleErase, hSubErase, List.nodup_nil,
          (fun p => by simp [LkHeapMap.empty]), (fun _ => Or.inr rfl), (fun _ _ h => by cases h),
          (fun c hc => hliveErase c (fun h => hxNotCh x ox hHx (h ▸ hc)) (hnd x ox hHx c hc)),
          addrs.erase x, hndA.erase x, ?_, (by simp [steps]), ?_, ?_⟩
        · intro p o hp; by_cases hpx : p = x
          · subst hpx; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpx, ↓reduceIte] at hp; exact hwf p o hp
        · intro p o hp c hc; by_cases hpx : p = x
          · subst hpx; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpx, ↓reduceIte] at hp
            exact hliveErase c (fun h => hxNotCh p o hp (h ▸ hc)) (hnd p o hp c hc)
        · intro p hp
          exact hliveErase p (fun h => by subst h; unfold rcSupp at hp; omega) (hTrestLive p hp)
        · intro p o h0p hp; by_cases hpx : p = x
          · subst hpx; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpx, ↓reduceIte] at hp; exact hLvl p o h0p hp
        · intro p; by_cases hpx : p = x
          · subst hpx; simp [LkHeapMap.erase, hndA.not_mem_erase]
          · rw [List.mem_erase_of_ne hpx, ← hdomA p]; simp [LkHeapMap.erase, hpx]
        · intro p o0 hp0
          have hpx : p ≠ x := fun h => by rw [h, hH0x] at hp0; cases hp0
          obtain ⟨o, hp, a1, a2, a3, a4, a5, hrc⟩ := hOld p o0 hp0
          refine ⟨o, by simp [LkHeapMap.erase, hpx, hp], a1, a2, a3, a4, a5, ?_⟩
          have hs' := hinSplit p
          exact hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
            unfold rcAdd1 at hle1; simp only [hpx, ↓reduceIte, Nat.add_zero] at hle1
            simp only [lkInDegNew]; exact ⟨hne, by omega, hlt1⟩
        · intro p o h0p hp; by_cases hpx : p = x
          · subst hpx; simp [LkHeapMap.erase] at hp
          · simp only [LkHeapMap.erase, hpx, ↓reduceIte] at hp
            have hs' := hinSplit p
            exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
              unfold rcAdd1 at hle1; simp only [hpx, ↓reduceIte, Nat.add_zero] at hle1
              simp only [lkInDegNew]; exact ⟨by omega, hpos1, hlt1⟩
      exact lkTwoZoneExt_dec_free_step hExtFr hm hHx hlast
        (lkTempWorklist_drop_ok steps x ox (H.erase x) [] LkHeapMap.empty hwl0)
        fun H' m' ⟨hs', hle'⟩ hm' => hQ 1#32 H' m' hs' hle' hm'
    · have hnf : lkRcIsLastRef ox.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hdecEq : H.decSharedAt x = H.insert x { ox with hdr := lkDecRc1 ox.hdr } := by
        unfold LkHeapMap.decSharedAt; rw [hHx]
      have hleX : H ⊆_heap (H.decSharedAt x) := lkHeapLe_of_decSharedAt H x
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt x) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleX q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hflX : (lkDecRc1 ox.hdr).tag = ox.hdr.tag ∧ (lkDecRc1 ox.hdr).other = ox.hdr.other ∧
          (lkDecRc1 ox.hdr).csSz = ox.hdr.csSz := by
        cases h0x : H0 x with
        | some ox0 =>
          obtain ⟨o', ho', _, _, _, _, _, hrc'⟩ := hOld x ox0 h0x; rw [ho'] at hHx; cases hHx
          rcases hrc' with hsk | ⟨hne, hle1, hlt1⟩
          · rw [(hstX.1 hsk).1]; exact ⟨rfl, rfl, rfl⟩
          · have hpos0 : 0 < ox0.hdr.rc.toNat := by
              obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
              rcases hacc0 x ox0 h0x with hsk0 | ⟨_, hp0', _⟩
              · exact absurd hsk0 hne
              · exact hp0'
            have hd := (hstX.2 (by omega) hlt1).2 hnf
            exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩
        | none =>
          rcases hNew x ox h0x hHx with hsk | ⟨_, hpos1, hlt1⟩
          · rw [(hstX.1 hsk).1]; exact ⟨rfl, rfl, rfl⟩
          · have hd := (hstX.2 hpos1 hlt1).2 hnf
            exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩
      have hinEq : ∀ q, lkInDegNew H0 (H.decSharedAt x) addrs q = lkInDegNew H0 H addrs q :=
        fun q => lkInDegNew_congr fun y _ _ => by
          rw [hdecEq]; by_cases hyx : y = x <;> simp [LkHeapMap.insert, hyx, hHx]
      refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inr (Or.inr ⟨ox, hHx, hnf⟩)) fun m' hm' =>
        hQ 0#32 (H.decSharedAt x) m' ?_ hleX.to_on hm'
      refine ⟨hInv0, ?_, ?_, fun p hp => hup p (hTrestLive p hp), ?_, addrs, hndA, ?_, ?_, ?_⟩
      · intro p o hp; rw [hdecEq] at hp; by_cases hpx : p = x
        · subst hpx; exact ⟨hx0, hxns⟩
        · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hwf p o hp
      · intro p o hp c hc; rw [hdecEq] at hp; by_cases hpx : p = x
        · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
          exact hup c (hnd p ox hHx c hc)
        · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hup c (hnd p o hp c hc)
      · intro p o h0p hp; rw [hdecEq] at hp; by_cases hpx : p = x
        · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
          have hlv := hLvl p ox h0p hHx
          exact ⟨fun objs sc hpy => by rw [hflX.2.2]; exact hlv.1 objs sc hpy,
            by rw [hflX.1]; exact hlv.2⟩
        · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hLvl p o h0p hp
      · intro p; rw [hdecEq, ← hdomA p]; by_cases hpx : p = x <;> simp [LkHeapMap.insert, hpx, hHx]
      · intro p o0 hp0; rw [hinEq p]
        obtain ⟨o, hp, hpay, hcap, htag, hoth, hcs, hrc⟩ := hOld p o0 hp0
        rw [hdecEq]; by_cases hpx : p = x
        · subst hpx; rw [hHx] at hp; cases hp
          refine ⟨{ ox with hdr := lkDecRc1 ox.hdr }, by simp [LkHeapMap.insert], hpay, hcap,
            by rw [hflX.1]; exact htag, by rw [hflX.2.1]; exact hoth,
            by rw [hflX.2.2]; exact hcs, ?_⟩
          rcases hrc with hsk | ⟨hne, hle1, hlt1⟩
          · exact Or.inl (by rw [(hstX.1 hsk).1]; exact hsk)
          · have hpos0 : 0 < o0.hdr.rc.toNat := by
              obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
              rcases hacc0 p o0 hp0 with hsk0 | ⟨_, hp0', _⟩
              · exact absurd hsk0 hne
              · exact hp0'
            have hd := (hstX.2 (by omega) hlt1).2 hnf
            unfold rcAdd1 at hle1; simp at hle1
            exact Or.inr ⟨hne, by rw [hd.1]; omega, hd.2.2.1⟩
        · refine ⟨o, by simp [LkHeapMap.insert, hpx, hp], hpay, hcap, htag, hoth, hcs,
            hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
              unfold rcAdd1 at hle1; simp [hpx] at hle1; exact ⟨hne, hle1, hlt1⟩⟩
      · intro p o h0p hp; rw [hinEq p]; rw [hdecEq] at hp; by_cases hpx : p = x
        · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
          rcases hNew p ox h0p hHx with hsk | ⟨hle1, hpos1, hlt1⟩
          · exact Or.inl (by rw [(hstX.1 hsk).1]; exact hsk)
          · have hd := (hstX.2 hpos1 hlt1).2 hnf
            unfold rcAdd1 at hle1; simp at hle1
            exact Or.inr ⟨by rw [hd.1]; omega, hd.2.1, hd.2.2.1⟩
        · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp
          exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
            unfold rcAdd1 at hle1; simp [hpx] at hle1; exact ⟨hle1, hpos1, hlt1⟩

end

#assert_std3 lkTempStateLe_dec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlDec
