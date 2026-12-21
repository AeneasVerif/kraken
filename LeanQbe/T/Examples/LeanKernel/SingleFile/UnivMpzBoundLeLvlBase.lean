/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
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
# Wave-E6 Inclusive-MPZ `LkTempStateLe` Base (`SingleFile/UnivMpzBoundLeLvlBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) inclusive-MPZ mirror of
`UnivAlgLevelWpBase`: `LkTempStateLe`, `init`, `heapExt`, `inc`, `alloc_steal`, and `mpzBoundLe`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLvlBase leaked arch imports: {arch.toList}"

private theorem liveCtor_heap_some_b {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ o, H p = some o ∧ o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs sc := by
  rcases h with ⟨h1, h2, hbr⟩
  rcases hbr with ⟨o, ho, ht, hot, hpy⟩ | ⟨_, hp, _⟩
  · exact ⟨h1, h2, o, ho, ht, hot, hpy⟩
  · cases hp

private theorem lkHeapWf_insert_fresh_b {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hwf : LkHeapWf H) (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) :
    LkHeapWf (H.insert p eo) := fun q o hq => by
  by_cases hqp : q = p
  · subst hqp; exact ⟨hp0, hpns⟩
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q o hq

private theorem lkHeapNoDanglingH_insert_fresh_b {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hnd : LkHeapNoDanglingH H) (hfresh : H p = none)
    (hch : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c) :
    LkHeapNoDanglingH (H.insert p eo) := by
  have hle := lkHeapLe_of_alloc (obj := eo) hfresh
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  intro q o hq c hc; by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    exact hup c (hch c hc)
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hnd q o hq c hc)

private theorem lkIncRcN_st_props_b (hdr : LeanObjHdr) :
    (hdr.rc = lkRcStuckSt → lkIncRcN hdr 1 = hdr) ∧
    (1 ≤ hdr.rc.toNat → hdr.rc.toNat < 2 ^ 31 →
      ((lkIncRcN hdr 1).rc = lkRcStuckSt ∨
       ((lkIncRcN hdr 1).rc.toNat = hdr.rc.toNat + 1 ∧ (lkIncRcN hdr 1).rc.toNat < 2 ^ 31)) ∧
      (lkIncRcN hdr 1).tag = hdr.tag ∧ (lkIncRcN hdr 1).other = hdr.other ∧
      (lkIncRcN hdr 1).csSz = hdr.csSz) := by
  constructor
  · intro hst; unfold lkIncRcN; rw [hst]
    have h1 : ¬ ((1 : Nat) = 0 ∨ lkRcStuckSt = 0#32) := by decide
    have h2 : ¬ (lkRcStuckSt.toNat < 2147483648) := by decide
    have h3 : lkRcStuckSt.toNat ≤ lkRcSticky.toNat := by decide
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  · intro h1 hlt
    have hne0 : hdr.rc ≠ 0#32 := fun h => by rw [h] at h1; simp at h1
    have hcond : ¬ ((1 : Nat) = 0 ∨ hdr.rc = 0#32) := fun h => h.elim (by omega) hne0
    have hlt' : hdr.rc.toNat < 2147483648 := hlt
    unfold lkIncRcN; rw [ite_eq_right hcond, ite_eq_left hlt']
    by_cases hlt1 : hdr.rc.toNat + 1 < 2147483648
    · rw [ite_eq_left hlt1]
      refine ⟨Or.inr ⟨?_, ?_⟩, rfl, rfl, rfl⟩ <;> (simp only [BitVec.toNat_ofNat]; omega)
    · rw [ite_eq_right hlt1]; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩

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

private theorem lkInDeg_split_old_new {H0 H : LkHeapMap} {addrs0 addrs : List (BitVec 64)}
    {q : BitVec 64} (hnd0 : addrs0.Nodup) (hnd : addrs.Nodup)
    (hdom0 : ∀ p, (∃ o, H0 p = some o) ↔ p ∈ addrs0)
    (hdom : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrs)
    (hsub : ∀ p o0, H0 p = some o0 → ∃ o, H p = some o ∧ o.pay = o0.pay) :
    lkInDeg H addrs q = lkInDeg H0 addrs0 q + lkInDegNew H0 H addrs q := by
  have haux : ∀ (l : List (BitVec 64)),
      lkInDeg H l q = lkInDeg H0 (l.filter (fun p => (H0 p).isSome)) q + lkInDegNew H0 H l q := by
    intro l; induction l with
    | nil => rfl
    | cons p ps ih =>
      simp only [lkInDeg, lkInDegNew, List.filter_cons]
      cases h0 : H0 p with
      | none =>
        simp only [Option.isSome_none, Option.isNone_none, Bool.false_eq_true, ↓reduceIte, ih]
        cases H p <;> (dsimp only; omega)
      | some o0 =>
        obtain ⟨o, hHp, hpay⟩ := hsub p o0 h0
        simp only [Option.isSome_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          hHp, hpay, lkInDeg, h0, ih]
        omega
  rw [haux addrs]
  have hperm : (addrs.filter (fun p => (H0 p).isSome)).Perm addrs0 := by
    refine (List.perm_ext_iff_of_nodup (hnd.filter _) hnd0).mpr fun p => ?_
    simp only [List.mem_filter, ← hdom, ← hdom0, Option.isSome_iff_exists]
    constructor
    · rintro ⟨_, o0, h0⟩; exact ⟨o0, h0⟩
    · rintro ⟨o0, h0⟩; obtain ⟨o, hHp, _⟩ := hsub p o0 h0; exact ⟨⟨o, hHp⟩, o0, h0⟩
  have hfoldPerm : ∀ {l1 l2 : List (BitVec 64)}, l1.Perm l2 →
    lkInDeg H0 l1 q = lkInDeg H0 l2 q := by
    intro l1 l2 hp; induction hp with
    | nil => rfl
    | cons _ _ ih => simp [lkInDeg, ih]
    | swap _ _ _ => simp only [lkInDeg]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  rw [hfoldPerm hperm]


public section

/-- Exact temporary-allocation state invariant `LkTempStateLe H0 R0 H T`. -/
@[expose] def LkTempStateLe (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
    (H : LkHeapMap) (T : BitVec 64 → Nat) : Prop :=
  LkAlgLevelHeapInvLe H0 R0 ∧
  LkHeapWf H ∧ LkHeapNoDanglingH H ∧
  (∀ p, rcSupp T p → LkLiveObjAtH H p) ∧
  (∀ p o, H0 p = none → H p = some o → LkTempLvlObj o) ∧
  ∃ addrs : List (BitVec 64),
    addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
    (∀ p o0, H0 p = some o0 →
      ∃ o, H p = some o ∧
        o.pay = o0.pay ∧ o.cap = o0.cap ∧ o.hdr.tag = o0.hdr.tag ∧
        o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
        (o.hdr.rc = lkRcStuckSt ∨
          (o0.hdr.rc ≠ lkRcStuckSt ∧
            o0.hdr.rc.toNat + lkInDegNew H0 H addrs p + T p ≤ o.hdr.rc.toNat ∧
            o.hdr.rc.toNat < 2 ^ 31))) ∧
    (∀ p o, H0 p = none → H p = some o →
      o.hdr.rc = lkRcStuckSt ∨
        (lkInDegNew H0 H addrs p + T p ≤ o.hdr.rc.toNat ∧
          0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31))


theorem lkTempStateLe_init {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    (hInv : LkAlgLevelHeapInvLe H0 R0) :
    LkTempStateLe H0 R0 H0 (fun _ => 0) := by
  obtain ⟨hwf, hnd, hmpz, hmpzB, hcs, ⟨addrs, hndA, hdomA, hacc⟩, hRlive⟩ := hInv
  refine ⟨⟨hwf, hnd, hmpz, hmpzB, hcs, ⟨addrs, hndA, hdomA, hacc⟩, hRlive⟩,
    hwf, hnd, (fun _ h => by simp [rcSupp] at h),
    (fun p o h0 h1 => by rw [h0] at h1; cases h1), addrs, hndA, hdomA, (fun p o0 hp => ?_),
    (fun p o h0 h1 => by rw [h0] at h1; cases h1)⟩
  refine ⟨o0, hp, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rcases hacc p o0 hp with hst | ⟨_, hpos, hlt⟩
  · exact Or.inl hst
  · right; rw [lkInDegNew_zero_same]; dsimp only
    refine ⟨fun h => by rw [h] at hlt; exfalso; revert hlt; decide, by omega, hlt⟩

theorem lkTempStateLe_heapExt_H0 {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempStateLe H0 R0 H T) :
    LkHeapExt H0 H := by
  obtain ⟨_, _, _, _, _, addrs, _, _, hOld, _⟩ := hs
  refine ⟨fun p o0 _ hp0 => ?_, fun p o0 o n hp0 hp hrc => ?_⟩
  · obtain ⟨o, hp, hpay, _, htag, hoth, hcs, _⟩ := hOld p o0 hp0
    exact ⟨o, hp, hpay, htag, hoth, hcs⟩
  · obtain ⟨o', hp', _, _, _, _, _, hrc'⟩ := hOld p o0 hp0
    rw [hp'] at hp; cases hp
    rcases hrc' with hst | ⟨hneSt, hle, hlt⟩
    · exact Or.inr hst
    · rcases hrc with ⟨hgt, _⟩ | hst0
      · exact Or.inl ⟨by omega, hlt⟩
      · exact absurd hst0 hneSt

private theorem twoZoneEdge_to_child {H : LkHeapMap} {p q : BitVec 64}
    (he : TwoZoneEdge H LkPersistMap.empty p q) :
    ∃ o, H p = some o ∧ q ∈ o.pay.children := by
  rcases he with ⟨_, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
  · obtain ⟨_, _, o, ho, _, _, hpy⟩ := liveCtor_heap_some_b hc
    exact ⟨o, ho, by rw [hpy]; exact hmem⟩
  · rcases ha with ⟨_, _, hbr⟩
    rcases hbr with ⟨o, _, ho, _, hpy⟩ | ⟨_, _, _, hp, _⟩
    · exact ⟨o, ho, by rw [hpy]; exact hmem⟩
    · cases hp

theorem lkTempStateLe_rev_H0 {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempStateLe H0 R0 H T) :
    LkHeapLeOn (LkLiveObjAtH H0) H H0 ∧ HeapClosed H (LkLiveObjAtH H0) := by
  obtain ⟨⟨_, hnd0, _⟩, hwf, _, _, _, _, _, _, hOld, _⟩ := hs
  refine ⟨fun p o hp0 hp => ?_, fun p c hp0 hedge => ?_⟩
  · rcases hp0 with rfl | hsc | ⟨o0, ho0⟩
    · exact False.elim ((hwf 0#64 o hp).1 rfl)
    · exact False.elim (by rw [(hwf p o hp).2] at hsc; cases hsc)
    · obtain ⟨o', hp', hpay, _, htag, hoth, hcs, _⟩ := hOld p o0 ho0
      rw [hp'] at hp; cases hp
      exact ⟨o0, ho0, hpay.symm, htag.symm, hoth.symm, hcs.symm⟩
  · obtain ⟨o, hp, hc⟩ := twoZoneEdge_to_child hedge
    rcases hp0 with rfl | hsc | ⟨o0, ho0⟩
    · exact False.elim ((hwf 0#64 o hp).1 rfl)
    · exact False.elim (by rw [(hwf p o hp).2] at hsc; cases hsc)
    · obtain ⟨o', hp', hpay, _⟩ := hOld p o0 ho0
      rw [hp'] at hp; cases hp; rw [hpay] at hc
      exact hnd0 p o0 ho0 c hc

theorem lkProtectedLe_closed {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempStateLe H0 R0 H T) :
    HeapClosed H (LkProtected H0 H T) := fun p c hp hedge =>
  hp.elim (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs).2 p c h0 hedge))
    (fun hR => Or.inr (TwoZoneReach.step hR hedge))




theorem lkProtectedLe_live {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempStateLe H0 R0 H T)
    {p : BitVec 64} (hp : LkProtected H0 H T p) : LkLiveObjAtH H p := by
  have hext := lkTempStateLe_heapExt_H0 hs
  rcases hp with h0 | hR
  · rcases h0 with rfl | hsc | ⟨o0, ho0⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · obtain ⟨o, ho, _⟩ := hext.1 p o0 trivial ho0; exact Or.inr (Or.inr ⟨o, ho⟩)
  · exact (liveFootprint_reach hs.2.2.1 hs.2.2.2.1).1 p hR

theorem lkHeapLeOn_protectedLe_trans {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H1 H2 H3 : LkHeapMap} {T : BitVec 64 → Nat}
    (hs1 : LkTempStateLe H0 R0 H1 T)
    (h12 : LkHeapLeOn (LkProtected H0 H1 T) H1 H2)
    (h23 : LkHeapLeOn (LkProtected H0 H2 T) H2 H3) :
    LkHeapLeOn (LkProtected H0 H1 T) H1 H3 := by
  have hsub : ∀ p, LkProtected H0 H1 T p → LkProtected H0 H2 T p := fun p hp =>
    hp.elim Or.inl fun hR => by
      have hfp1 : LiveFootprint H1 (HeapReach H1 (rcSupp T)) :=
        liveFootprint_reach hs1.2.2.1 hs1.2.2.2.1
      have hleR : LkHeapLeOn (HeapReach H1 (rcSupp T)) H1 H2 :=
        LkHeapLeOn.anti (fun _ h => Or.inr h) h12
      exact Or.inr (heapReach_of_heapLeOn hfp1 hleR (fun _ hr => TwoZoneReach.root hr) p hR)
  exact LkHeapLeOn.trans h12 (LkHeapLeOn.anti hsub h23)

theorem liveLevelIn_mono_protectedLe {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H H' : LkHeapMap} {T : BitVec 64 → Nat}
    (hs : LkTempStateLe H0 R0 H T) (hle : LkHeapLeOn (LkProtected H0 H T) H H')
    {p : BitVec 64} {u : LkLevel} (hP : LkProtected H0 H T p) (hu : LiveLevelIn H p u) :
    LiveLevelIn H' p u :=
  liveLevelIn_mono_on hle (lkProtectedLe_closed hs) hP hu

theorem lkTempStateLe_to_rcInv {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempStateLe H0 R0 H T) :
    LkRcInv H (rcAdd R0 T) ∧ (∀ p, rcSupp (rcAdd R0 T) p → LkLiveObjAtH H p) := by
  obtain ⟨⟨_, hnd0, _, _, _, ⟨addrs0, hndA0, hdomA0, hacc0⟩, hRlive0⟩,
    hwf, _, hTlive, _, addrs, hndA, hdomA, hOld, hNew⟩ := hs
  have hsub : ∀ p o0, H0 p = some o0 → ∃ o, H p = some o ∧ o.pay = o0.pay := fun p o0 hp0 =>
    let ⟨o, hp, hpay, _⟩ := hOld p o0 hp0; ⟨o, hp, hpay⟩
  have hLive : ∀ p, rcSupp (rcAdd R0 T) p → LkLiveObjAtH H p := fun p hp => by
    unfold rcSupp rcAdd at hp
    by_cases hR : 0 < R0 p
    · rcases hRlive0 p hR with rfl | hsc | ⟨o0, ho0⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨o, ho, _⟩ := hOld p o0 ho0; exact Or.inr (Or.inr ⟨o, ho⟩)
    · exact hTlive p (by unfold rcSupp; omega)
  refine ⟨⟨addrs, hndA, hdomA, fun p o hp => ?_⟩, hLive⟩
  rw [lkInDeg_split_old_new hndA0 hndA hdomA0 hdomA hsub]
  cases h0 : H0 p with
  | some o0 =>
    obtain ⟨o', hp', _, _, _, _, _, hrc'⟩ := hOld p o0 h0
    rw [hp'] at hp; cases hp
    rcases hrc' with hsk | ⟨hneSt, hle, hlt⟩
    · exact Or.inl hsk
    · rcases hacc0 p o0 h0 with hst0 | ⟨hle0, hpos0, _⟩
      · exact absurd hst0 hneSt
      · right; unfold rcAdd; exact ⟨by omega, by omega, hlt⟩
  | none =>
    have hR0 : R0 p = 0 := by
      cases h : R0 p with
      | zero => rfl
      | succ _ =>
        rcases hRlive0 p (by unfold rcSupp; omega) with rfl | hsc | ⟨o0, ho0⟩
        · exact False.elim ((hwf 0#64 o hp).1 rfl)
        · exact False.elim (by rw [(hwf p o hp).2] at hsc; cases hsc)
        · rw [h0] at ho0; cases ho0
    have hIn0 : lkInDeg H0 addrs0 p = 0 := by
      have aux : ∀ l : List (BitVec 64), lkInDeg H0 l p = 0 := fun l => by
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [lkInDeg, ih, Nat.add_zero]
          cases hx : H0 x with
          | none => rfl
          | some ox =>
            have hnot : p ∉ ox.pay.children := fun hm => by
              rcases hnd0 x ox hx p hm with rfl | hsc | ⟨o0, ho0⟩
              · exact (hwf 0#64 o hp).1 rfl
              · rw [(hwf p o hp).2] at hsc; cases hsc
              · rw [h0] at ho0; cases ho0
            exact List.count_eq_zero.mpr hnot
      exact aux addrs0
    rcases hNew p o h0 hp with hst | ⟨hle, hpos, hlt⟩
    · exact Or.inl hst
    · right; unfold rcAdd; rw [hIn0, hR0]; exact ⟨by omega, hpos, hlt⟩

theorem lkTempStateLe_to_algInv {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} (hs : LkTempStateLe H0 R0 H (fun _ => 0)) :
    LkAlgLevelHeapInvLe H R0 ∧ LkHeapExt H0 H := by
  have hext := lkTempStateLe_heapExt_H0 hs
  obtain ⟨hrc, hRlive⟩ := lkTempStateLe_to_rcInv hs
  rw [rcAdd_zero_right] at hrc hRlive
  obtain ⟨⟨_, _, hmpz0, hmpzB0, hcs0, _, _⟩, hwf, hnd, _, hLvl, _, _, _, hOld, _⟩ := hs
  have hmpz : LkHeapMpzWf H := fun p o a s d ls c hp hpay => by
    cases h0 : H0 p with
    | some o0 =>
      obtain ⟨o', hp', hpay', _, _, _, _, _⟩ := hOld p o0 h0
      rw [hp'] at hp; cases hp; rw [hpay'] at hpay
      exact hmpz0 p o0 a s d ls c h0 hpay
    | none =>
      rcases (hLvl p o h0 hp).2 with ⟨_, _, _, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ <;>
        (rw [hc] at hpay; cases hpay)
  have hmpzB : LkHeapMpzBoundLe H := fun p o a s d ls c hp hpay => by
    cases h0 : H0 p with
    | some o0 =>
      obtain ⟨o', hp', hpay', _, _, _, _, _⟩ := hOld p o0 h0
      rw [hp'] at hp; cases hp; rw [hpay'] at hpay
      exact hmpzB0 p o0 a s d ls c h0 hpay
    | none =>
      rcases (hLvl p o h0 hp).2 with ⟨_, _, _, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ <;>
        (rw [hc] at hpay; cases hpay)
  have hcs : ∀ p o, H p = some o → LkObjCsSzWf o := fun p o hp => by
    cases h0 : H0 p with
    | some o0 =>
      obtain ⟨o', hp', hpay', hcap', _, _, hcs', _⟩ := hOld p o0 h0
      rw [hp'] at hp; cases hp
      intro objs sc hpy; rw [hpay'] at hpy; rw [hcs', hcap']
      exact hcs0 p o0 h0 objs sc hpy
    | none => exact (hLvl p o h0 hp).1
  exact ⟨⟨hwf, hnd, hmpz, hmpzB, hcs, hrc, hRlive⟩, hext⟩

private theorem lkTempLvlObj_ctor_shape {H0 H : LkHeapMap} {R0 T}
    (hs : LkTempStateLe H0 R0 H T) {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    (∃ o0, H0 p = some o0) ∨
    (tag = 1 ∧ objs.length = 1 ∧ sc.length = 8) ∨
    ((tag = 2 ∨ tag = 3) ∧ objs.length = 2 ∧ sc.length = 8) := by
  obtain ⟨_, _, _, _, hLvl, _⟩ := hs
  obtain ⟨_, _, o, ho, htg, _, hpy⟩ := liveCtor_heap_some_b hc
  cases h0 : H0 p with
  | some o0 => exact Or.inl ⟨o0, rfl⟩
  | none =>
    right
    rcases (hLvl p o h0 ho).2 with ⟨ht1, u, sc', hpy', hsl⟩ | ⟨ht23, u, v, sc', hpy', hsl⟩
    · rw [hpy] at hpy'; cases hpy'
      left; exact ⟨by rw [← htg, ht1]; decide, rfl, hsl⟩
    · rw [hpy] at hpy'; cases hpy'
      right; refine ⟨?_, rfl, hsl⟩
      rcases ht23 with h2 | h3
      · left; rw [← htg, h2]; decide
      · right; rw [← htg, h3]; decide

theorem lkTempStateLe_liveExpr_back {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempStateLe H0 R0 H T)
    {p : BitVec 64} {e : LkExpr} (he : LiveExprIn H p e) :
    LiveExprIn H0 p e ∨ ∃ nm, e = .fvar nm := by
  obtain ⟨hRev, hCl⟩ := lkTempStateLe_rev_H0 hs
  have hofH0 : (∃ o0, H0 p = some o0) → LiveExprIn H0 p e := fun hp0 =>
    liveExprIn_mono_on hRev hCl (Or.inr (Or.inr hp0)) he
  cases e with
  | fvar nm => exact Or.inr ⟨nm, rfl⟩
  | bvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩
    rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨ht, _, _⟩ | ⟨_, hlen, _⟩
    · exact Or.inl (hofH0 h)
    · simp at ht
    · simp at hlen
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨_, hlen, _⟩ | ⟨ht, _, _⟩
    · exact Or.inl (hofH0 h)
    · simp at hlen
    · simp at ht
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨_, hlen, _⟩ | ⟨_, hlen, _⟩
    · exact Or.inl (hofH0 h)
    · simp at hlen
    · simp at hlen
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨_, hlen, _⟩ | ⟨_, hlen, _⟩
    · exact Or.inl (hofH0 h)
    · simp at hlen
    · simp at hlen

theorem lkTempStateLe_liveCInfo_back {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempStateLe H0 R0 H T)
    {p : BitVec 64} {ci : LkConstInfo} (hci : LiveCInfoIn H p ci) :
    LiveCInfoIn H0 p ci := by
  obtain ⟨hRev, hCl⟩ := lkTempStateLe_rev_H0 hs
  have hH0 : ∃ o0, H0 p = some o0 := by
    cases ci <;> (
      rcases hci with ⟨_, hc, _⟩
      rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨_, _, hsl⟩ | ⟨_, _, hsl⟩
      · exact h
      · simp at hsl
      · simp at hsl)
  exact liveCInfoIn_mono_on hRev hCl (Or.inr (Or.inr hH0)) hci

theorem lkTempStateLe_liveLevels_back {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempStateLe H0 R0 H T)
    {p : BitVec 64} {ls : List LkLevel} (hls : LiveLevelsIn H p ls) :
    LiveLevelsIn H0 p ls := by
  obtain ⟨hRev, hCl⟩ := lkTempStateLe_rev_H0 hs
  cases ls with
  | nil => exact hls
  | cons _ _ =>
    rcases hls with ⟨_, _, hc, _, _⟩
    have hH0 : ∃ o0, H0 p = some o0 := by
      rcases lkTempLvlObj_ctor_shape hs hc with h | ⟨_, _, hsl⟩ | ⟨_, _, hsl⟩
      · exact h
      · simp at hsl
      · simp at hsl
    exact liveLevelsIn_mono_on hRev hCl (Or.inr (Or.inr hH0)) ⟨_, _, hc, ‹_›, ‹_›⟩

theorem lkTempStateLe_inc {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} {x : BitVec 64}
    (hs : LkTempStateLe H0 R0 H T) (hx : LkLiveObjAtH H x) :
    LkTempStateLe H0 R0 (H.incAtN x 1) (rcAdd1 T x) ∧ H ⊆_heap (H.incAtN x 1) := by
  have hle : H ⊆_heap (H.incAtN x 1) := lkHeapLe_of_incAtN H x 1
  obtain ⟨hInv0, hwf, hnd, hTlive, hLvl, addrs, hndA, hdomA, hOld, hNew⟩ := hs
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN x 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hin : ∀ p, lkInDegNew H0 (H.incAtN x 1) addrs p = lkInDegNew H0 H addrs p := fun p =>
    lkInDegNew_congr fun q _ _ => by
      unfold LkHeapMap.incAtN; cases hHx : H x with
      | none => rfl
      | some ox => by_cases hqx : q = x <;> simp [LkHeapMap.insert, hqx, hHx]
  refine ⟨⟨hInv0, ?_, ?_, ?_, ?_, addrs, hndA, ?_, ?_, ?_⟩, hle⟩
  · intro p o hp; unfold LkHeapMap.incAtN at hp
    cases hHx : H x with
    | none => rw [hHx] at hp; exact hwf p o hp
    | some ox =>
      rw [hHx] at hp; by_cases hpx : p = x
      · subst hpx; exact hwf p ox hHx
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hwf p o hp
  · intro p o hp c hc; unfold LkHeapMap.incAtN at hp
    cases hHx : H x with
    | none => rw [hHx] at hp; exact hup c (hnd p o hp c hc)
    | some ox =>
      rw [hHx] at hp; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
        subst hp; exact hup c (hnd p ox hHx c hc)
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hup c (hnd p o hp c hc)
  · intro p hp; by_cases hpx : p = x
    · subst hpx; exact hup p hx
    · exact hup p (hTlive p (by dsimp only [rcSupp, rcAdd1] at hp ⊢; simp [hpx] at hp; exact hp))
  · intro p o h0p hp; unfold LkHeapMap.incAtN at hp
    cases hHx : H x with
    | none => rw [hHx] at hp; exact hLvl p o h0p hp
    | some ox =>
      rw [hHx] at hp; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        have hlv := hLvl p ox h0p hHx; have hst := lkIncRcN_st_props_b ox.hdr
        have hfl : (lkIncRcN ox.hdr 1).tag = ox.hdr.tag ∧
            (lkIncRcN ox.hdr 1).csSz = ox.hdr.csSz := by
          rcases hNew p ox h0p hHx with hsk | ⟨_, hpos, hlt⟩
          · rw [hst.1 hsk]; exact ⟨rfl, rfl⟩
          · have hp2 := hst.2 hpos hlt; exact ⟨hp2.2.1, hp2.2.2.2⟩
        exact ⟨fun objs sc hpy => by rw [hfl.2]; exact hlv.1 objs sc hpy,
          by rw [hfl.1]; exact hlv.2⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hLvl p o h0p hp
  · intro p; rw [← hdomA p]; unfold LkHeapMap.incAtN
    cases hHx : H x with
    | none => rfl
    | some ox => by_cases hpx : p = x <;> simp [LkHeapMap.insert, hpx, hHx]
  · intro p o0 hp0; rw [hin p]
    obtain ⟨o, hp, hpay, hcap, htag, hoth, hcs, hrc⟩ := hOld p o0 hp0
    unfold LkHeapMap.incAtN; cases hHx : H x with
    | none =>
      have hpx : p ≠ x := fun h => by rw [h, hHx] at hp; cases hp
      refine ⟨o, hp, hpay, hcap, htag, hoth, hcs,
        hrc.imp id fun ⟨hne, hle1, hlt1⟩ => ⟨hne, by unfold rcAdd1; simp [hpx]; exact hle1, hlt1⟩⟩
    | some ox =>
      by_cases hpx : p = x
      · subst hpx; rw [hp] at hHx; cases hHx
        have hst := lkIncRcN_st_props_b o.hdr
        rcases hrc with hsk | ⟨hne, hle1, hlt1⟩
        · refine ⟨{ o with hdr := lkIncRcN o.hdr 1 }, by simp [LkHeapMap.insert], hpay, hcap,
            by rw [hst.1 hsk]; exact htag, by rw [hst.1 hsk]; exact hoth,
            by rw [hst.1 hsk]; exact hcs, Or.inl (by rw [hst.1 hsk]; exact hsk)⟩
        · have hpos0 : 0 < o0.hdr.rc.toNat := by
            obtain ⟨_, _, _, _, _, ⟨_, _, _, hacc0⟩, _⟩ := hInv0
            rcases hacc0 p o0 hp0 with hsk0 | ⟨_, hp0', _⟩
            · exact absurd hsk0 hne
            · exact hp0'
          have hp2 := hst.2 (by omega) hlt1
          refine ⟨{ o with hdr := lkIncRcN o.hdr 1 }, by simp [LkHeapMap.insert], hpay, hcap,
            by rw [hp2.2.1]; exact htag, by rw [hp2.2.2.1]; exact hoth,
            by rw [hp2.2.2.2]; exact hcs, ?_⟩
          rcases hp2.1 with hsk' | ⟨heq', hlt'⟩
          · exact Or.inl hsk'
          · right; dsimp only [rcAdd1]; simp; exact ⟨hne, by omega, hlt'⟩
      · refine ⟨o, by simp [LkHeapMap.insert, hpx, hp], hpay, hcap, htag, hoth, hcs,
          hrc.imp id fun ⟨hne, hle1, hlt1⟩ => ⟨hne,
            by dsimp only [rcAdd1]; simp [hpx]; exact hle1, hlt1⟩⟩
  · intro p o h0p hp; rw [hin p]; unfold LkHeapMap.incAtN at hp
    cases hHx : H x with
    | none =>
      rw [hHx] at hp; dsimp only at hp
      have hpx : p ≠ x := fun h => by rw [h, hHx] at hp; cases hp
      exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ =>
        ⟨by unfold rcAdd1; simp [hpx]; exact hle1, hpos1, hlt1⟩
    | some ox =>
      rw [hHx] at hp; dsimp only at hp; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        have hst := lkIncRcN_st_props_b ox.hdr
        rcases hNew p ox h0p hHx with hsk | ⟨hle1, hpos1, hlt1⟩
        · exact Or.inl (by rw [hst.1 hsk]; exact hsk)
        · have hp2 := hst.2 hpos1 hlt1
          rcases hp2.1 with hsk' | ⟨heq', hlt'⟩
          · exact Or.inl hsk'
          · right; unfold rcAdd1; simp; exact ⟨by omega, by omega, hlt'⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp
        exact (hNew p o h0p hp).imp id fun ⟨hle1, hpos1, hlt1⟩ =>
          ⟨by unfold rcAdd1; simp [hpx]; exact hle1, hpos1, hlt1⟩

theorem lkTempStateLe_alloc_steal {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T_rest : BitVec 64 → Nat} {p : BitVec 64} {eo : LkHeapObj}
    (hs : LkTempStateLe H0 R0 H (rcAdd T_rest (rcList eo.pay.children)))
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (hfresh : H p = none)
    (hrc1 : eo.hdr.rc = 1#32) (hlvl : LkTempLvlObj eo) :
    LkTempStateLe H0 R0 (H.insert p eo) (rcAdd1 T_rest p) ∧ H ⊆_heap (H.insert p eo) := by
  have hle : H ⊆_heap (H.insert p eo) := lkHeapLe_of_alloc hfresh
  obtain ⟨hInv0, hwf, hnd, hTlive, hLvl, addrs, hndA, hdomA, hOld, hNew⟩ := hs
  have hH0p : H0 p = none := by
    cases h0 : H0 p with
    | none => rfl
    | some o0 => obtain ⟨o, ho, _⟩ := hOld p o0 h0; rw [hfresh] at ho; cases ho
  have hpNotA : p ∉ addrs := fun h => by
    obtain ⟨o, ho⟩ := (hdomA p).mpr h; rw [hfresh] at ho; cases ho
  have hTrestP : T_rest p = 0 := by
    cases h : T_rest p with
    | zero => rfl
    | succ _ =>
      rcases hTlive p (by unfold rcSupp rcAdd; omega) with rfl | hsc | ⟨o, ho⟩
      · exact False.elim (hp0 rfl)
      · rw [hpns] at hsc; cases hsc
      · rw [hfresh] at ho; cases ho
  have hChLive : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c := fun c hc =>
    hTlive c (by
      dsimp only [rcSupp, rcAdd, rcList]
      have hpos : 0 < eo.pay.children.count c := by simpa [List.count_pos_iff] using hc
      omega)
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hinNew : ∀ q, lkInDegNew H0 (H.insert p eo) (p :: addrs) q =
      eo.pay.children.count q + lkInDegNew H0 H addrs q := fun q => by
    simp only [lkInDegNew, hH0p, Option.isNone_none, ↓reduceIte, LkHeapMap.insert]
    congr 1; refine lkInDegNew_congr fun x hx _ => ?_
    have hxp : x ≠ p := fun heq => hpNotA (heq ▸ hx)
    simp [LkHeapMap.insert, hxp]
  refine ⟨⟨hInv0, lkHeapWf_insert_fresh_b hwf hp0 hpns,
    lkHeapNoDanglingH_insert_fresh_b hnd hfresh hChLive, ?_, ?_,
    p :: addrs, List.nodup_cons.mpr ⟨hpNotA, hndA⟩, ?_, ?_, ?_⟩, hle⟩
  · intro q hq; unfold rcSupp rcAdd1 at hq
    by_cases hqp : q = p
    · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
    · rw [ite_eq_right hqp, Nat.add_zero] at hq
      exact hup q (hTlive q (by unfold rcSupp rcAdd; omega))
  · intro q o h0q hq; by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact hlvl
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hLvl q o h0q hq
  · intro q; by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert]
    · simp [LkHeapMap.insert, hqp, hdomA q]
  · intro q o0 hq0
    have hqp : q ≠ p := fun heq => by rw [heq, hH0p] at hq0; cases hq0
    obtain ⟨o, ho, hpay, hcap, htag, hoth, hcs, hrc⟩ := hOld q o0 hq0
    refine ⟨o, by simp [LkHeapMap.insert, hqp, ho], hpay, hcap, htag, hoth, hcs, ?_⟩
    rw [hinNew q]
    exact hrc.imp id fun ⟨hne, hle1, hlt1⟩ => by
      dsimp only [rcAdd, rcList] at hle1; dsimp only [rcAdd1]; simp [hqp]
      exact ⟨hne, by omega, hlt1⟩
  · intro q o h0q hq; rw [hinNew q]; by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      have hpNotCh : q ∉ eo.pay.children := fun hm => by
        rcases hChLive q hm with rfl | hsc | ⟨op, hop⟩
        · exact hp0 rfl
        · rw [hpns] at hsc; cases hsc
        · rw [hfresh] at hop; cases hop
      have hin0 : lkInDegNew H0 H addrs q = 0 := by
        have aux : ∀ l : List (BitVec 64), lkInDegNew H0 H l q = 0 := fun l => by
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [lkInDegNew, ih, Nat.add_zero]
            cases hx0 : H0 x with
            | some _ => simp
            | none =>
              simp only [Option.isNone_none, ↓reduceIte]
              cases hx : H x with
              | none => rfl
              | some ox =>
                have hnot : q ∉ ox.pay.children := fun hm => by
                  rcases hnd x ox hx q hm with rfl | hsc | ⟨op, hop⟩
                  · exact hp0 rfl
                  · rw [hpns] at hsc; cases hsc
                  · rw [hfresh] at hop; cases hop
                exact List.count_eq_zero.mpr hnot
        exact aux addrs
      right; dsimp only [rcAdd1]; rw [List.count_eq_zero.mpr hpNotCh, hin0, hTrestP, hrc1]
      simp
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      exact (hNew q o h0q hq).imp id fun ⟨hle1, hpos1, hlt1⟩ => by
        dsimp only [rcAdd, rcList] at hle1; dsimp only [rcAdd1]; simp [hqp]
        exact ⟨by omega, hpos1, hlt1⟩

theorem lkTempStateLe_objWf_csSz {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempStateLe H0 R0 H T) :
    ∀ p o, H p = some o → LkObjCsSzWf o := by
  obtain ⟨⟨_, _, _, _, hcs0, _, _⟩, _, _, _, hLvl, _, _, _, hOld, _⟩ := hs
  intro p o hp; cases h0 : H0 p with
  | some o0 =>
    obtain ⟨o', hp', hpay', hcap', _, _, hcs', _⟩ := hOld p o0 h0
    rw [hp'] at hp; cases hp
    intro objs sc hpy; rw [hpay'] at hpy; rw [hcs', hcap']; exact hcs0 p o0 h0 objs sc hpy
  | none => exact (hLvl p o h0 hp).1

theorem lkTempStateLe_mpzBoundLe {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {H : LkHeapMap} {T : BitVec 64 → Nat} (hs : LkTempStateLe H0 R0 H T) :
    LkHeapMpzBoundLe H := by
  obtain ⟨⟨_, _, _, hmpzB0, _, _, _⟩, _, _, _, hLvl, _, _, _, hOld, _⟩ := hs
  intro p o a s d ls c hp hpay; cases h0 : H0 p with
  | some o0 =>
    obtain ⟨o', hp', hpay', _, _, _, _, _⟩ := hOld p o0 h0
    rw [hp'] at hp; cases hp; rw [hpay'] at hpay; exact hmpzB0 p o0 a s d ls c h0 hpay
  | none =>
    rcases (hLvl p o h0 hp).2 with ⟨_, _, _, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ <;>
      (rw [hc] at hpay; cases hpay)



/-- Direct repack bridge from `LkTempStateLe H0 R0 H (fun _ => 0)` to `LkAlgHeapInvLe M H R0`! -/
theorem lkTempStateLe_to_algHeapInvLe {M : Nat} {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    (hmd0 : ∀ p e, LiveExprIn H0 p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e)
    (hs : LkTempStateLe H0 R0 H (fun _ => 0)) :
    LkAlgHeapInvLe M H R0 ∧ LkHeapExt H0 H := by
  obtain ⟨⟨hwf, hnd, hmpz, hmpzLe, hcs, hrc, hRlive⟩, hext⟩ := lkTempStateLe_to_algInv hs
  exact ⟨⟨hwf, hnd, fun p e he => (lkTempStateLe_liveExpr_back hs he).elim (hmd0 p e)
      (fun ⟨_, hEq⟩ => by subst hEq; exact ⟨Nat.zero_le _, trivial⟩),
    hmpz, hmpzLe, hcs, hrc, hRlive⟩, hext⟩


end

#assert_std3 LkTempStateLe
#assert_std3 lkTempStateLe_init
#assert_std3 lkTempStateLe_heapExt_H0
#assert_std3 lkTempStateLe_rev_H0
#assert_std3 lkProtectedLe_closed
#assert_std3 lkProtectedLe_live
#assert_std3 lkHeapLeOn_protectedLe_trans
#assert_std3 liveLevelIn_mono_protectedLe
#assert_std3 lkTempStateLe_to_rcInv
#assert_std3 lkTempStateLe_to_algInv
#assert_std3 lkTempStateLe_liveExpr_back
#assert_std3 lkTempStateLe_liveCInfo_back
#assert_std3 lkTempStateLe_liveLevels_back
#assert_std3 lkTempStateLe_inc
#assert_std3 lkTempStateLe_alloc_steal
#assert_std3 lkTempStateLe_objWf_csSz
#assert_std3 lkTempStateLe_mpzBoundLe
#assert_std3 lkTempStateLe_to_algHeapInvLe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
