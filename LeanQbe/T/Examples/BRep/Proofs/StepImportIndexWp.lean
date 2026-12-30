/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGraphMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportWpKit
public import LeanQbe.T.Examples.BRep.Proofs.StepImportLexWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportRealWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportIdxWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proof — Entity Table Indexer (`StepImportIndexWp.lean`)

100% Tier-1 full functional WP proof (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
for function `16` (`brep_stepimp_index_entities`, EXPORT 2) of `BRep/Src/StepImport.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.StepImport
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.StepImpKit
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure Flat-`u32` Entity Array & Sorted Insertion Lemmas -/

private def siEntAt (ws : List (BitVec 32)) (i : Nat) : StepImpEntModel :=
  { entityId := (ws.getD (4 * i) 0#32).toNat,
    kind := (ws.getD (4 * i + 1) 0#32).toNat,
    payloadOff := (ws.getD (4 * i + 2) 0#32).toNat,
    payloadLen := (ws.getD (4 * i + 3) 0#32).toNat }

private def siSetEnt (ws : List (BitVec 32)) (i : Nat) (e : StepImpEntModel) :
    List (BitVec 32) :=
  (((ws.set (4 * i) (BitVec.ofNat 32 e.entityId)).set (4 * i + 1) (BitVec.ofNat 32 e.kind)).set
    (4 * i + 2) (BitVec.ofNat 32 e.payloadOff)).set (4 * i + 3) (BitVec.ofNat 32 e.payloadLen)

private def siTrailerRes (raw : List UInt8) (pos : Nat) (acc : List StepImpEntModel) :
    StepImpRes (List StepImpEntModel) :=
  match (do
    let p1 ← stepImpMatchChunk raw pos 0x003B434553444E45 7
    let p2 ← stepImpSkipWs raw p1
    let p3 ← stepImpMatchChunk raw p2 0x2D4F53492D444E45 8
    let p4 ← stepImpMatchChunk raw p3 0x31322D3330333031 8
    let p5 ← stepImpMatchChunk raw p4 59 1
    stepImpSkipWs raw p5) with
  | some pFin => if pFin == raw.length then .ok acc else .errSyntax
  | none => .errSyntax

private theorem siEntsOfWords_length (ws : List (BitVec 32)) (n : Nat) :
    (stepImpEntsOfWords ws n).length = n := by
  unfold stepImpEntsOfWords; simp

private theorem siEntsOfWords_getD {ws : List (BitVec 32)} {n i : Nat} (hi : i < n) :
    (stepImpEntsOfWords ws n).getD i default = siEntAt ws i := by
  unfold stepImpEntsOfWords siEntAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private theorem siSetEnt_length (ws : List (BitVec 32)) (i : Nat) (e : StepImpEntModel) :
    (siSetEnt ws i e).length = ws.length := by
  unfold siSetEnt; simp

private theorem list_getD_set_eq {α : Type} (xs : List α) (i : Nat) (v d : α)
    (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]; rfl

private theorem list_getD_set_ne {α : Type} (xs : List α) (i j : Nat) (v d : α) (hne : i ≠ j) :
    (xs.set i v).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem siEntAt_setEnt_eq {ws : List (BitVec 32)} {i : Nat} {e : StepImpEntModel}
    (hi : 4 * i + 3 < ws.length)
    (h1 : e.entityId < 2 ^ 32) (h2 : e.kind < 2 ^ 32)
    (h3 : e.payloadOff < 2 ^ 32) (h4 : e.payloadLen < 2 ^ 32) :
    siEntAt (siSetEnt ws i e) i = e := by
  unfold siEntAt siSetEnt
  have l0 : 4 * i < ws.length := by omega
  have g0 : ((((ws.set (4 * i) (BitVec.ofNat 32 e.entityId)).set (4 * i + 1)
      (BitVec.ofNat 32 e.kind)).set (4 * i + 2) (BitVec.ofNat 32 e.payloadOff)).set
      (4 * i + 3) (BitVec.ofNat 32 e.payloadLen)).getD (4 * i) 0#32 =
        BitVec.ofNat 32 e.entityId := by
    rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
      list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ l0]
  have g1 : ((((ws.set (4 * i) (BitVec.ofNat 32 e.entityId)).set (4 * i + 1)
      (BitVec.ofNat 32 e.kind)).set (4 * i + 2) (BitVec.ofNat 32 e.payloadOff)).set
      (4 * i + 3) (BitVec.ofNat 32 e.payloadLen)).getD (4 * i + 1) 0#32 =
        BitVec.ofNat 32 e.kind := by
    rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
      list_getD_set_eq _ _ _ _ (by simp; omega)]
  have g2 : ((((ws.set (4 * i) (BitVec.ofNat 32 e.entityId)).set (4 * i + 1)
      (BitVec.ofNat 32 e.kind)).set (4 * i + 2) (BitVec.ofNat 32 e.payloadOff)).set
      (4 * i + 3) (BitVec.ofNat 32 e.payloadLen)).getD (4 * i + 2) 0#32 =
      BitVec.ofNat 32 e.payloadOff := by
    rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by simp; omega)]
  have g3 : ((((ws.set (4 * i) (BitVec.ofNat 32 e.entityId)).set (4 * i + 1)
      (BitVec.ofNat 32 e.kind)).set (4 * i + 2) (BitVec.ofNat 32 e.payloadOff)).set
      (4 * i + 3) (BitVec.ofNat 32 e.payloadLen)).getD (4 * i + 3) 0#32 =
      BitVec.ofNat 32 e.payloadLen := by
    rw [list_getD_set_eq _ _ _ _ (by simp; omega)]
  rw [g0, g1, g2, g3]
  cases e
  simp only [StepImpEntModel.mk.injEq, BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4⟩

private theorem siEntAt_setEnt_ne {ws : List (BitVec 32)} {i j : Nat} {e : StepImpEntModel}
    (hne : i ≠ j) :
    siEntAt (siSetEnt ws i e) j = siEntAt ws j := by
  unfold siEntAt siSetEnt
  rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
    list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
    list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
    list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
    list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
    list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
    list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
    list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega)]

private theorem siEntAt_copy {ws : List (BitVec 32)} {dst src : Nat}
    (hd : 4 * dst + 3 < ws.length) (hs : 4 * src + 3 < ws.length) :
    let ws' := (((ws.set (4 * dst) (ws[4 * src]'(by omega))).set
        (4 * dst + 1) (ws[4 * src + 1]'(by omega))).set
        (4 * dst + 2) (ws[4 * src + 2]'(by omega))).set
        (4 * dst + 3) (ws[4 * src + 3]'(by omega))
    ws'.length = ws.length ∧
    siEntAt ws' dst = siEntAt ws src ∧
    ∀ j, j ≠ dst → siEntAt ws' j = siEntAt ws j := by
  have hEq : (((ws.set (4 * dst) (ws[4 * src]'(by omega))).set
      (4 * dst + 1) (ws[4 * src + 1]'(by omega))).set
      (4 * dst + 2) (ws[4 * src + 2]'(by omega))).set
      (4 * dst + 3) (ws[4 * src + 3]'(by omega)) = siSetEnt ws dst (siEntAt ws src) := by
    unfold siSetEnt siEntAt
    have g : ∀ k (hk : k < ws.length), BitVec.ofNat 32 (ws.getD k 0#32).toNat = ws[k]'hk := by
      intro k hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [g (4 * src) (by omega), g (4 * src + 1) (by omega),
      g (4 * src + 2) (by omega), g (4 * src + 3) (by omega)]
  dsimp only; rw [hEq]
  refine ⟨siSetEnt_length ws dst _, ?_, fun j hj => siEntAt_setEnt_ne hj.symm⟩
  exact siEntAt_setEnt_eq hd (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _)

private theorem siEntsOfWords_ext {ws : List (BitVec 32)} {n : Nat} {xs : List StepImpEntModel}
    (hLen : xs.length = n)
    (hAt : ∀ i (hi : i < n), siEntAt ws i = xs[i]'(hLen.symm ▸ hi)) :
    stepImpEntsOfWords ws n = xs := by
  apply List.ext_getElem
  · rw [siEntsOfWords_length, hLen]
  · intro i h1 h2
    have hi : i < n := by rwa [siEntsOfWords_length] at h1
    have hD := siEntsOfWords_getD (ws := ws) hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hD
    rw [hD]; exact hAt i hi

private theorem siEntsOfWords_set_append {ws : List (BitVec 32)} {cnt : Nat} {e : StepImpEntModel}
    (hLen : 4 * cnt + 3 < ws.length)
    (h1 : e.entityId < 2 ^ 32) (h2 : e.kind < 2 ^ 32)
    (h3 : e.payloadOff < 2 ^ 32) (h4 : e.payloadLen < 2 ^ 32) :
    stepImpEntsOfWords (siSetEnt ws cnt e) (cnt + 1) = stepImpEntsOfWords ws cnt ++ [e] := by
  apply siEntsOfWords_ext (by simp [siEntsOfWords_length])
  intro i hi
  by_cases hEq : i = cnt
  · subst hEq; simp [siEntAt_setEnt_eq hLen h1 h2 h3 h4, siEntsOfWords_length]
  · have hLt : i < cnt := by omega
    rw [siEntAt_setEnt_ne (by omega)]
    rw [List.getElem_append_left (by rw [siEntsOfWords_length]; exact hLt)]
    have hD := siEntsOfWords_getD (ws := ws) hLt
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [siEntsOfWords_length]; exact hLt),
      Option.getD_some] at hD
    exact hD.symm

private theorem siEntsOfWords_set_split {ws ws0 : List (BitVec 32)} {cnt lo : Nat}
    {e : StepImpEntModel}
    (hLo : lo ≤ cnt) (hLen : 4 * cnt + 3 < ws.length)
    (h1 : e.entityId < 2 ^ 32) (h2 : e.kind < 2 ^ 32)
    (h3 : e.payloadOff < 2 ^ 32) (h4 : e.payloadLen < 2 ^ 32)
    (hPre : ∀ j, j < lo → siEntAt ws j = siEntAt ws0 j)
    (hSuf : ∀ j, lo < j → j ≤ cnt → siEntAt ws j = siEntAt ws0 (j - 1)) :
    stepImpEntsOfWords (siSetEnt ws lo e) (cnt + 1) =
      (stepImpEntsOfWords ws0 cnt).take lo ++ [e] ++ (stepImpEntsOfWords ws0 cnt).drop lo := by
  have hTlen : ((stepImpEntsOfWords ws0 cnt).take lo).length = lo := by
    rw [List.length_take, siEntsOfWords_length]; omega
  apply siEntsOfWords_ext (by simp [siEntsOfWords_length, hTlen]; omega)
  intro i hi
  by_cases hLt : i < lo
  · rw [siEntAt_setEnt_ne (by omega), hPre i hLt]
    rw [List.getElem_append_left (by simp [hTlen]; omega),
      List.getElem_append_left (by rw [hTlen]; exact hLt), List.getElem_take]
    have hD := siEntsOfWords_getD (ws := ws0) (by omega : i < cnt)
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [siEntsOfWords_length]; omega), Option.getD_some] at hD
    exact hD.symm
  · by_cases hEq : i = lo
    · subst hEq
      rw [siEntAt_setEnt_eq (by omega) h1 h2 h3 h4]
      rw [List.getElem_append_left (by simp [hTlen]),
        List.getElem_append_right (by rw [hTlen]; exact Nat.le_refl _)]
      simp [hTlen]
    · have hGt : lo < i := by omega
      rw [siEntAt_setEnt_ne (by omega), hSuf i hGt (by omega)]
      rw [List.getElem_append_right (by simp [hTlen]; omega), List.getElem_drop]
      have hIdx : lo + (i - (lo + 1)) = i - 1 := by omega
      have hD := siEntsOfWords_getD (ws := ws0) (by omega : i - 1 < cnt)
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [siEntsOfWords_length]; omega), Option.getD_some] at hD
      simp only [List.length_append, hTlen, List.length_singleton]
      rw [← hD]; congr 1; omega

private theorem siInsertSorted_append {xs : List StepImpEntModel} {e : StepImpEntModel}
    (hAll : ∀ i (hi : i < xs.length), (xs[i]'hi).entityId < e.entityId) :
    stepImpInsertSorted xs e = some (xs ++ [e]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold stepImpInsertSorted
    have hx : x.entityId < e.entityId := hAll 0 (by simp)
    have hNe : (x.entityId == e.entityId) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte, hx]
    rw [ih (fun i hi => hAll (i + 1) (by simp; omega))]; rfl

private theorem siInsertSorted_split {xs : List StepImpEntModel} {e : StepImpEntModel} {lo : Nat}
    (hLo : lo ≤ xs.length)
    (hLt : ∀ i (hi : i < lo), (xs[i]'(by omega)).entityId < e.entityId)
    (hGt : ∀ i (_ : lo ≤ i) (hi2 : i < xs.length), e.entityId < (xs[i]'hi2).entityId) :
    stepImpInsertSorted xs e = some (xs.take lo ++ [e] ++ xs.drop lo) := by
  induction xs generalizing lo with
  | nil =>
    have h0 : lo = 0 := by simpa using hLo
    subst h0; rfl
  | cons x xs ih =>
    cases lo with
    | zero =>
      unfold stepImpInsertSorted
      have hx : e.entityId < x.entityId := hGt 0 (Nat.le_refl 0) (by simp)
      have hNe : (x.entityId == e.entityId) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hNotLt : ¬ (x.entityId < e.entityId) := by omega
      simp [hNe, hNotLt]
    | succ lo' =>
      unfold stepImpInsertSorted
      have hx : x.entityId < e.entityId := hLt 0 (by omega)
      have hNe : (x.entityId == e.entityId) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, hx]
      rw [ih (by simp at hLo; omega)
        (fun i hi => hLt (i + 1) (by omega))
        (fun i hi hi2 => hGt (i + 1) (by omega) (by simp; omega))]
      simp

private theorem siInsertSorted_dup_none {xs : List StepImpEntModel} {e : StepImpEntModel}
    (hSort : StepImpEntSorted xs)
    {mid : Nat} (hMid : mid < xs.length) (hEq : (xs[mid]'hMid).entityId = e.entityId) :
    stepImpInsertSorted xs e = none := by
  induction xs generalizing mid with
  | nil => simp at hMid
  | cons x xs ih =>
    unfold stepImpInsertSorted
    cases mid with
    | zero => dsimp only [List.getElem_cons_zero] at hEq; simp [hEq]
    | succ mid' =>
      dsimp only [List.getElem_cons_succ] at hEq
      have hLt0 : x.entityId < (xs[mid']'(by simp at hMid; omega)).entityId := by
        have hS := hSort 0 (mid' + 1) (by omega) hMid
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hMid] using hS
      have hNe : (x.entityId == e.entityId) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hLt : x.entityId < e.entityId := by omega
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, hLt]
      have hSort' : StepImpEntSorted xs := fun i j hij hj => by
        have hS := hSort (i + 1) (j + 1) (by omega) (by simp; omega)
        simpa [List.getD_eq_getElem?_getD] using hS
      rw [ih hSort' (mid := mid') (by simp at hMid; omega) hEq]; rfl

private theorem siEntAddr0 {entsPtr idxBv : BitVec 64}
    (hBound : idxBv.toNat ≤ stepImpMaxEnts) :
    entsPtr + idxBv * 16 = entsPtr + BitVec.ofNat 64 (4 * (4 * idxBv.toNat)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, si_bv64_ofNat_toNat (by unfold stepImpMaxEnts at hBound; omega)]
  change (idxBv.toNat * 16) % 2 ^ 64 = 4 * (4 * idxBv.toNat)
  rw [Nat.mod_eq_of_lt (by unfold stepImpMaxEnts at hBound; omega)]; omega

private theorem siEntAddrK {entsPtr idxBv : BitVec 64} {k : Nat}
    (hBound : idxBv.toNat ≤ stepImpMaxEnts) (hk : k < 4) :
    entsPtr + idxBv * 16 + BitVec.ofNat 64 (4 * k) =
      entsPtr + BitVec.ofNat 64 (4 * (4 * idxBv.toNat + k)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul,
    si_bv64_ofNat_toNat (by omega),
    si_bv64_ofNat_toNat (by unfold stepImpMaxEnts at hBound; omega)]
  change (idxBv.toNat * 16 % 2 ^ 64 + 4 * k) % 2 ^ 64 = 4 * (4 * idxBv.toNat + k)
  rw [Nat.mod_eq_of_lt (by unfold stepImpMaxEnts at hBound; omega),
    Nat.mod_eq_of_lt (by unfold stepImpMaxEnts at hBound; omega)]; omega

private theorem si_buf_of_sep3 {P1 P2 R : Mem 64 → Prop} {bufPtr : BitVec 64}
    {raw : List UInt8} {m : Mem 64}
    (hm : (P1 ⋆ P2 ⋆ R) m) (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR) :
    StepImpBufAt bufPtr raw m := by
  rw [sep_comm] at hm
  obtain ⟨mR, hmR, hEq⟩ := sep_extract_eq2 hm
  have hb := hRo mR hmR
  exact ⟨hb.1, fun i hi => loadVal_frame hEq (hb.2 i hi)⟩

private theorem si_u64Val_bounds {raw : List UInt8} {st en : Nat}
    (hEnd : stepImpU64End raw st = some en) :
    st < en ∧ en ≤ raw.length ∧ en - st ≤ 18 ∧
    (∀ j, st ≤ j → j < en → 48 ≤ stepImpByteAt raw j ∧ stepImpByteAt raw j ≤ 57) := by
  have aux : ∀ fuel pos, st ≤ pos → pos - st + fuel = 19 →
      (∀ j, st ≤ j → j < pos → 48 ≤ stepImpByteAt raw j ∧ stepImpByteAt raw j ≤ 57) →
      stepImpU64EndFuel raw st fuel pos = some en →
      st < en ∧ en ≤ raw.length ∧ en - st ≤ 18 ∧
      (∀ j, st ≤ j → j < en → 48 ≤ stepImpByteAt raw j ∧ stepImpByteAt raw j ≤ 57) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ h; cases h
    | succ f ih =>
      intro pos hGe hSum hDigs h; unfold stepImpU64EndFuel at h
      split at h
      · rename_i hC
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
        split at h
        · cases h
        · exact ih (pos + 1) (by omega) (by omega)
            (fun j hj1 hj2 => by
              by_cases hEq : j = pos
              · subst hEq; exact ⟨hC.1.2, hC.2⟩
              · exact hDigs j hj1 (by omega)) h
      · split at h
        · cases h
        · rename_i hNe
          injection h with hEq; subst hEq
          have hNeN : pos ≠ st := by intro heq; exact hNe (by simp [heq])
          refine ⟨by omega, ?_, by omega, hDigs⟩
          have hD := (hDigs (pos - 1) (by omega) (by omega)).1
          by_cases hLt : pos ≤ raw.length
          · exact hLt
          · exfalso; unfold stepImpByteAt at hD
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hD
            simp at hD
  exact aux 19 st (Nat.le_refl _) (by omega) (fun _ h1 h2 => by omega) hEnd

private theorem si_u64Val_lt64 {raw : List UInt8} {st en : Nat}
    (hEnd : stepImpU64End raw st = some en) :
    stepImpU64Val raw st en < 2 ^ 64 := by
  have hb := si_u64Val_bounds hEnd
  have aux : ∀ n i acc, i + n = en → st ≤ i → acc < 10 ^ (i - st) →
      stepImpU64ValAux raw n i acc < 10 ^ (en - st) := by
    intro n; induction n with
    | zero =>
      intro i acc h1 _ hAcc
      have hEq : i = en := by omega
      subst hEq; exact hAcc
    | succ n' ih =>
      intro i acc h1 h2 hAcc; unfold stepImpU64ValAux
      have hDig := hb.2.2.2 i (by omega) (by omega)
      have hNext : acc * 10 + (stepImpByteAt raw i - 48) < 10 ^ (i + 1 - st) := by
        have hPow : 10 ^ (i + 1 - st) = 10 ^ (i - st) * 10 := by
          rw [show i + 1 - st = (i - st) + 1 by omega, Nat.pow_succ]
        omega
      exact ih (i + 1) _ (by omega) (by omega) hNext
  have h1 : stepImpU64Val raw st en < 10 ^ (en - st) :=
    aux (en - st) st 0 (by omega) (Nat.le_refl _) (by simp)
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.pow_le_pow_right (by decide) hb.2.2.1) (by decide))

private theorem skipWs_bounds_i {raw : List UInt8} {pos q : Nat}
    (hLe : pos ≤ raw.length) (h : stepImpSkipWs raw pos = some q) :
    pos ≤ q ∧ q ≤ raw.length := by
  have aux : ∀ fuel p, p ≤ raw.length → stepImpSkipWsFuel raw fuel p = some q →
      p ≤ q ∧ q ≤ raw.length := by
    intro fuel; induction fuel with
    | zero => intro p _ hE; simp [stepImpSkipWsFuel] at hE; omega
    | succ f ih =>
      intro p hP hE; unfold stepImpSkipWsFuel at hE; dsimp only at hE
      split at hE
      · split at hE
        · have hR := ih (p + 1) (by omega) hE; omega
        · split at hE
          · cases hC : stepImpSkipCmtFuel raw (raw.length - (p + 2)) (p + 2) with
            | none => rw [hC] at hE; cases hE
            | some pc' =>
              rw [hC] at hE; dsimp only at hE
              have hCmt : ∀ cf pc, stepImpSkipCmtFuel raw cf pc = some pc' →
                  pc + 2 ≤ pc' ∧ pc' ≤ raw.length := by
                intro cf; induction cf with
                | zero => intro _ hc; cases hc
                | succ cf' ihc =>
                  intro pc hc; unfold stepImpSkipCmtFuel at hc
                  split at hc
                  · split at hc
                    · injection hc with hEq; omega
                    · have := ihc (pc + 1) hc; omega
                  · cases hc
              have h1 := hCmt _ _ hC; have h2 := ih pc' h1.2 hE; omega
          · injection hE with hEq; omega
      · injection hE with hEq; omega
  exact aux (raw.length - pos) pos hLe h

private theorem matchChunk_bounds_i {raw : List UInt8} {pos pk n q : Nat}
    (h : stepImpMatchChunk raw pos pk n = some q) :
    q = pos + n ∧ q ≤ raw.length := by
  unfold stepImpMatchChunk at h
  split at h
  · injection h with hEq; rename_i hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC; omega
  · cases h

private theorem kwEnd_bounds_i {raw : List UInt8} {pos q : Nat}
    (h : stepImpKwEnd raw pos = some q) : pos < q ∧ q ≤ raw.length := by
  unfold stepImpKwEnd at h; dsimp only at h
  split at h
  · split at h
    · injection h with hEq
      have aux : ∀ f p, p ≤ raw.length → p ≤ stepImpKwEndFuel raw f p ∧
          stepImpKwEndFuel raw f p ≤ raw.length := by
        intro f; induction f with
        | zero => intro p hp; exact ⟨Nat.le_refl _, hp⟩
        | succ f' ih =>
          intro p hp; unfold stepImpKwEndFuel; dsimp only
          split
          · split
            · have := ih (p + 1) (by omega); omega
            · exact ⟨Nat.le_refl _, hp⟩
          · exact ⟨Nat.le_refl _, hp⟩
      have := aux (raw.length - (pos + 1)) (pos + 1) (by omega); omega
    · cases h
  · cases h

private theorem checkFraming_bounds_i {raw : List UInt8} {p : Nat}
    (h : stepImpCheckFraming raw = some p) : p ≤ raw.length := by
  unfold stepImpCheckFraming at h
  cases h0 : stepImpSkipWs raw 0 with
  | none => simp [h0] at h
  | some p0 =>
    simp only [h0, bind, Option.bind] at h
    cases h1 : stepImpMatchChunk raw p0 0x303330312D4F5349 8 with
    | none => simp [h1] at h
    | some p1 =>
      simp only [h1] at h
      cases h2 : stepImpMatchChunk raw p1 0x0000003B31322D33 5 with
      | none => simp [h2] at h
      | some p2 =>
        simp only [h2] at h
        cases h3 : stepImpSkipWs raw p2 with
        | none => simp [h3] at h
        | some p3 =>
          simp only [h3] at h
          cases h4 : stepImpMatchChunk raw p3 0x003B524544414548 7 with
          | none => simp [h4] at h
          | some p4 =>
            simp only [h4] at h
            cases h5 : stepImpHdrLoopFuel raw (raw.length - p4 + 1) p4 with
            | none => simp [h5] at h
            | some p5 =>
              simp only [h5] at h
              cases h6 : stepImpSkipWs raw p5 with
              | none => simp [h6] at h
              | some p6 =>
                simp only [h6] at h
                exact (matchChunk_bounds_i h).2

private theorem classifyKw_lt32 (raw : List UInt8) (st kl : Nat) :
    stepImpClassifyKw raw st kl < 2 ^ 32 := by
  unfold stepImpClassifyKw; dsimp only; split
  · unfold stepImpClassifyGeomKw; dsimp only; repeat (split <;> try decide)
  · repeat (split <;> try decide)

private theorem classifyComplex_lt32 (raw : List UInt8) (st en : Nat) :
    stepImpClassifyComplex raw st en < 2 ^ 32 := by
  have aux : ∀ lim fuel pos k, k < 2 ^ 32 →
      stepImpClassifyComplexFuel raw lim fuel pos k < 2 ^ 32 := by
    intro lim fuel; induction fuel with
    | zero => intro _ _ hk; exact hk
    | succ f ih =>
      intro pos k hk; unfold stepImpClassifyComplexFuel; dsimp only
      split
      · cases hW : stepImpSkipWs raw pos with
        | none => exact hk
        | some p =>
          dsimp only; split
          · exact hk
          · cases hKw : stepImpKwEnd raw p with
            | none => dsimp only; decide
            | some kwEn =>
              dsimp only; split
              · decide
              · cases hW2 : stepImpSkipWs raw kwEn with
                | none => dsimp only; decide
                | some ap =>
                  dsimp only; split
                  · decide
                  · cases hP : stepImpSkipParens raw ap with
                    | none => dsimp only; decide
                    | some apEn =>
                      dsimp only; split
                      · decide
                      · apply ih
                        split
                        · exact classifyKw_lt32 raw p (kwEn - p)
                        · split
                          · split
                            · decide
                            · exact hk
                          · split
                            · split
                              · decide
                              · exact hk
                            · exact hk
      · exact hk
  exact aux (en - 1) (en - st) (st + 1) stepImpKOther (by decide)

private theorem siIndexLoopFuel_add {raw : List UInt8} {cap : Nat} :
    ∀ fuel extra pos acc, pos ≤ raw.length → raw.length - pos + 1 ≤ fuel →
      stepImpIndexLoopFuel raw cap (fuel + extra) pos acc =
        stepImpIndexLoopFuel raw cap fuel pos acc
  | 0, _, _, _, _, h => by omega
  | fuel + 1, extra, pos, acc, hPosLe, h =>
    by
    rw [Nat.succ_add]
    conv => lhs; unfold stepImpIndexLoopFuel
    conv => rhs; unfold stepImpIndexLoopFuel
    cases hW : stepImpSkipWs raw pos with
    | none => rfl
    | some p =>
      dsimp only; split
      · rfl
      · split
        · cases hId : stepImpU64End raw (p + 1) with
          | none => rfl
          | some idEn =>
            dsimp only; split
            · rfl
            · cases hEq : (do
                let p1 ← stepImpSkipWs raw idEn
                let p2 ← stepImpMatchChunk raw p1 61 1
                stepImpSkipWs raw p2) with
              | none => rfl
              | some pBody =>
                dsimp only; split
                · rfl
                · have hRecStep : ∀ (pBody' : Nat), pBody' = pBody → pBody' ≤ raw.length →
                      (match (if stepImpByteAt raw pBody' == 40 then
                          match stepImpSkipParens raw pBody' with
                          | none => none
                          | some pEn =>
                            let k := stepImpClassifyComplex raw pBody' pEn
                            if k == stepImpKNone then none else some (k, pBody', pEn)
                        else
                          match stepImpKwEnd raw pBody' with
                          | none => none
                          | some kwEn =>
                            let k := stepImpClassifyKw raw pBody' (kwEn - pBody')
                            match stepImpSkipWs raw kwEn with
                            | none => none
                            | some pOff =>
                              match stepImpSkipParens raw pOff with
                              | none => none
                              | some pEn => some (k, pOff, pEn)) with
                      | none => StepImpRes.errSyntax
                      | some (k, pOff, pEn) =>
                        match (do let p3 ← stepImpSkipWs raw pEn; stepImpMatchChunk raw p3 59 1)
                          with
                        | none => StepImpRes.errSyntax
                        | some pNext =>
                          if acc.length ≥ cap then StepImpRes.errCap
                          else
                            match stepImpInsertSorted acc
                              { entityId := stepImpU64Val raw (p + 1) idEn, kind := k,
                                payloadOff := pOff, payloadLen := pEn - pOff } with
                            | none => StepImpRes.errSyntax
                            | some acc' => stepImpIndexLoopFuel raw cap (fuel + extra) pNext acc') =
                      (match (if stepImpByteAt raw pBody' == 40 then
                          match stepImpSkipParens raw pBody' with
                          | none => none
                          | some pEn =>
                            let k := stepImpClassifyComplex raw pBody' pEn
                            if k == stepImpKNone then none else some (k, pBody', pEn)
                        else
                          match stepImpKwEnd raw pBody' with
                          | none => none
                          | some kwEn =>
                            let k := stepImpClassifyKw raw pBody' (kwEn - pBody')
                            match stepImpSkipWs raw kwEn with
                            | none => none
                            | some pOff =>
                              match stepImpSkipParens raw pOff with
                              | none => none
                              | some pEn => some (k, pOff, pEn)) with
                      | none => StepImpRes.errSyntax
                      | some (k, pOff, pEn) =>
                        match (do let p3 ← stepImpSkipWs raw pEn; stepImpMatchChunk raw p3 59 1)
                          with
                        | none => StepImpRes.errSyntax
                        | some pNext =>
                          if acc.length ≥ cap then StepImpRes.errCap
                          else
                            match stepImpInsertSorted acc
                              { entityId := stepImpU64Val raw (p + 1) idEn, kind := k,
                                payloadOff := pOff, payloadLen := pEn - pOff } with
                            | none => StepImpRes.errSyntax
                            | some acc' => stepImpIndexLoopFuel raw cap fuel pNext acc') := by
                    intro pBody' hEqPB hPB'
                    have hTail : ∀ k pOff pEn, pBody < pEn → pEn ≤ raw.length →
                        (match (do let p3 ← stepImpSkipWs raw pEn; stepImpMatchChunk raw p3 59 1)
                          with
                        | none => StepImpRes.errSyntax
                        | some pNext =>
                          if acc.length ≥ cap then StepImpRes.errCap
                          else
                            match stepImpInsertSorted acc
                              { entityId := stepImpU64Val raw (p + 1) idEn, kind := k,
                                payloadOff := pOff, payloadLen := pEn - pOff } with
                            | none => StepImpRes.errSyntax
                            | some acc' => stepImpIndexLoopFuel raw cap (fuel + extra) pNext acc') =
                        (match (do let p3 ← stepImpSkipWs raw pEn; stepImpMatchChunk raw p3 59 1)
                          with
                        | none => StepImpRes.errSyntax
                        | some pNext =>
                          if acc.length ≥ cap then StepImpRes.errCap
                          else
                            match stepImpInsertSorted acc
                              { entityId := stepImpU64Val raw (p + 1) idEn, kind := k,
                                payloadOff := pOff, payloadLen := pEn - pOff } with
                            | none => StepImpRes.errSyntax
                            | some acc' => stepImpIndexLoopFuel raw cap fuel pNext acc') := by
                      intro k pOff pEn hPenGt hPenLe
                      cases hSm : (do let p3 ← stepImpSkipWs raw pEn; stepImpMatchChunk raw p3 59 1)
                        with
                      | none => rfl
                      | some pNext =>
                        dsimp only; split
                        · rfl
                        · cases hIns : stepImpInsertSorted acc
                              { entityId := stepImpU64Val raw (p + 1) idEn, kind := k,
                                payloadOff := pOff, payloadLen := pEn - pOff } with
                          | none => rfl
                          | some acc' =>
                            dsimp only
                            have h1 := skipWs_bounds_i hPosLe hW
                            have h2 := si_u64Val_bounds hId
                            have hNextB : pos < pNext ∧ pNext ≤ raw.length := by
                              cases hS1 : stepImpSkipWs raw idEn with
                              | none => simp [hS1] at hEq
                              | some p1 =>
                                cases hM1 : stepImpMatchChunk raw p1 61 1 with
                                | none => simp [hS1, hM1] at hEq
                                | some p2 =>
                                  simp only [hS1, hM1, bind, Option.bind] at hEq
                                  have ha := skipWs_bounds_i h2.2.1 hS1
                                  have hb := matchChunk_bounds_i hM1
                                  have hc := skipWs_bounds_i hb.2 hEq
                                  cases hS3 : stepImpSkipWs raw pEn with
                                  | none => simp [hS3] at hSm
                                  | some p3 =>
                                    simp only [hS3, bind, Option.bind] at hSm
                                    have h3b := skipWs_bounds_i hPenLe hS3
                                    have h4b := matchChunk_bounds_i hSm
                                    omega
                            exact siIndexLoopFuel_add fuel extra pNext acc' hNextB.2 (by omega)
                    by_cases hC40 : (stepImpByteAt raw pBody' == 40) = true
                    · simp only [hC40, ↓reduceIte]
                      cases hP : stepImpSkipParens raw pBody' with
                      | none => rfl
                      | some pEn =>
                        dsimp only
                        by_cases hK : (stepImpClassifyComplex raw pBody' pEn == stepImpKNone) = true
                        · simp only [hK, ↓reduceIte]
                        · simp only [Bool.eq_false_iff.mpr hK, Bool.false_eq_true, ↓reduceIte]
                          have hPb := stepImpSkipParens_bounds hP
                          exact hTail _ _ pEn (by omega) hPb.2
                    · simp only [Bool.eq_false_iff.mpr hC40, Bool.false_eq_true, ↓reduceIte]
                      cases hKw : stepImpKwEnd raw pBody' with
                      | none => rfl
                      | some kwEn =>
                        dsimp only
                        cases hSw : stepImpSkipWs raw kwEn with
                        | none => rfl
                        | some pOff =>
                          dsimp only
                          cases hP : stepImpSkipParens raw pOff with
                          | none => rfl
                          | some pEn =>
                            dsimp only
                            have hkb := kwEnd_bounds_i hKw
                            have hswb := skipWs_bounds_i hkb.2 hSw
                            have hPb := stepImpSkipParens_bounds hP
                            exact hTail _ pOff pEn (by omega) hPb.2
                  exact hRecStep pBody rfl (by omega)
        · rfl

/-! ## 2. Function 16a (`brep_stepimp_insert_ent_wp`) & Call Combinator -/

public theorem wp_call_stepimp_insert_ent {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aEnts aCnt aEid aKind aOffLen : Arg Val i64}
    {entsPtr cntBv eidBv kindBv offLenBv : BitVec 64}
    {ws : List (BitVec 32)} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_insert_ent" brepStepimpInsertEntSpec)
    (hWsL : ws.length = 4 * cap) (hCnt : cntBv.toNat < cap) (hCap : cap ≤ stepImpMaxEnts)
    (hEid : eidBv.toNat < 2 ^ 32) (hKind : kindBv.toNat < 2 ^ 32)
    (hSort : StepImpEntSorted (stepImpEntsOfWords ws cntBv.toNat))
    (hm : (array (t := i32) entsPtr ws ⋆ R) m)
    (h1 : aEnts.val = entsPtr := by rfl) (h2 : aCnt.val = cntBv := by rfl)
    (h3 : aEid.val = eidBv := by rfl) (h4 : aKind.val = kindBv := by rfl)
    (h5 : aOffLen.val = offLenBv := by rfl)
    (hkNone : stepImpInsertSorted (stepImpEntsOfWords ws cntBv.toNat)
      { entityId := eidBv.toNat, kind := kindBv.toNat,
        payloadOff := (offLenBv &&& 0xFFFFFFFF#64).toNat,
        payloadLen := (offLenBv >>> 32#64).toNat } = none →
      ∀ ws' m', ws'.length = 4 * cap → (array (t := i32) entsPtr ws' ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m')
    (hkSome : ∀ acc', stepImpInsertSorted (stepImpEntsOfWords ws cntBv.toNat)
      { entityId := eidBv.toNat, kind := kindBv.toNat,
        payloadOff := (offLenBv &&& 0xFFFFFFFF#64).toNat,
        payloadLen := (offLenBv >>> 32#64).toNat } = some acc' →
      ∀ ws' m', ws'.length = 4 * cap → stepImpEntsOfWords ws' (cntBv.toNat + 1) = acc' →
        (array (t := i32) entsPtr ws' ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_insert_ent"
      (aEnts, aCnt, aEid, aKind, aOffLen, PUnit.unit) k) m := by
  cases hR : stepImpInsertSorted (stepImpEntsOfWords ws cntBv.toNat)
      { entityId := eidBv.toNat, kind := kindBv.toNat,
        payloadOff := (offLenBv &&& 0xFFFFFFFF#64).toNat,
        payloadLen := (offLenBv >>> 32#64).toNat } with
  | none =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧
        ∃ ws', ws'.length = 4 * cap ∧ (array (t := i32) entsPtr ws' ⋆ R) m', X, ?_,
      fun (r, _) m' ⟨hr, ws', hL,
        hm'⟩ => by dsimp only at hr; rw [hr]; exact hkNone hR ws' m' hL hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpInsertEntSpec, vals]; rw [h1, h2, h3, h4, h5]
    refine ⟨ws, cap, R, hWsL, hCnt, hCap, hEid, hKind, hSort, hm, ?_⟩
    rw [hR]; exact fun ws' m' hL hm' => ⟨rfl, ws', hL, hm'⟩
  | some acc' =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧
        ∃ ws', ws'.length = 4 * cap ∧ stepImpEntsOfWords ws' (cntBv.toNat + 1) = acc' ∧
          (array (t := i32) entsPtr ws' ⋆ R) m', X, ?_,
      fun (r, _) m' ⟨hr, ws', hL, hE, hm'⟩ => by
        dsimp only at hr; rw [hr]; exact hkSome acc' hR ws' m' hL hE hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpInsertEntSpec, vals]; rw [h1, h2, h3, h4, h5]
    refine ⟨ws, cap, R, hWsL, hCnt, hCap, hEid, hKind, hSort, hm, ?_⟩
    rw [hR]; exact fun ws' m' hL hE hm' => ⟨rfl, ws', hL, hE, hm'⟩

private theorem wp_store_ent4_arr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {entsPtr idxBv : BitVec 64} {ws : List (BitVec 32)} {e : StepImpEntModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    {v0 v1 v2 v3 : Arg Val i32}
    (hBound : idxBv.toNat ≤ stepImpMaxEnts)
    (hLen : 4 * idxBv.toNat + 3 < ws.length)
    (h0 : v0.val = BitVec.ofNat 32 e.entityId)
    (h1 : v1.val = BitVec.ofNat 32 e.kind)
    (h2 : v2.val = BitVec.ofNat 32 e.payloadOff)
    (h3 : v3.val = BitVec.ofNat 32 e.payloadLen)
    (hm : (array (t := i32) entsPtr ws ⋆ R) m)
    (hk : ∀ m', (array (t := i32) entsPtr (siSetEnt ws idxBv.toNat e) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) v0 (Arg.var (entsPtr + idxBv * 16))
      (Expr.store (t := i32) v1 (Arg.var (entsPtr + idxBv * 16 + 4))
        (Expr.store (t := i32) v2 (Arg.var (entsPtr + idxBv * 16 + 8))
          (Expr.store (t := i32) v3 (Arg.var (entsPtr + idxBv * 16 + 12)) k)))) m := by
  apply LeanQbe.T.wp_store_array (t := i32) (i := 4 * idxBv.toNat) (by decide)
    (siEntAddr0 hBound) (by omega) hm
  intro m1 hm1
  apply LeanQbe.T.wp_store_array (t := i32) (i := 4 * idxBv.toNat + 1) (by decide)
    (siEntAddrK hBound (k := 1) (by decide)) (by simp; omega) hm1
  intro m2 hm2
  apply LeanQbe.T.wp_store_array (t := i32) (i := 4 * idxBv.toNat + 2) (by decide)
    (siEntAddrK hBound (k := 2) (by decide)) (by simp; omega) hm2
  intro m3 hm3
  apply LeanQbe.T.wp_store_array (t := i32) (i := 4 * idxBv.toNat + 3) (by decide)
    (siEntAddrK hBound (k := 3) (by decide)) (by simp; omega) hm3
  intro m4 hm4
  rw [h0, h1, h2, h3] at hm4; exact hk m4 hm4

/-- 16a. `brep_stepimp_insert_ent_wp` -/
public theorem brep_stepimp_insert_ent_wp (Γ : Env) :
    ∀ xs m Q X, brepStepimpInsertEntSpec xs m Q X →
      Func.wp Γ brep_stepimp_insert_ent.body xs m Q X := by
  dsimp [brep_stepimp_insert_ent]
  rintro ⟨entsPtr, cntBv, eidBv, kindBv, offLenBv, ⟨⟩⟩ m Q X
    ⟨ws, cap, R, hWsL, hCntLt, hCap, hEid32, hKind32, hSort, hm, hPost⟩
  have hEntLt64 := si_maxEnts_lt
  let pOffBv := offLenBv &&& 0xFFFFFFFF#64
  let pLenBv := offLenBv >>> 32#64
  have hPoff32 : pOffBv.toNat < 2 ^ 32 := by
    dsimp only [pOffBv]; rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hPlen32 : pLenBv.toNat < 2 ^ 32 := by
    dsimp only [pLenBv]
    have hSh : (offLenBv >>> 32#64).toNat = offLenBv.toNat / 2 ^ 32 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := offLenBv.isLt; omega
  let ent : StepImpEntModel :=
    { entityId := eidBv.toNat, kind := kindBv.toNat,
      payloadOff := pOffBv.toNat, payloadLen := pLenBv.toNat }
  unfold Func.wp brep_stepimp_insert_ent_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [])
        (P := fun () ml => ml = m ∧
          (cntBv.toNat = 0 ∨ (siEntAt ws (cntBv.toNat - 1)).entityId < eidBv.toNat))
      · rintro _ ⟨⟩ ml ⟨hml, hFast⟩; rw [hml]
        sym =>
          fsteps_nogrp
          ftactic =>
            have hIns : stepImpInsertSorted (stepImpEntsOfWords ws cntBv.toNat) ent =
                some (stepImpEntsOfWords (siSetEnt ws cntBv.toNat ent) (cntBv.toNat + 1)) := by
              rw [siEntsOfWords_set_append (by omega) hEid32 hKind32 hPoff32 hPlen32]
              rcases hFast with hC0 | hLastLt
              · exact siInsertSorted_append fun i hi => by
                  rw [siEntsOfWords_length, hC0] at hi; omega
              · refine siInsertSorted_append (fun i hi => ?_)
                rw [siEntsOfWords_length] at hi
                have hD := siEntsOfWords_getD (ws := ws) hi
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by rw [siEntsOfWords_length]; exact hi),
                  Option.getD_some] at hD
                rw [hD]
                by_cases hEq : i = cntBv.toNat - 1
                · subst hEq; exact hLastLt
                · have hS :=
                    hSort i (cntBv.toNat - 1) (by omega) (by rw [siEntsOfWords_length]; omega)
                  rw [siEntsOfWords_getD hi, siEntsOfWords_getD (by omega)] at hS
                  dsimp only [ent]; omega
            dsimp only at hPost; rw [hIns] at hPost
            refine hPost (siSetEnt ws cntBv.toNat ent) _ (by rw [siSetEnt_length, hWsL]) rfl ?_
            have hI0 : (cntBv * 16#64).toNat / 4 = 4 * cntBv.toNat := by
              unfold stepImpMaxEnts at hCap; c0_grind
            have hI1 : ((cntBv * 16#64).toNat + 4) / 4 = 4 * cntBv.toNat + 1 := by
              unfold stepImpMaxEnts at hCap; c0_grind
            have hI2 : ((cntBv * 16#64).toNat + 8) / 4 = 4 * cntBv.toNat + 2 := by
              unfold stepImpMaxEnts at hCap; c0_grind
            have hI3 : ((cntBv * 16#64).toNat + 12) / 4 = 4 * cntBv.toNat + 3 := by
              unfold stepImpMaxEnts at hCap; c0_grind
            simp only [siSetEnt, ent, ← si_bv64_to32_eq hEid32, ← si_bv64_to32_eq hKind32,
              ← si_bv64_to32_eq hPoff32, ← si_bv64_to32_eq hPlen32, pOffBv, pLenBv]
            subst_vars
            have h32 : (32#64 : BitVec 64) = 32 := rfl
            rw [← hI3, ← hI2, ← hI1, ← hI0, h32]
            exact by assumption
      · intro Jf hJf
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, Or.inl (by c0_grind)⟩
          · ftactic =>
            have hCpos : cntBv.toNat > 0 := by c0_grind
            have hLastNat : (BitVec.setWidth 64 (ws[4 * (cntBv.toNat - 1)]'(by omega))).toNat =
                (siEntAt ws (cntBv.toNat - 1)).entityId := by
              rw [si_bv32_zext64_toNat]; unfold siEntAt
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            have hIdxL : ((cntBv - 1#64) * 16#64).toNat / 4 = 4 * (cntBv.toNat - 1) := by
              unfold stepImpMaxEnts at hCap; c0_grind
            refine ⟨rfl, Or.inr ?_⟩
            have hLt : (BitVec.setWidth 64 (ws[4 * (cntBv.toNat -
              1)]'(by omega))).toNat < eidBv.toNat := by
              have h1 : (BitVec.setWidth 64 (ws[((cntBv -
                1#64) * 16#64).toNat / 4]'(by omega))).toNat < eidBv.toNat := by c0_grind
              simpa only [hIdxL] using h1
            rwa [hLastNat] at hLt
          · ftactic =>
            have hCpos : cntBv.toNat > 0 := by c0_grind
            -- Binary search insertion slot `lo`, then shift-right, then write `ents[lo]`
            floop_inv
              (inv := fun (lo, hi, ()) mlB =>
                mlB = m ∧ lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ cntBv.toNat ∧
                (∀ i, i < lo.toNat → (siEntAt ws i).entityId < eidBv.toNat) ∧
                (∀ i, hi.toNat ≤ i → i < cntBv.toNat → eidBv.toNat < (siEntAt ws i).entityId))
              (μ := fun (lo, hi, ()) => hi.toNat - lo.toNat)
            · fjump
              exact ⟨rfl, by simp, Nat.le_refl _, fun _ h => by simp at h, fun _ h1 h2 => by omega⟩
            · rename_i hMB hLoLe hHiLe hLoInv hHiInv
              sym =>
                fsteps
                · ftactic =>
                  have hLt : lo.toNat < hi.toNat := by c0_grind
                  have hDiff : (hi - lo).toNat = hi.toNat - lo.toNat := by c0_grind
                  have hHalf : ((hi - lo) >>> 1).toNat = (hi.toNat - lo.toNat) / 2 := by
                    rw [BitVec.toNat_ushiftRight, hDiff]; rfl
                  have hMidIdx : (lo.toNat +
                    ((hi - lo) >>> 1).toNat) % 2 ^ 64 * (16 % 2 ^ 64) % 2 ^ 64 / 4 =
                      4 * (lo.toNat + (hi.toNat - lo.toNat) / 2) := by
                    rw [hHalf]; unfold stepImpMaxEnts at hCap; omega
                  have hMidIdNat : (BitVec.setWidth 64
                      (ws[4 * (lo.toNat + (hi.toNat - lo.toNat) / 2)]'(by omega))).toNat =
                      (siEntAt ws (lo.toNat + (hi.toNat - lo.toNat) / 2)).entityId := by
                    rw [si_bv32_zext64_toNat]; unfold siEntAt
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                      Option.getD_some]
                  have hDup : (siEntAt ws (lo.toNat + (hi.toNat - lo.toNat) / 2)).entityId =
                    eidBv.toNat := by
                    rw [← hMidIdNat]
                    have hEq := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = eidBv)
                    simpa only [hMidIdx] using hEq
                  have hMidLtC : lo.toNat + (hi.toNat - lo.toNat) / 2 < cntBv.toNat := by omega
                  have hNone : stepImpInsertSorted (stepImpEntsOfWords ws cntBv.toNat) ent =
                    none := by
                    refine siInsertSorted_dup_none hSort
                      (mid := lo.toNat + (hi.toNat - lo.toNat) / 2)
                      (by rw [siEntsOfWords_length]; exact hMidLtC) ?_
                    have hD := siEntsOfWords_getD (ws := ws)
                      (i := lo.toNat + (hi.toNat - lo.toNat) / 2) hMidLtC
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by rw [siEntsOfWords_length]; exact hMidLtC),
                      Option.getD_some] at hD
                    rw [hD]; exact hDup
                  dsimp only at hPost; rw [hNone] at hPost; exact hPost ws m hWsL hm
                · ftactic =>
                  have hLt : lo.toNat < hi.toNat := by c0_grind
                  have hDiff : (hi - lo).toNat = hi.toNat - lo.toNat := by c0_grind
                  have hHalf : ((hi - lo) >>> 1).toNat = (hi.toNat - lo.toNat) / 2 := by
                    rw [BitVec.toNat_ushiftRight, hDiff]; rfl
                  have hMidNat : (lo + ((hi - lo) >>> 1)).toNat =
                      lo.toNat + (hi.toNat - lo.toNat) / 2 := by
                    rw [BitVec.toNat_add, hHalf, Nat.mod_eq_of_lt (by omega)]
                  have hMid1 := si_bv64_add1 (x := lo + ((hi - lo) >>> 1)) (by omega)
                  rw [hMid1, hMidNat]; omega
                · ftactic =>
                  have hLt : lo.toNat < hi.toNat := by c0_grind
                  have hDiff : (hi - lo).toNat = hi.toNat - lo.toNat := by c0_grind
                  have hHalf : ((hi - lo) >>> 1).toNat = (hi.toNat - lo.toNat) / 2 := by
                    rw [BitVec.toNat_ushiftRight, hDiff]; rfl
                  have hMidNat : (lo + ((hi - lo) >>> 1)).toNat =
                      lo.toNat + (hi.toNat - lo.toNat) / 2 := by
                    rw [BitVec.toNat_add, hHalf, Nat.mod_eq_of_lt (by omega)]
                  have hMidIdx : (lo.toNat +
                    ((hi - lo) >>> 1).toNat) % 2 ^ 64 * (16 % 2 ^ 64) % 2 ^ 64 / 4 =
                      4 * (lo.toNat + (hi.toNat - lo.toNat) / 2) := by
                    rw [hHalf]; unfold stepImpMaxEnts at hCap; omega
                  have hMidIdNat : (BitVec.setWidth 64
                      (ws[4 * (lo.toNat + (hi.toNat - lo.toNat) / 2)]'(by omega))).toNat =
                      (siEntAt ws (lo.toNat + (hi.toNat - lo.toNat) / 2)).entityId := by
                    rw [si_bv32_zext64_toNat]; unfold siEntAt
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                      Option.getD_some]
                  have hLtId : (siEntAt ws (lo.toNat +
                    (hi.toNat - lo.toNat) / 2)).entityId < eidBv.toNat := by
                    have h1 : (BitVec.setWidth 64 (ws[(lo.toNat +
                      ((hi - lo) >>> 1).toNat) % 2 ^ 64 * (16 % 2 ^ 64) % 2 ^ 64 /
                        4]'(by omega))).toNat < eidBv.toNat := by c0_grind
                    rw [← hMidIdNat]; simpa only [hMidIdx] using h1
                  have hMid1 := si_bv64_add1 (x := lo + ((hi - lo) >>> 1)) (by omega)
                  refine ⟨rfl, by rw [hMid1, hMidNat]; omega, hHiLe, ?_, hHiInv⟩
                  intro i hiL; rw [hMid1, hMidNat] at hiL
                  by_cases hEq : i = lo.toNat + (hi.toNat - lo.toNat) / 2
                  · subst hEq; exact hLtId
                  · have hS := hSort i (lo.toNat + (hi.toNat - lo.toNat) / 2)
                      (by omega) (by rw [siEntsOfWords_length]; omega)
                    rw [siEntsOfWords_getD (by omega), siEntsOfWords_getD (by omega)] at hS; omega
                · ftactic =>
                  have hLt : lo.toNat < hi.toNat := by c0_grind
                  have hDiff : (hi - lo).toNat = hi.toNat - lo.toNat := by c0_grind
                  have hHalf : ((hi - lo) >>> 1).toNat = (hi.toNat - lo.toNat) / 2 := by
                    rw [BitVec.toNat_ushiftRight, hDiff]; rfl
                  have hMidNat : (lo + ((hi - lo) >>> 1)).toNat =
                      lo.toNat + (hi.toNat - lo.toNat) / 2 := by
                    rw [BitVec.toNat_add, hHalf, Nat.mod_eq_of_lt (by omega)]
                  rw [hMidNat]; omega
                · ftactic =>
                  have hLt : lo.toNat < hi.toNat := by c0_grind
                  have hDiff : (hi - lo).toNat = hi.toNat - lo.toNat := by c0_grind
                  have hHalf : ((hi - lo) >>> 1).toNat = (hi.toNat - lo.toNat) / 2 := by
                    rw [BitVec.toNat_ushiftRight, hDiff]; rfl
                  have hMidNat : (lo + ((hi - lo) >>> 1)).toNat =
                      lo.toNat + (hi.toNat - lo.toNat) / 2 := by
                    rw [BitVec.toNat_add, hHalf, Nat.mod_eq_of_lt (by omega)]
                  have hMidIdx : (lo.toNat +
                    ((hi - lo) >>> 1).toNat) % 2 ^ 64 * (16 % 2 ^ 64) % 2 ^ 64 / 4 =
                      4 * (lo.toNat + (hi.toNat - lo.toNat) / 2) := by
                    rw [hHalf]; unfold stepImpMaxEnts at hCap; omega
                  have hMidIdNat : (BitVec.setWidth 64
                      (ws[4 * (lo.toNat + (hi.toNat - lo.toNat) / 2)]'(by omega))).toNat =
                      (siEntAt ws (lo.toNat + (hi.toNat - lo.toNat) / 2)).entityId := by
                    rw [si_bv32_zext64_toNat]; unfold siEntAt
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                      Option.getD_some]
                  have hNeId : (siEntAt ws (lo.toNat +
                    (hi.toNat - lo.toNat) / 2)).entityId ≠ eidBv.toNat := by
                    intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = eidBv)
                    apply BitVec.eq_of_toNat_eq
                    simpa only [hMidIdx, hMidIdNat] using h
                  have hGtId : eidBv.toNat < (siEntAt ws (lo.toNat +
                    (hi.toNat - lo.toNat) / 2)).entityId := by
                    have hGe : ¬ ((BitVec.setWidth 64 (ws[(lo.toNat +
                      ((hi - lo) >>> 1).toNat) % 2 ^ 64 * (16 % 2 ^ 64) % 2 ^ 64 /
                        4]'(by omega))).toNat < eidBv.toNat) := by c0_grind
                    simp only [hMidIdx, hMidIdNat] at hGe; omega
                  refine ⟨rfl, by rw [hMidNat]; omega, by rw [hMidNat]; omega, hLoInv, ?_⟩
                  intro i hiG hiC; rw [hMidNat] at hiG
                  by_cases hEq : i = lo.toNat + (hi.toNat - lo.toNat) / 2
                  · subst hEq; exact hGtId
                  · have hS := hSort (lo.toNat + (hi.toNat - lo.toNat) / 2) i
                      (by omega) (by rw [siEntsOfWords_length]; exact hiC)
                    rw [siEntsOfWords_getD (by omega), siEntsOfWords_getD hiC] at hS; omega
                · ftactic =>
                  have hLoEqHi : lo.toNat = hi.toNat := by c0_grind
                  floop_inv
                    (inv := fun (sh, ()) mlS =>
                      ∃ wsS : List (BitVec 32),
                        wsS.length = 4 * cap ∧ (array (t := i32) entsPtr wsS ⋆ R) mlS ∧
                        lo.toNat ≤ sh.toNat ∧ sh.toNat ≤ cntBv.toNat ∧
                        (∀ j, j < sh.toNat → siEntAt wsS j = siEntAt ws j) ∧
                        (∀ j, sh.toNat < j → j ≤ cntBv.toNat → siEntAt wsS j = siEntAt ws (j - 1)))
                    (μ := fun (sh, ()) => sh.toNat - lo.toNat)
                  · fjump
                    exact ⟨ws, hWsL, hm, by omega, Nat.le_refl _,
                      fun _ _ => rfl, fun _ h1 h2 => by omega⟩
                  · rename_i hMS wsS hWsSL hmlS hLoSh hShCnt hPreS hSufS
                    sym =>
                      fsteps
                      · ftactic =>
                        have hShGt : lo.toNat < sh.toNat := by c0_grind
                        have hShm1 : (sh - 1).toNat = sh.toNat - 1 := by c0_grind
                        rw [hShm1]; omega
                      · ftactic =>
                        have hShGt : lo.toNat < sh.toNat := by c0_grind
                        have hShm1 : (sh - 1).toNat = sh.toNat - 1 := by c0_grind
                        have hCp := siEntAt_copy (ws := wsS) (dst := sh.toNat)
                          (src := sh.toNat - 1) (by omega) (by omega)
                        have hD0 : (sh * 16#64).toNat / 4 = 4 * sh.toNat := by
                          unfold stepImpMaxEnts at hCap; c0_grind
                        have hD1 : ((sh * 16#64).toNat + 4) / 4 = 4 * sh.toNat + 1 := by
                          unfold stepImpMaxEnts at hCap; c0_grind
                        have hD2 : ((sh * 16#64).toNat + 8) / 4 = 4 * sh.toNat + 2 := by
                          unfold stepImpMaxEnts at hCap; c0_grind
                        have hD3 : ((sh * 16#64).toNat + 12) / 4 = 4 * sh.toNat + 3 := by
                          unfold stepImpMaxEnts at hCap; c0_grind
                        have hS0 : ((sh - 1#64) * 16#64).toNat / 4 = 4 * (sh.toNat - 1) := by
                          unfold stepImpMaxEnts at hCap; c0_grind
                        have hS1 : (((sh - 1#64) * 16#64).toNat + 4) / 4 = 4 * (sh.toNat - 1) +
                          1 := by unfold stepImpMaxEnts at hCap; c0_grind
                        have hS2 : (((sh - 1#64) * 16#64).toNat + 8) / 4 = 4 * (sh.toNat - 1) +
                          2 := by unfold stepImpMaxEnts at hCap; c0_grind
                        have hS3 : (((sh - 1#64) * 16#64).toNat + 12) / 4 = 4 * (sh.toNat - 1) +
                          3 := by unfold stepImpMaxEnts at hCap; c0_grind
                        have hG1 : (wsS.set (4 * sh.toNat) (wsS[4 * (sh.toNat -
                          1)]'(by omega)))[4 * (sh.toNat - 1) + 1]'(by simp; omega) =
                            wsS[4 * (sh.toNat - 1) + 1]'(by omega) :=
                              List.getElem_set_ne (by omega) _
                        have hG2 : ((wsS.set (4 * sh.toNat) (wsS[4 * (sh.toNat -
                          1)]'(by omega))).set (4 * sh.toNat +
                            1) (wsS[4 * (sh.toNat - 1) + 1]'(by omega)))[4 * (sh.toNat - 1) +
                              2]'(by simp; omega) =
                            wsS[4 * (sh.toNat - 1) + 2]'(by omega) := by
                          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
                        have hG3 : (((wsS.set (4 * sh.toNat) (wsS[4 * (sh.toNat -
                          1)]'(by omega))).set (4 * sh.toNat +
                            1) (wsS[4 * (sh.toNat - 1) + 1]'(by omega))).set (4 * sh.toNat +
                              2) (wsS[4 * (sh.toNat - 1) + 2]'(by omega)))[4 * (sh.toNat - 1) +
                                3]'(by simp; omega) =
                            wsS[4 * (sh.toNat - 1) + 3]'(by omega) := by
                          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                            List.getElem_set_ne (by omega)]
                        refine ⟨_, by rw [hCp.1, hWsSL], ?_,
                          by rw [hShm1]; omega, by rw [hShm1]; omega,
                          fun j hj => by
                            rw [hCp.2.2 j (by rw [hShm1] at hj; omega)]
                            exact hPreS j (by rw [hShm1] at hj; omega),
                          fun j hj1 hj2 => by
                            rw [hShm1] at hj1
                            by_cases hEq : j = sh.toNat
                            · subst hEq; rw [hCp.2.1]; exact hPreS (sh.toNat - 1) (by omega)
                            · rw [hCp.2.2 j hEq]; exact hSufS j (by omega) hj2⟩
                        subst_vars
                        have hEqArr :
                            ((((wsS.set ((sh * 16#64).toNat / 4) (wsS[((sh -
                              1#64) * 16#64).toNat / 4]'(by omega))).set
                              (((sh * 16#64).toNat + 4) / 4)
                              ((wsS.set ((sh * 16#64).toNat / 4) (wsS[((sh -
                                1#64) * 16#64).toNat / 4]'(by omega)))[(((sh -
                                  1#64) * 16#64).toNat + 4) / 4]'(by simp; omega))).set
                              (((sh * 16#64).toNat + 8) / 4)
                              (((wsS.set ((sh * 16#64).toNat / 4) (wsS[((sh -
                                1#64) * 16#64).toNat / 4]'(by omega))).set
                                (((sh * 16#64).toNat + 4) / 4)
                                ((wsS.set ((sh * 16#64).toNat / 4) (wsS[((sh -
                                  1#64) * 16#64).toNat / 4]'(by omega)))[(((sh -
                                    1#64) * 16#64).toNat +
                                      4) / 4]'(by simp; omega)))[(((sh - 1#64) * 16#64).toNat +
                                        8) / 4]'(by simp; omega))).set
                              (((sh * 16#64).toNat + 12) / 4)
                              ((((wsS.set ((sh * 16#64).toNat / 4) (wsS[((sh -
                                1#64) * 16#64).toNat / 4]'(by omega))).set
                                (((sh * 16#64).toNat + 4) / 4)
                                ((wsS.set ((sh * 16#64).toNat / 4) (wsS[((sh -
                                  1#64) * 16#64).toNat / 4]'(by omega)))[(((sh -
                                    1#64) * 16#64).toNat + 4) / 4]'(by simp; omega))).set
                                (((sh * 16#64).toNat + 8) / 4)
                                (((wsS.set ((sh * 16#64).toNat / 4) (wsS[((sh -
                                  1#64) * 16#64).toNat / 4]'(by omega))).set
                                  (((sh * 16#64).toNat + 4) / 4)
                                  ((wsS.set ((sh * 16#64).toNat / 4) (wsS[((sh -
                                    1#64) * 16#64).toNat / 4]'(by omega)))[(((sh -
                                      1#64) * 16#64).toNat +
                                        4) / 4]'(by simp; omega)))[(((sh - 1#64) * 16#64).toNat +
                                          8) / 4]'(by simp; omega)))[(((sh - 1#64) * 16#64).toNat +
                                            12) / 4]'(by simp; omega))) =
                            (((wsS.set (4 * sh.toNat) (wsS[4 * (sh.toNat - 1)]'(by omega))).set
                              (4 * sh.toNat + 1) (wsS[4 * (sh.toNat - 1) + 1]'(by omega))).set
                              (4 * sh.toNat + 2) (wsS[4 * (sh.toNat - 1) + 2]'(by omega))).set
                              (4 * sh.toNat + 3) (wsS[4 * (sh.toNat - 1) + 3]'(by omega)) := by
                          simp only [hD0, hD1, hD2, hD3, hS0, hS1, hS2, hS3, hG1, hG2, hG3]
                        rw [← hEqArr]; exact by assumption
                      · ftactic =>
                        have hShEq : sh.toNat = lo.toNat := by c0_grind
                        have hIns : stepImpInsertSorted (stepImpEntsOfWords ws cntBv.toNat) ent =
                            some (stepImpEntsOfWords (siSetEnt wsS lo.toNat ent) (cntBv.toNat +
                              1)) := by
                          rw [siEntsOfWords_set_split (ws0 := ws) (by omega) (by omega)
                            hEid32 hKind32 hPoff32 hPlen32
                            (fun j hj => hPreS j (by omega))
                              (fun j hj1 hj2 => hSufS j (by omega) hj2)]
                          refine siInsertSorted_split (by rw [siEntsOfWords_length]; omega)
                            (fun i hi => ?_) (fun i hi1 hi2 => ?_)
                          · have hD := siEntsOfWords_getD (ws := ws) (by omega : i < cntBv.toNat)
                            rw [List.getD_eq_getElem?_getD,
                              List.getElem?_eq_getElem (by rw [siEntsOfWords_length]; omega),
                              Option.getD_some] at hD
                            rw [hD]; exact hLoInv i hi
                          · rw [siEntsOfWords_length] at hi2
                            have hD := siEntsOfWords_getD (ws := ws) hi2
                            rw [List.getD_eq_getElem?_getD,
                              List.getElem?_eq_getElem (by rw [siEntsOfWords_length]; exact hi2),
                              Option.getD_some] at hD
                            rw [hD]; exact hHiInv i (by omega) hi2
                        dsimp only at hPost; rw [hIns] at hPost
                        refine hPost (siSetEnt wsS lo.toNat ent) _ (by
                        rw [siSetEnt_length, hWsSL]) rfl ?_
                        have hI0 : (lo * 16#64).toNat / 4 = 4 * lo.toNat := by
                          unfold stepImpMaxEnts at hCap; c0_grind
                        have hI1 : ((lo * 16#64).toNat + 4) / 4 = 4 * lo.toNat + 1 := by
                          unfold stepImpMaxEnts at hCap; c0_grind
                        have hI2 : ((lo * 16#64).toNat + 8) / 4 = 4 * lo.toNat + 2 := by
                          unfold stepImpMaxEnts at hCap; c0_grind
                        have hI3 : ((lo * 16#64).toNat + 12) / 4 = 4 * lo.toNat + 3 := by
                          unfold stepImpMaxEnts at hCap; c0_grind
                        simp only [siSetEnt, ent, ← si_bv64_to32_eq hEid32,
                          ← si_bv64_to32_eq hKind32,
                          ← si_bv64_to32_eq hPoff32, ← si_bv64_to32_eq hPlen32, pOffBv, pLenBv]
                        subst_vars
                        have h32 : (32#64 : BitVec 64) = 32 := rfl
                        rw [← hI3, ← hI2, ← hI1, ← hI0, h32]
                        exact by assumption

/-! ## 3. Function 16 (`brep_stepimp_index_entities_wp`, EXPORT 2) -/

private theorem wp_trailer_chain {Γ : Env} {Q : Cont [i64]} {X : XPost} {cap : Nat}
    {bufPtr lenBv pBv entsPtr outCntPtr cntBv : BitVec 64}
    {raw : List UInt8} {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hLen : lenBv.toNat = raw.length) (hMax : raw.length ≤ stepImpMaxLen)
    (hPLe : pBv.toNat ≤ raw.length) (hWsL : ws.length = 4 * cap)
    (hm : (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hRes : stepImpIndexEntitiesPure raw cap =
      siTrailerRes raw pBv.toNat (stepImpEntsOfWords ws cntBv.toNat))
    (hPost : match stepImpIndexEntitiesPure raw cap with
      | .ok ents => ∀ ws' m', ws'.length = 4 * cap → stepImpEntsOfWords ws' ents.length = ents →
          (cell64 outCntPtr (BitVec.ofNat 64 ents.length) ⋆ array (t := i32) entsPtr ws' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'
      | .errCap => ∀ ws' m', ws'.length = 4 * cap →
          (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrCapRc, ()) m'
      | .errSyntax => ∀ ws' m', ws'.length = 4 * cap →
          (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m') :
    let step := fun (p : BitVec 64) =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
        (Arg.var bufPtr, Arg.var lenBv, Arg.var p, Arg.imm 0x003B434553444E45, Arg.imm 7, ())
        fun r1 => Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
          (Arg.var bufPtr, Arg.var lenBv, Arg.var r1.1, ())
          fun r2 => Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
            [i64]) "brep_stepimp_match_chunk"
            (Arg.var bufPtr, Arg.var lenBv, Arg.var r2.1, Arg.imm 0x2D4F53492D444E45, Arg.imm 8, ())
            fun r3 => Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
              [i64]) "brep_stepimp_match_chunk"
              (Arg.var bufPtr, Arg.var lenBv, Arg.var r3.1, Arg.imm 0x31322D3330333031, Arg.imm 8,
                ())
              fun r4 => Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
                [i64]) "brep_stepimp_match_chunk"
                (Arg.var bufPtr, Arg.var lenBv, Arg.var r4.1, Arg.imm 59, Arg.imm 1, ())
                fun r5 => Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                  (Arg.var bufPtr, Arg.var lenBv, Arg.var r5.1, ())
                  fun r6 => Expr.let_ (Op.mk (sig := [i64, i64])
                      (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var r6.1, Arg.var lenBv, ()))
                    fun c => Expr.jnz (Arg.var c.1)
                      (Expr.ret (Arg.imm 6, ()))
                      (Expr.store (t := i64) (Arg.var cntBv) (Arg.var outCntPtr)
                        (Expr.ret (Arg.imm 1, ())))
    wp Γ Q X (step pBv) m := by
  dsimp only
  have hBuf := si_buf_of_sep3 hm hRo
  have hLt64 := si_maxLen_lt
  have hPne := si_bv64_ne_err hPLe hMax
  apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := pBv)
  dsimp only [Arg.val]; simp only [hPne, ↓reduceIte]
  simp only [show (0x003B434553444E45 : BitVec 64).toNat = 0x003B434553444E45 from rfl,
    show (7 : BitVec 64).toNat = 7 from rfl]
  unfold siTrailerRes at hRes
  cases h1 : stepImpMatchChunk raw pBv.toNat 0x003B434553444E45 7 with
  | none =>
    simp only [stepImpOptOffBv]
    apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    have hLne := si_bv64_ne_err (p := lenBv) (n := raw.length) (by omega) hMax
    sym => fsteps_nogrp; ftactic =>
    simp only [h1, bind, Option.bind] at hRes; rw [hRes] at hPost
    exact hPost ws m hWsL hm
  | some p1 =>
    simp only [stepImpOptOffBv]
    have h1b := matchChunk_bounds_i h1
    have h1ne := si_bv64_ofNat_ne_err h1b.2 hMax
    have h1nat := si_bv64_ofNat_toNat (n := p1) (by omega)
    apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inr (by rw [h1nat]; exact h1b.2))
    dsimp only [Arg.val]; simp only [h1ne, ↓reduceIte]; rw [h1nat]
    cases h2 : stepImpSkipWs raw p1 with
    | none =>
      simp only [stepImpOptOffBv]
      apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
      dsimp only [Arg.val]; simp only [↓reduceIte]
      apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
      dsimp only [Arg.val]; simp only [↓reduceIte]
      apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
      dsimp only [Arg.val]; simp only [↓reduceIte]
      apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
      dsimp only [Arg.val]; simp only [↓reduceIte]
      have hLne := si_bv64_ne_err (p := lenBv) (n := raw.length) (by omega) hMax
      sym => fsteps_nogrp; ftactic =>
      simp only [h1, h2, bind, Option.bind] at hRes; rw [hRes] at hPost
      exact hPost ws m hWsL hm
    | some p2 =>
      simp only [stepImpOptOffBv]
      have h2b := skipWs_bounds_i h1b.2 h2
      have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
      have h2nat := si_bv64_ofNat_toNat (n := p2) (by omega)
      apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := BitVec.ofNat 64 p2)
      dsimp only [Arg.val]; simp only [h2ne, ↓reduceIte]; rw [h2nat]
      simp only [show (0x2D4F53492D444E45 : BitVec 64).toNat = 0x2D4F53492D444E45 from rfl,
        show (8 : BitVec 64).toNat = 8 from rfl]
      cases h3 : stepImpMatchChunk raw p2 0x2D4F53492D444E45 8 with
      | none =>
        simp only [stepImpOptOffBv]
        apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        have hLne := si_bv64_ne_err (p := lenBv) (n := raw.length) (by omega) hMax
        sym => fsteps_nogrp; ftactic =>
        simp only [h1, h2, h3, bind, Option.bind] at hRes; rw [hRes] at hPost
        exact hPost ws m hWsL hm
      | some p3 =>
        simp only [stepImpOptOffBv]
        have h3b := matchChunk_bounds_i h3
        have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
        have h3nat := si_bv64_ofNat_toNat (n := p3) (by omega)
        apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := BitVec.ofNat 64 p3)
        dsimp only [Arg.val]; simp only [h3ne, ↓reduceIte]; rw [h3nat]
        simp only [show (0x31322D3330333031 : BitVec 64).toNat = 0x31322D3330333031 from rfl,
          show (8 : BitVec 64).toNat = 8 from rfl]
        cases h4 : stepImpMatchChunk raw p3 0x31322D3330333031 8 with
        | none =>
          simp only [stepImpOptOffBv]
          apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
          dsimp only [Arg.val]; simp only [↓reduceIte]
          apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
          dsimp only [Arg.val]; simp only [↓reduceIte]
          have hLne := si_bv64_ne_err (p := lenBv) (n := raw.length) (by omega) hMax
          sym => fsteps_nogrp; ftactic =>
          simp only [h1, h2, h3, h4, bind, Option.bind] at hRes; rw [hRes] at hPost
          exact hPost ws m hWsL hm
        | some p4 =>
          simp only [stepImpOptOffBv]
          have h4b := matchChunk_bounds_i h4
          have h4ne := si_bv64_ofNat_ne_err h4b.2 hMax
          have h4nat := si_bv64_ofNat_toNat (n := p4) (by omega)
          apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := BitVec.ofNat 64 p4)
          dsimp only [Arg.val]; simp only [h4ne, ↓reduceIte]; rw [h4nat]
          simp only [show (59 : BitVec 64).toNat = 59 from rfl,
            show (1 : BitVec 64).toNat = 1 from rfl]
          cases h5 : stepImpMatchChunk raw p4 59 1 with
          | none =>
            simp only [stepImpOptOffBv]
            apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
            dsimp only [Arg.val]; simp only [↓reduceIte]
            have hLne := si_bv64_ne_err (p := lenBv) (n := raw.length) (by omega) hMax
            sym => fsteps_nogrp; ftactic =>
            simp only [h1, h2, h3, h4, h5, bind, Option.bind] at hRes; rw [hRes] at hPost
            exact hPost ws m hWsL hm
          | some p5 =>
            simp only [stepImpOptOffBv]
            have h5b := matchChunk_bounds_i h5
            have h5ne := si_bv64_ofNat_ne_err h5b.2 hMax
            have h5nat := si_bv64_ofNat_toNat (n := p5) (by omega)
            apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inr (by rw [h5nat]; exact h5b.2))
            dsimp only [Arg.val]; simp only [h5ne, ↓reduceIte]; rw [h5nat]
            cases h6 : stepImpSkipWs raw p5 with
            | none =>
              simp only [stepImpOptOffBv]
              have hLne := si_bv64_ne_err (p := lenBv) (n := raw.length) (by omega) hMax
              sym => fsteps_nogrp; ftactic =>
              simp only [h1, h2, h3, h4, h5, h6, bind, Option.bind] at hRes
              rw [hRes] at hPost; exact hPost ws m hWsL hm
            | some pFin =>
              simp only [stepImpOptOffBv]
              have h6b := skipWs_bounds_i h5b.2 h6
              have h6nat := si_bv64_ofNat_toNat (n := pFin) (by omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hNeL : pFin ≠ raw.length := by
                    intro heq; apply (by assumption : ¬ BitVec.ofNat 64 pFin = lenBv)
                    apply BitVec.eq_of_toNat_eq; rw [h6nat, hLen]; exact heq
                  simp only [h1, h2, h3, h4, h5, h6, bind, Option.bind,
                    beq_eq_false_iff_ne.mpr hNeL, Bool.false_eq_true, ↓reduceIte] at hRes
                  rw [hRes] at hPost; exact hPost ws m hWsL hm
                · ftactic =>
                  have hEqL : pFin = raw.length := by
                    have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 pFin = lenBv)
                    rw [h6nat, hLen] at h; exact h
                  simp only [h1, h2, h3, h4, h5, h6, bind, Option.bind, hEqL,
                    beq_self_eq_true, ↓reduceIte] at hRes
                  rw [hRes] at hPost
                  refine hPost ws _ hWsL (by rw [siEntsOfWords_length]) ?_
                  rw [siEntsOfWords_length, BitVec.ofNat_toNat, BitVec.setWidth_eq, sep_assoc]
                  exact by assumption

private theorem si_skipStrFuel_bounds (raw : List UInt8) :
    ∀ fuel pos q, stepImpSkipStrFuel raw fuel pos = some q → pos < q ∧ q ≤ raw.length
  | 0, _, _, h => by simp [stepImpSkipStrFuel] at h
  | fuel + 1, pos, q, h =>
    by
    unfold stepImpSkipStrFuel at h
    split at h
    · split at h
      · split at h
        · have := si_skipStrFuel_bounds raw fuel (pos + 2) q h; omega
        · simp only [Option.some.injEq] at h; omega
      · have := si_skipStrFuel_bounds raw fuel (pos + 1) q h; omega
    · simp at h

private theorem si_skipStr_bounds_i {raw : List UInt8} {pos q : Nat}
    (h : stepImpSkipStr raw pos = some q) : pos < q ∧ q ≤ raw.length := by
  unfold stepImpSkipStr at h
  split at h
  · have := si_skipStrFuel_bounds raw (raw.length - (pos + 1)) (pos + 1) q h; omega
  · simp at h

private theorem si_skipParensFuel_gt (raw : List UInt8) :
    ∀ fuel pos depth p', pos ≤ raw.length → depth > 0 →
      stepImpSkipParensFuel raw fuel pos depth = some p' → pos < p' ∧ p' ≤ raw.length
  | 0, _, _, _, _, _, h => by simp [stepImpSkipParensFuel] at h
  | fuel + 1, pos, depth, p', hle, hd, h =>
    by
    unfold stepImpSkipParensFuel at h
    have hd0 : (depth == 0) = false := by simp; omega
    simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt : pos < raw.length
    · simp only [hlt, ↓reduceIte] at h
      by_cases hQ : (stepImpByteAt raw pos == 39) = true
      · simp only [hQ, ↓reduceIte] at h
        cases hS : stepImpSkipStr raw pos with
        | none => simp [hS] at h
        | some q =>
          simp only [hS] at h
          have hSb := si_skipStr_bounds_i hS
          have := si_skipParensFuel_gt raw fuel q depth p' hSb.2 hd h; omega
      · simp only [hQ, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hC : (stepImpByteAt raw pos == 47 && decide (pos + 1 < raw.length) &&
            stepImpByteAt raw (pos + 1) == 42) = true
        · simp only [hC, ↓reduceIte] at h
          cases hW : stepImpSkipWs raw pos with
          | none => simp [hW] at h
          | some q =>
            simp only [hW] at h
            have hWb := skipWs_bounds_i hle hW
            have := si_skipParensFuel_gt raw fuel q depth p' hWb.2 hd h; omega
        · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hO : (stepImpByteAt raw pos == 40) = true
          · simp only [hO, ↓reduceIte] at h
            have := si_skipParensFuel_gt raw fuel (pos + 1) (depth + 1) p' (by omega) (by omega) h
            omega
          · simp only [hO, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hCl : (stepImpByteAt raw pos == 41) = true
            · simp only [hCl, ↓reduceIte] at h
              by_cases hd1 : (depth == 1) = true
              · simp only [hd1, ↓reduceIte, Option.some.injEq] at h; omega
              · simp only [hd1, Bool.false_eq_true, ↓reduceIte] at h
                have hdGt : depth > 1 := by
                  have : depth ≠ 1 := by intro heq; subst heq; simp at hd1
                  omega
                have := si_skipParensFuel_gt raw fuel (pos + 1) (depth -
                  1) p' (by omega) (by omega) h
                omega
            · simp only [hCl, Bool.false_eq_true, ↓reduceIte] at h
              have := si_skipParensFuel_gt raw fuel (pos + 1) depth p' (by omega) hd h; omega
    · simp [hlt] at h

private theorem si_skipParens_ge2 {raw : List UInt8} {pos p' : Nat}
    (h : stepImpSkipParens raw pos = some p') : pos + 2 ≤ p' := by
  unfold stepImpSkipParens at h
  by_cases hc : (decide (pos < raw.length) && stepImpByteAt raw pos == 40) = true
  · have hlt : pos < raw.length := by
      cases h1 : decide (pos < raw.length) with
      | false => simp [h1] at hc
      | true => exact of_decide_eq_true h1
    simp only [hc, ↓reduceIte] at h
    have := si_skipParensFuel_gt raw (raw.length - (pos + 1) + 1) (pos +
      1) 1 p' (by omega) (by decide) h
    omega
  · simp [hc] at h

/-- Helper for the post-record commit (`;` check, capacity check, sorted insert, loop jump). -/
private theorem wp_index_rec_commit {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {bufPtr lenBv entsPtr capBv outCntPtr p cnt dn eidBv kdBv pOffBv pEnBv : BitVec 64}
    {raw : List UInt8} {ws : List (BitVec 32)} {R : Mem 64 → Prop} {ml : Mem 64}
    {eid : Nat}
    {J : Cont [i64, i64, i64]}
    {hEqErr hUgeCap hNeOk : Ty.bool = i64.mask}
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hInsert : Γ.Has "brep_stepimp_insert_ent" brepStepimpInsertEntSpec)
    (hLen : lenBv.toNat = raw.length) (hMax : raw.length ≤ stepImpMaxLen)
    (hCapMax : capBv.toNat ≤ stepImpMaxEnts)
    (hWsL : ws.length =
      4 * capBv.toNat) (hml : (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws ⋆ R) ml)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hSort : StepImpEntSorted (stepImpEntsOfWords ws cnt.toNat))
    (hCntLe : cnt.toNat ≤ capBv.toNat) (_hd0 : dn = 0)
    (hEidOk : 1 ≤ eid ∧ eid ≤ 0xFFFFFFFF) (hEidNat : eidBv.toNat = eid)
    (hKd32 : kdBv.toNat < 2 ^ 32)
    (hPoGt : p.toNat < pOffBv.toNat) (hPoLt : pOffBv.toNat < pEnBv.toNat)
      (hPenLe : pEnBv.toNat ≤ raw.length)
    (hLoopAtRec : stepImpIndexEntitiesPure raw capBv.toNat =
      match (do let p3 ← stepImpSkipWs raw pEnBv.toNat
                stepImpMatchChunk raw p3 59 1) with
      | none => .errSyntax
      | some pNext =>
        if (stepImpEntsOfWords ws cnt.toNat).length ≥ capBv.toNat then .errCap
        else
          let ent : StepImpEntModel :=
            { entityId := eid, kind := kdBv.toNat,
              payloadOff := pOffBv.toNat, payloadLen := pEnBv.toNat - pOffBv.toNat }
          match stepImpInsertSorted (stepImpEntsOfWords ws cnt.toNat) ent with
          | none => .errSyntax
          | some acc' =>
            stepImpIndexLoopFuel raw capBv.toNat (raw.length - p.toNat) pNext acc')
    (hPost : match stepImpIndexEntitiesPure raw capBv.toNat with
      | .ok ents => ∀ ws' m', ws'.length = 4 * capBv.toNat → stepImpEntsOfWords ws' ents.length =
          ents →
          (cell64 outCntPtr (BitVec.ofNat 64 ents.length) ⋆ array (t := i32) entsPtr ws' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m'
      | .errCap => ∀ ws' m', ws'.length = 4 * capBv.toNat →
          (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrCapRc, ()) m'
      | .errSyntax => ∀ ws' m', ws'.length = 4 * capBv.toNat →
          (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws' ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m')
    (hkNext : ∀ (pNext : Nat) (acc' : List StepImpEntModel) (ws' : List (BitVec 32)) (m' : Mem 64),
      p.toNat < pNext → pNext ≤ raw.length → cnt.toNat < capBv.toNat →
      ws'.length = 4 * capBv.toNat →
      stepImpEntsOfWords ws' (cnt.toNat + 1) = acc' →
      StepImpEntSorted acc' →
      stepImpIndexEntitiesPure raw capBv.toNat =
        stepImpIndexLoopFuel raw capBv.toNat (raw.length - pNext + 1) pNext acc' →
      (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws' ⋆ R) m' →
      J (BitVec.ofNat 64 pNext, cnt + 1, dn, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
        (Arg.var bufPtr, Arg.var lenBv, Arg.var pEnBv, ()) fun r1 =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
        (Arg.var bufPtr, Arg.var lenBv, Arg.var r1.1, Arg.imm 59, Arg.imm 1, ()) fun r2 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool hEqErr)
        (Arg.var r2.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun cErr =>
      Expr.jnz (Arg.var cErr.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool hUgeCap)
          (Arg.var cnt, Arg.var capBv, ())) fun cCap =>
        Expr.jnz (Arg.var cCap.1) (Expr.ret (Arg.imm 5, ()))
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.sub i64)
            (Arg.var pEnBv, Arg.var pOffBv, ())) fun pLen =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.shl i64)
            (Arg.var pLen.1, Arg.imm 32, ())) fun sh =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.or i64)
            (Arg.var sh.1, Arg.var pOffBv, ())) fun pk =>
          Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_insert_ent"
            (Arg.var entsPtr, Arg.var cnt, Arg.var eidBv, Arg.var kdBv, Arg.var pk.1,
              ()) fun rIns =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool hNeOk)
            (Arg.var rIns.1, Arg.imm 1, ())) fun cIns =>
          Expr.jnz (Arg.var cIns.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var cnt, Arg.imm 1, ())) fun cnt1 =>
            Expr.jump J (Arg.var r2.1, Arg.var cnt1.1, Arg.var dn, ()))))) ml := by
  have hBufL := si_buf_of_sep3 hml hRo
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
  have hPenNe := si_bv64_ne_err hPenLe hMax
  apply wp_call_stepimp_skip_ws hSkipWs hLen hBufL (Or.inr hPenLe)
  dsimp only [Arg.val]; simp only [hPenNe, ↓reduceIte]
  cases hW3 : stepImpSkipWs raw pEnBv.toNat with
  | none =>
    simp only [stepImpOptOffBv]
    apply wp_call_stepimp_match_chunk hMatch hLen hBufL (posBv := stepImpErr)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
    rw [hLoopAtRec] at hPost
    simp [hW3] at hPost
    exact hPost ws ml hWsL hml
  | some p3 =>
    simp only [stepImpOptOffBv]
    have h3b := skipWs_bounds_i hPenLe hW3
    have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
    have h3nat := si_bv64_ofNat_toNat (n := p3) (by omega)
    apply wp_call_stepimp_match_chunk hMatch hLen hBufL (posBv := BitVec.ofNat 64 p3)
    dsimp only [Arg.val]; simp only [h3ne, ↓reduceIte]; rw [h3nat]
    simp only [show (59 : BitVec 64).toNat = 59 from rfl,
      show (1 : BitVec 64).toNat = 1 from rfl]
    cases hSm : stepImpMatchChunk raw p3 59 1 with
    | none =>
      simp only [stepImpOptOffBv, stepImpErr]
      sym => fsteps_nogrp; ftactic =>
      rw [hLoopAtRec] at hPost
      simp [hW3, hSm] at hPost
      exact hPost ws ml hWsL hml
    | some pNext =>
      simp only [stepImpOptOffBv]
      have hNb := matchChunk_bounds_i hSm
      have hNne := si_bv64_ofNat_ne_err hNb.2 hMax
      have hNnat := si_bv64_ofNat_toNat (n := pNext) (by omega)
      have hNextGt : p.toNat < pNext := by omega
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hGeCap : cnt.toNat ≥ capBv.toNat := by c0_grind
          have hErr : stepImpIndexEntitiesPure raw capBv.toNat = .errCap := by
            rw [hLoopAtRec]; simp [hW3, hSm, siEntsOfWords_length, hGeCap]
          rw [hErr] at hPost; exact hPost ws ml hWsL hml
        · ftactic =>
          have hCntLt : cnt.toNat < capBv.toNat := by c0_grind
          have hPlenNat : (pEnBv - pOffBv).toNat = pEnBv.toNat - pOffBv.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
          let ent : StepImpEntModel :=
            { entityId := eid, kind := kdBv.toNat,
              payloadOff := pOffBv.toNat, payloadLen := pEnBv.toNat - pOffBv.toNat }
          have hEntB : ent.entityId < 2 ^ 32 ∧ ent.kind < 2 ^ 32 ∧
              ent.payloadOff < 2 ^ 32 ∧ ent.payloadLen < 2 ^ 32 := by
            unfold stepImpMaxLen at hMax; dsimp only [ent]; omega
          have hSwap : (array (t := i32) entsPtr ws ⋆ (cell64 outCntPtr 0#64 ⋆ R)) ml := by
            rwa [sep_comm (cell64 outCntPtr 0#64), sep_assoc] at hml
          have hPackShr : (((pEnBv - pOffBv) <<< (32 : Nat) ||| pOffBv) >>> 32#64).toNat =
              pEnBv.toNat - pOffBv.toNat := by
            rw [← hPlenNat]
            exact si_bv64_pack_shr (s := 32) (by decide) (pEnBv - pOffBv) pOffBv
              (by rw [hPlenNat]; unfold stepImpMaxLen at hMax; omega)
              (by unfold stepImpMaxLen at hMax; omega)
          have hPackLo : (((pEnBv - pOffBv) <<< (32 : Nat) ||| pOffBv) &&& 0xFFFFFFFF#64).toNat =
              pOffBv.toNat :=
            si_bv64_pack_lo (s := 32) (by decide) (pEnBv - pOffBv) pOffBv
              (by unfold stepImpMaxLen at hMax; omega)
          apply wp_call_stepimp_insert_ent hInsert hWsL hCntLt hCapMax
            (by rw [hEidNat]; exact hEntB.1) hEntB.2.1 hSort hSwap
          · intro hNone ws' m' hWsL' hm'
            dsimp only [Arg.val] at hNone ⊢
            change stepImpInsertSorted (stepImpEntsOfWords ws cnt.toNat)
              { entityId := eidBv.toNat, kind := kdBv.toNat,
                payloadOff :=
                  (((pEnBv - pOffBv) <<< (32 : Nat) ||| pOffBv) &&& 0xFFFFFFFF#64).toNat,
                payloadLen := (((pEnBv - pOffBv) <<< (32 : Nat) ||| pOffBv) >>> 32#64).toNat } =
                  none at hNone
            rw [hEidNat, hPackLo, hPackShr] at hNone
            have hm'' : (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws' ⋆ R) m' := by
              rwa [← sep_assoc, sep_comm _ (cell64 outCntPtr 0#64)] at hm'
            dsimp only [stepImpErrSyntaxRc]
            sym => fsteps_nogrp; ftactic =>
            have hErr : stepImpIndexEntitiesPure raw capBv.toNat = .errSyntax := by
              rw [hLoopAtRec]
              simp only [hW3, hSm, bind, Option.bind, siEntsOfWords_length,
                show ¬ (cnt.toNat ≥ capBv.toNat) by omega, ↓reduceIte]
              change (match stepImpInsertSorted (stepImpEntsOfWords ws cnt.toNat) ent with
                | none => StepImpRes.errSyntax | some _ => _) = StepImpRes.errSyntax
              rw [hNone]
            rw [hErr] at hPost; exact hPost ws' m' hWsL' hm''
          · intro acc' hSome ws' m' hWsL' hAccEq hm'
            dsimp only [Arg.val] at hSome ⊢
            change stepImpInsertSorted (stepImpEntsOfWords ws cnt.toNat)
              { entityId := eidBv.toNat, kind := kdBv.toNat,
                payloadOff :=
                  (((pEnBv - pOffBv) <<< (32 : Nat) ||| pOffBv) &&& 0xFFFFFFFF#64).toNat,
                payloadLen := (((pEnBv - pOffBv) <<< (32 : Nat) ||| pOffBv) >>> 32#64).toNat } =
                  some acc' at hSome
            rw [hEidNat, hPackLo, hPackShr] at hSome
            have hm'' : (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws' ⋆ R) m' := by
              rwa [← sep_assoc, sep_comm _ (cell64 outCntPtr 0#64)] at hm'
            dsimp only [stepImpOkRc]
            sym => fsteps_nogrp; ftactic =>
            have hFuelEq : stepImpIndexEntitiesPure raw capBv.toNat =
                stepImpIndexLoopFuel raw capBv.toNat (raw.length - pNext + 1) pNext acc' := by
              rw [hLoopAtRec]
              simp only [hW3, hSm, bind, Option.bind, siEntsOfWords_length,
                show ¬ (cnt.toNat ≥ capBv.toNat) by omega, ↓reduceIte]
              change (match stepImpInsertSorted (stepImpEntsOfWords ws cnt.toNat) ent with
                | none => StepImpRes.errSyntax | some acc' => _) = _
              rw [hSome]; dsimp only
              have hF : raw.length - p.toNat =
                  (raw.length - pNext + 1) + (pNext - p.toNat - 1) := by omega
              conv => lhs; arg 3; rw [hF]
              exact siIndexLoopFuel_add _ _ _ _ hNb.2 (by omega)
            exact hkNext pNext acc' ws' m' hNextGt hNb.2 hCntLt hWsL' hAccEq
              (stepImpInsertSorted_ok hSort hSome).2.1 hFuelEq hm''

private def siIndexRecRes (raw : List UInt8) (pBody : Nat) : Option (Nat × Nat × Nat) :=
  if stepImpByteAt raw pBody == 40 then
    match stepImpSkipParens raw pBody with
    | none => none
    | some pEn =>
      let k := stepImpClassifyComplex raw pBody pEn
      if k == stepImpKNone then none else some (k, pBody, pEn)
  else
    match stepImpKwEnd raw pBody with
    | none => none
    | some kwEn =>
      let k := stepImpClassifyKw raw pBody (kwEn - pBody)
      match stepImpSkipWs raw kwEn with
      | none => none
      | some pOff =>
        match stepImpSkipParens raw pOff with
        | none => none
        | some pEn => some (k, pOff, pEn)

private noncomputable def siIndexAfterRec (raw : List UInt8) (cap : Nat)
    (ws : List (BitVec 32)) (p cnt eid : Nat) (recRes : Option (Nat × Nat × Nat)) :
    StepImpRes (List StepImpEntModel) :=
  match recRes with
  | none => .errSyntax
  | some (k, pOff, pEn) =>
    match (do let p3 ← stepImpSkipWs raw pEn; stepImpMatchChunk raw p3 59 1) with
    | none => .errSyntax
    | some pNext =>
      if (stepImpEntsOfWords ws cnt).length ≥ cap then .errCap
      else
        let ent : StepImpEntModel :=
          { entityId := eid, kind := k, payloadOff := pOff, payloadLen := pEn - pOff }
        match stepImpInsertSorted (stepImpEntsOfWords ws cnt) ent with
        | none => .errSyntax
        | some acc' => stepImpIndexLoopFuel raw cap (raw.length - p) pNext acc'

private theorem si_index_pure_unf {raw : List UInt8} {cap : Nat}
    (hMax : raw.length ≤ stepImpMaxLen) (hCap : cap ≤ stepImpMaxEnts) :
    stepImpIndexEntitiesPure raw cap = match stepImpCheckFraming raw with
      | none => .errSyntax
      | some pData => stepImpIndexLoopFuel raw cap (raw.length - pData + 1) pData [] := by
  unfold stepImpIndexEntitiesPure
  simp [show ¬ (raw.length > stepImpMaxLen) by omega, show ¬ (cap > stepImpMaxEnts) by omega]; rfl

private theorem si_index_loop_at_rec {raw : List UInt8} {cap p cnt pA idEn p1 p2 pBody : Nat}
    {ws : List (BitVec 32)}
    (hE0 : stepImpIndexEntitiesPure raw cap =
      stepImpIndexLoopFuel raw cap (raw.length - p + 1) p (stepImpEntsOfWords ws cnt))
    (hW : stepImpSkipWs raw p = some pA) (hAlt : pA < raw.length) (h35 : stepImpByteAt raw pA = 35)
    (hId : stepImpU64End raw (pA + 1) = some idEn)
    (hEidOkB : (stepImpU64Val raw (pA + 1) idEn == 0 ||
      decide (stepImpU64Val raw (pA + 1) idEn > 0xFFFFFFFF)) = false)
    (hW1 : stepImpSkipWs raw idEn = some p1) (hEqC : stepImpMatchChunk raw p1 61 1 = some p2)
    (hW2 : stepImpSkipWs raw p2 = some pBody) (hBlt : pBody < raw.length) :
    stepImpIndexEntitiesPure raw cap =
      siIndexAfterRec raw cap ws p cnt (stepImpU64Val raw (pA + 1) idEn)
        (siIndexRecRes raw pBody) := by
  rw [hE0]; conv => lhs; unfold stepImpIndexLoopFuel
  simp only [hW, show ¬ (pA ≥ raw.length) by omega, ↓reduceIte, h35, beq_self_eq_true, hId,
    hEidOkB, Bool.false_eq_true, hW1, hEqC, hW2, bind, Option.bind,
    show ¬ (pBody ≥ raw.length) by omega]
  rfl

private theorem si_idx_err_eid {raw : List UInt8} {cap p cnt pA idEn : Nat}
    {ws : List (BitVec 32)}
    (hE0 : stepImpIndexEntitiesPure raw cap =
      stepImpIndexLoopFuel raw cap (raw.length - p + 1) p (stepImpEntsOfWords ws cnt))
    (hW : stepImpSkipWs raw p = some pA) (hAlt : pA < raw.length) (h35 : stepImpByteAt raw pA = 35)
    (hId : stepImpU64End raw (pA + 1) = some idEn)
    (hBad : stepImpU64Val raw (pA + 1) idEn = 0 ∨ stepImpU64Val raw (pA + 1) idEn > 0xFFFFFFFF) :
    stepImpIndexEntitiesPure raw cap = .errSyntax := by
  have hB : (stepImpU64Val raw (pA + 1) idEn == 0 ||
      decide (stepImpU64Val raw (pA + 1) idEn > 0xFFFFFFFF)) = true := by
    rcases hBad with h | h <;> simp [h]
  rw [hE0]; unfold stepImpIndexLoopFuel
  simp [hW, show ¬ (pA ≥ raw.length) by omega, h35, hId, hB]

private theorem si_idx_not_hash {raw : List UInt8} {cap p cnt pA : Nat}
    {ws : List (BitVec 32)}
    (hE0 : stepImpIndexEntitiesPure raw cap =
      stepImpIndexLoopFuel raw cap (raw.length - p + 1) p (stepImpEntsOfWords ws cnt))
    (hW : stepImpSkipWs raw p = some pA) (hAlt : pA < raw.length)
    (hNe35 : stepImpByteAt raw pA ≠ 35) :
    stepImpIndexEntitiesPure raw cap = siTrailerRes raw pA (stepImpEntsOfWords ws cnt) := by
  rw [hE0]; unfold stepImpIndexLoopFuel
  simp [hW, show ¬ (pA ≥ raw.length) by omega, beq_eq_false_iff_ne.mpr hNe35,
    siTrailerRes, bind, Option.bind]; rfl

/-- 16. [EXPORT 2] `brep_stepimp_index_entities_wp` -/
public theorem brep_stepimp_index_entities_wp (Γ : Env)
    (hFraming : Γ.Has "brep_stepimp_check_framing" brepStepimpCheckFramingSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hU64End : Γ.Has "brep_stepimp_u64_end" brepStepimpU64EndSpec)
    (hU64Val : Γ.Has "brep_stepimp_u64_val" brepStepimpU64ValSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hSkipPar : Γ.Has "brep_stepimp_skip_parens" brepStepimpSkipParensSpec)
    (hClsCmp : Γ.Has "brep_stepimp_classify_complex" brepStepimpClassifyComplexSpec)
    (hKwEnd : Γ.Has "brep_stepimp_kw_end" brepStepimpKwEndSpec)
    (hClsKw : Γ.Has "brep_stepimp_classify_kw" brepStepimpClassifyKwSpec)
    (hInsert : Γ.Has "brep_stepimp_insert_ent" brepStepimpInsertEntSpec) :
    ∀ xs m Q X, brepStepimpIndexEntitiesSpec xs m Q X →
      Func.wp Γ brep_stepimp_index_entities.body xs m Q X := by
  dsimp [brep_stepimp_index_entities]
  rintro ⟨bufPtr, lenBv, entsPtr, capBv, outCntPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_stepimp_index_entities_body
  rcases hPre with ⟨hNull, hQ⟩ | ⟨hOutNe, hBad, R, hm, hPost⟩ |
    ⟨raw, ws0, R, hBufNe, hOutNe, hLen, hMax, hCapMax, hEntsNe, hWsLen, hm, hRo, hPost⟩
  · sym => fsteps_nogrp
  · sym => fsteps_nogrp; ftactic =>
    apply wp_store_slot64 (val := 0#64) hm; intro m1 hm1
    sym =>
      fsteps
      all_goals (ftactic =>
        first
        | exact hm1
        | (exfalso; rcases hBad with h | h | h | ⟨hCpos, hE⟩
           · exact (by assumption : bufPtr ≠ 0) h
           · unfold stepImpMaxLen at h; c0_grind
           · unfold stepImpMaxEnts at h; c0_grind
           · first
             | exact (by assumption : entsPtr ≠ 0) hE
             | (have hC0 : capBv.toNat = 0 := by c0_grind
                omega)))
  · have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
    have hPureUnf := si_index_pure_unf hMax hCapMax
    sym => fsteps_nogrp; ftactic =>
    have hmSlot : (stepImpSlot64 outCntPtr ⋆ (array (t := i32) entsPtr ws0 ⋆ R)) m := by
      rwa [sep_assoc] at hm
    apply wp_store_slot64 (val := 0#64) hmSlot; intro m1 hm1
    have hm1' : (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws0 ⋆ R) m1 := by
      rwa [← sep_assoc] at hm1
    sym =>
      fsteps_nogrp
      · ftactic => exfalso; unfold stepImpMaxLen at hMax; c0_grind
      · ftactic => exfalso; unfold stepImpMaxEnts at hCapMax; c0_grind
      ftactic =>
    apply wp_join_group (ts := []) (P := fun () ml => ml = m1)
    · rintro _ ⟨⟩ ml hml; rw [hml]
      have hBuf1 := si_buf_of_sep3 hm1' hRo
      apply wp_call_stepimp_check_framing hFraming hLen hBuf1
      dsimp only [Arg.val]
      cases hFr : stepImpCheckFraming raw with
      | none =>
        simp only [stepImpOptOffBv, stepImpErr]
        sym => fsteps_nogrp; ftactic =>
        rw [hPureUnf, hFr] at hPost; exact hPost ws0 m1 hWsLen hm1'
      | some pData =>
        simp only [stepImpOptOffBv]; have hPDataLe := checkFraming_bounds_i hFr
        have hPDataNe := si_bv64_ofNat_ne_err hPDataLe hMax
        have hPDataNat := si_bv64_ofNat_toNat (n := pData) (by omega)
        sym => fsteps_nogrp; ftactic =>
        floop_inv
          (inv := fun (p, cnt, dn, ()) ml => ∃ ws : List (BitVec 32), ws.length = 4 * capBv.toNat ∧
              (cell64 outCntPtr 0#64 ⋆ array (t := i32) entsPtr ws ⋆ R) ml ∧
              p.toNat ≤ raw.length ∧ cnt.toNat ≤ capBv.toNat ∧
              StepImpEntSorted (stepImpEntsOfWords ws cnt.toNat) ∧
              (dn = 0 ∨ dn = 1) ∧
              (dn = 0 → stepImpIndexEntitiesPure raw capBv.toNat =
                stepImpIndexLoopFuel raw capBv.toNat (raw.length - p.toNat + 1)
                  p.toNat (stepImpEntsOfWords ws cnt.toNat)) ∧
              (dn = 1 → stepImpIndexEntitiesPure raw capBv.toNat =
                siTrailerRes raw p.toNat (stepImpEntsOfWords ws cnt.toNat)))
          (μ := fun (p, _, dn, ()) => (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
        · fjump
          refine ⟨ws0, hWsLen, hm1', by rw [hPDataNat]; exact hPDataLe, by simp,
            fun _ _ _ hj => by simp [stepImpEntsOfWords] at hj, Or.inl rfl,
            fun _ => by rw [hPureUnf, hFr, hPDataNat]; rfl,
            fun h => absurd h (by decide)⟩
        · rename_i ml hM ws hWsL hml hPLe hCntLe hSort hDn hE0 hE1
          have hBufL := si_buf_of_sep3 hml hRo
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hd0 : dn = 0 := by assumption
              have hPne := si_bv64_ne_err hPLe hMax
              apply wp_call_stepimp_skip_ws hSkipWs hLen hBufL (Or.inr hPLe)
              dsimp only [Arg.val]; simp only [hPne, ↓reduceIte]
              cases hW : stepImpSkipWs raw p.toNat with
              | none =>
                simp only [stepImpOptOffBv, stepImpErr]
                sym => fsteps_nogrp; ftactic =>
                rw [hE0 hd0] at hPost; unfold stepImpIndexLoopFuel at hPost; simp [hW] at hPost
                exact hPost ws ml hWsL hml
              | some pA =>
                simp only [stepImpOptOffBv]; have hAb := skipWs_bounds_i hPLe hW
                have hAne := si_bv64_ofNat_ne_err hAb.2 hMax
                have hAnat := si_bv64_ofNat_toNat (n := pA) (by omega)
                sym =>
                  fsteps
                  · ftactic =>
                    have hGe : pA ≥ raw.length := by rw [← hAnat]; c0_grind
                    rw [hE0 hd0] at hPost; unfold stepImpIndexLoopFuel at hPost
                    simp [hW, hGe] at hPost; exact hPost ws ml hWsL hml
                  · ftactic =>
                    have hAlt : pA < raw.length := by rw [← hAnat]; c0_grind
                    apply wp_load_buf_byte hBufL (by rw [hAnat]; exact hAlt)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have h35 : stepImpByteAt raw pA = 35 := by
                          have h := congrArg BitVec.toNat
                            (by assumption : BitVec.setWidth 64 _ = 35)
                          rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)] at h; exact h
                        have hAp1 : (BitVec.ofNat 64 pA + 1).toNat = pA + 1 := by
                          rw [si_bv64_add1 (by rw [hAnat]; omega), hAnat]
                        apply wp_call_stepimp_u64_end hU64End hLen hBufL
                          (posBv := BitVec.ofNat 64 pA + 1)
                        dsimp only [Arg.val]; rw [hAp1]
                        cases hId : stepImpU64End raw (pA + 1) with
                        | none =>
                          simp only [stepImpOptOffBv, stepImpErr]
                          sym => fsteps_nogrp; ftactic =>
                          rw [hE0 hd0] at hPost; unfold stepImpIndexLoopFuel at hPost
                          simp [hW, show ¬ (pA ≥ raw.length) by omega, h35, hId] at hPost
                          exact hPost ws ml hWsL hml
                        | some idEn =>
                          simp only [stepImpOptOffBv]; have hIdb := si_u64Val_bounds hId
                          have hIdNe := si_bv64_ofNat_ne_err hIdb.2.1 hMax
                          have hIdNat := si_bv64_ofNat_toNat (n := idEn) (by omega)
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_call_stepimp_u64_val hU64Val hBufL
                            (stBv := BitVec.ofNat 64 pA + 1) (enBv := BitVec.ofNat 64 idEn)
                            (by rw [hAp1, hIdNat]; omega)
                            (by rw [hIdNat]; exact hIdb.2.1)
                            (by rw [hAp1, hIdNat]; exact hIdb.2.2.1)
                            (fun j hj1 hj2 => (hIdb.2.2.2 j (by rwa [hAp1] at hj1)
                              (by rwa [hIdNat] at hj2)).1)
                          dsimp only [Arg.val]; rw [hAp1, hIdNat]
                          let eid := stepImpU64Val raw (pA + 1) idEn
                          have hEidLt64 := si_u64Val_lt64 hId
                          have hEidNat := si_bv64_ofNat_toNat hEidLt64
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              rw [si_idx_err_eid (hE0 hd0) hW hAlt h35 hId
                                (Or.inl (by rw [← hEidNat]; c0_grind))] at hPost
                              exact hPost ws ml hWsL hml
                            · ftactic =>
                              rw [si_idx_err_eid (hE0 hd0) hW hAlt h35 hId
                                (Or.inr (by rw [← hEidNat]; c0_grind))] at hPost
                              exact hPost ws ml hWsL hml
                            · ftactic =>
                              have hEidOk : 1 ≤ eid ∧ eid ≤ 0xFFFFFFFF := by
                                dsimp only [eid]; rw [← hEidNat]; c0_grind
                              have hEidOkB : (eid == 0 || decide (eid > 0xFFFFFFFF)) = false := by
                                simp [show eid ≠ 0 by omega, show ¬ (eid > 0xFFFFFFFF) by omega]
                              apply wp_call_stepimp_skip_ws hSkipWs hLen hBufL
                                (Or.inr (by rw [hIdNat]; exact hIdb.2.1))
                              dsimp only [Arg.val]; simp only [hIdNe, ↓reduceIte]; rw [hIdNat]
                              cases hW1 : stepImpSkipWs raw idEn with
                              | none =>
                                simp only [stepImpOptOffBv]
                                apply wp_call_stepimp_match_chunk hMatch hLen hBufL (posBv :=
                                  stepImpErr)
                                dsimp only [Arg.val]; simp only [↓reduceIte]
                                apply wp_call_stepimp_skip_ws hSkipWs hLen hBufL (Or.inl rfl)
                                dsimp only [Arg.val]; simp only [↓reduceIte]
                                sym => fsteps_nogrp; ftactic =>
                                rw [hE0 hd0] at hPost; unfold stepImpIndexLoopFuel at hPost
                                simp [hW, show ¬ (pA ≥ raw.length) by omega, h35, hId,
                                  show stepImpU64Val raw (pA + 1) idEn = eid from rfl, hEidOkB,
                                    hW1] at hPost
                                exact hPost ws ml hWsL hml
                              | some p1 =>
                                simp only [stepImpOptOffBv]
                                have h1b := skipWs_bounds_i hIdb.2.1 hW1
                                have h1ne := si_bv64_ofNat_ne_err h1b.2 hMax
                                have h1nat := si_bv64_ofNat_toNat (n := p1) (by omega)
                                apply wp_call_stepimp_match_chunk hMatch hLen hBufL (posBv :=
                                  BitVec.ofNat 64 p1)
                                dsimp only [Arg.val]; simp only [h1ne, ↓reduceIte]; rw [h1nat]
                                simp only [show (61 : BitVec 64).toNat = 61 from rfl,
                                  show (1 : BitVec 64).toNat = 1 from rfl]
                                cases hEqC : stepImpMatchChunk raw p1 61 1 with
                                | none =>
                                  simp only [stepImpOptOffBv]
                                  apply wp_call_stepimp_skip_ws hSkipWs hLen hBufL
                                    (Or.inl rfl)
                                  dsimp only [Arg.val]; simp only [↓reduceIte]
                                  sym => fsteps_nogrp; ftactic =>
                                  rw [hE0 hd0] at hPost; unfold stepImpIndexLoopFuel at hPost
                                  simp [hW, show ¬ (pA ≥ raw.length) by omega, h35, hId,
                                    show stepImpU64Val raw (pA + 1) idEn = eid from rfl, hEidOkB,
                                      hW1, hEqC] at hPost
                                  exact hPost ws ml hWsL hml
                                | some p2 =>
                                  simp only [stepImpOptOffBv]; have h2b := matchChunk_bounds_i hEqC
                                  have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
                                  have h2nat := si_bv64_ofNat_toNat (n := p2) (by omega)
                                  apply wp_call_stepimp_skip_ws hSkipWs hLen hBufL
                                    (Or.inr (by rw [h2nat]; exact h2b.2))
                                  dsimp only [Arg.val]; simp only [h2ne, ↓reduceIte]; rw [h2nat]
                                  cases hW2 : stepImpSkipWs raw p2 with
                                  | none =>
                                    simp only [stepImpOptOffBv, stepImpErr]
                                    sym => fsteps_nogrp; ftactic =>
                                    rw [hE0 hd0] at hPost; unfold stepImpIndexLoopFuel at hPost
                                    simp [hW, show ¬ (pA ≥ raw.length) by omega, h35, hId,
                                      show stepImpU64Val raw (pA + 1) idEn = eid from rfl, hEidOkB,
                                        hW1, hEqC, hW2] at hPost
                                    exact hPost ws ml hWsL hml
                                  | some pBody =>
                                    simp only [stepImpOptOffBv]
                                    have hBb := skipWs_bounds_i h2b.2 hW2
                                    have hBne := si_bv64_ofNat_ne_err hBb.2 hMax
                                    have hBnat := si_bv64_ofNat_toNat (n := pBody) (by omega)
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hGe : pBody ≥ raw.length := by
                                          rw [← hBnat]; c0_grind
                                        rw [hE0 hd0] at hPost; unfold stepImpIndexLoopFuel at hPost
                                        simp [hW, show ¬ (pA ≥ raw.length) by omega, h35, hId,
                                          show stepImpU64Val raw (pA + 1) idEn = eid from rfl,
                                            hEidOkB, hW1, hEqC, hW2, hGe] at hPost
                                        exact hPost ws ml hWsL hml
                                      · ftactic =>
                                        have hBlt : pBody < raw.length := by
                                          rw [← hBnat]; c0_grind
                                        let recRes := siIndexRecRes raw pBody
                                        have hLoopAtRec :
                                            stepImpIndexEntitiesPure raw capBv.toNat =
                                              siIndexAfterRec raw capBv.toNat ws
                                                p.toNat cnt.toNat eid recRes :=
                                          si_index_loop_at_rec (hE0 hd0) hW hAlt h35 hId hEidOkB
                                            hW1 hEqC hW2 hBlt
                                        apply wp_join_group (ts := [i64, i64, i64])
                                          (P := fun (kdBv, pOffBv, pEnBv, ()) mlR =>
                                            mlR = ml ∧ kdBv.toNat < 2 ^ 32 ∧
                                            pBody ≤ pOffBv.toNat ∧ pOffBv.toNat < pEnBv.toNat ∧
                                            pEnBv.toNat ≤ raw.length ∧
                                            recRes = some (kdBv.toNat, pOffBv.toNat, pEnBv.toNat))
                                        · rintro _ ⟨kdBv, pOffBv, pEnBv, ⟨⟩⟩ mlR
                                            ⟨hmlR, hKd32, hPoGe, hPoLt, hPenLe, hRecSome⟩
                                          rw [hmlR]; have hLoopAtRec' := hLoopAtRec
                                          rw [hRecSome] at hLoopAtRec'
                                          unfold siIndexAfterRec at hLoopAtRec'
                                          dsimp only at hLoopAtRec'
                                          apply wp_index_rec_commit hSkipWs hMatch hInsert
                                            hLen hMax hCapMax hWsL hml hRo hSort hCntLe hd0
                                            hEidOk hEidNat hKd32 (by omega) hPoLt hPenLe
                                            hLoopAtRec' hPost
                                          intro pNext acc' ws' m' hNextGt hNb2 hCntLt
                                            hWsL' hAccEq hSort' hFuelEq hm''
                                          have hNnat := si_bv64_ofNat_toNat (n := pNext) (by omega)
                                          have hCnt1 := si_bv64_add1 (x := cnt) (by omega)
                                          apply hJ; sym =>
                                            fsteps
                                            · ftactic => rw [hNnat, hd0]; simp; omega
                                            · ftactic =>
                                              refine ⟨ws', hWsL', hm'', by rw [hNnat]; exact hNb2,
                                                by rw [hCnt1]; omega,
                                                by rw [hCnt1, hAccEq]; exact hSort',
                                                Or.inl hd0,
                                                fun _ => by
                                                  rw [hNnat, hCnt1, hAccEq]; exact hFuelEq,
                                                fun h => absurd (hd0.symm.trans h) (by decide)⟩
                                        · intro Jrec hJrec
                                          apply wp_load_buf_byte hBufL
                                            (by dsimp only [Arg.val]; rw [hBnat]; exact hBlt)
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                              -- Complex entity: '( ... )'
                                              have h40 : stepImpByteAt raw pBody = 40 := by
                                                have h := congrArg BitVec.toNat
                                                  (by assumption : BitVec.setWidth 64 _ = 40)
                                                rw [si_bv64_byte_load, hBnat] at h; exact h
                                              apply wp_call_stepimp_skip_parens hSkipPar hLen
                                                hBufL
                                                (posBv := BitVec.ofNat 64 pBody)
                                              dsimp only [Arg.val]; rw [hBnat]
                                              cases hPar : stepImpSkipParens raw pBody with
                                              | none =>
                                                simp only [stepImpOptOffBv, stepImpErr]
                                                sym => fsteps_nogrp; ftactic =>
                                                rw [hLoopAtRec] at hPost
                                                simp [recRes, siIndexRecRes, siIndexAfterRec, h40,
                                                  hPar] at hPost
                                                exact hPost ws ml hWsL hml
                                              | some pEn =>
                                                simp only [stepImpOptOffBv]
                                                have hPb := stepImpSkipParens_bounds hPar
                                                have hPne := si_bv64_ofNat_ne_err hPb.2 hMax
                                                have hPnat :=
                                                  si_bv64_ofNat_toNat (n := pEn) (by omega)
                                                sym => fsteps_nogrp; ftactic =>
                                                apply wp_call_stepimp_classify_complex hClsCmp
                                                  hLen hBufL
                                                  (stBv := BitVec.ofNat 64 pBody) (enBv :=
                                                    BitVec.ofNat 64 pEn)
                                                  (by rw [hBnat,
                                                    hPnat]; exact si_skipParens_ge2 hPar)
                                                  (by rw [hPnat]; exact hPb.2)
                                                dsimp only [Arg.val]; rw [hBnat, hPnat]
                                                have hKlt := classifyComplex_lt32 raw pBody pEn
                                                have hKnat := si_bv64_ofNat_toNat (n :=
                                                    stepImpClassifyComplex raw pBody pEn)
                                                      (by omega)
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                    have hK0 : stepImpClassifyComplex raw
                                                      pBody pEn = stepImpKNone := by
                                                      rw [← hKnat]; unfold stepImpKNone; c0_grind
                                                    rw [hLoopAtRec] at hPost
                                                    simp [recRes, siIndexRecRes, siIndexAfterRec,
                                                      h40, hPar, hK0] at hPost
                                                    exact hPost ws ml hWsL hml
                                                  · ftactic =>
                                                    have hKne : stepImpClassifyComplex raw
                                                      pBody pEn ≠ stepImpKNone := by
                                                      rw [← hKnat]; unfold stepImpKNone; c0_grind
                                                    refine ⟨rfl, by rw [hKnat]; exact hKlt,
                                                      by rw [hBnat]; exact Nat.le_refl _,
                                                      by rw [hBnat, hPnat]; omega,
                                                      by rw [hPnat]; exact hPb.2, ?_⟩
                                                    rw [hKnat, hBnat, hPnat]
                                                    simp [recRes, siIndexRecRes, h40, hPar,
                                                      beq_eq_false_iff_ne.mpr hKne]
                                            · ftactic =>
                                              -- Standard entity: KEYWORD (...)
                                              have hNe40 : stepImpByteAt raw pBody ≠ 40 := by
                                                intro heq
                                                apply (by assumption : ¬ BitVec.setWidth 64 _
                                                  = 40)
                                                apply BitVec.eq_of_toNat_eq
                                                rw [si_bv64_byte_load, hBnat]; exact heq
                                              apply wp_call_stepimp_kw_end hKwEnd hLen hBufL
                                                (posBv := BitVec.ofNat 64 pBody)
                                              dsimp only [Arg.val]; rw [hBnat]
                                              cases hKw : stepImpKwEnd raw pBody with
                                              | none =>
                                                simp only [stepImpOptOffBv, stepImpErr]
                                                sym => fsteps_nogrp; ftactic =>
                                                rw [hLoopAtRec] at hPost
                                                simp [recRes, siIndexRecRes, siIndexAfterRec,
                                                  beq_eq_false_iff_ne.mpr hNe40, hKw] at hPost
                                                exact hPost ws ml hWsL hml
                                              | some kwEn =>
                                                simp only [stepImpOptOffBv]
                                                have hKwb := kwEnd_bounds_i hKw
                                                have hKwNe := si_bv64_ofNat_ne_err hKwb.2 hMax
                                                have hKwNat :=
                                                  si_bv64_ofNat_toNat (n := kwEn) (by omega)
                                                sym => fsteps_nogrp; ftactic =>
                                                have hKlNat : (BitVec.ofNat 64 kwEn -
                                                  BitVec.ofNat 64 pBody).toNat = kwEn - pBody := by
                                                  rw [BitVec.toNat_sub_of_le
                                                    (BitVec.le_def.mpr
                                                 (by rw [hBnat, hKwNat]; omega)),
                                                    hBnat, hKwNat]
                                                apply wp_call_stepimp_classify_kw hClsKw hBufL
                                                  (stBv := BitVec.ofNat 64 pBody)
                                                  (klBv := BitVec.ofNat 64 kwEn -
                                                    BitVec.ofNat 64 pBody)
                                                  (by rw [hBnat, hKlNat]; omega)
                                                dsimp only [Arg.val]; rw [hBnat, hKlNat]
                                                have hKlt :=
                                                  classifyKw_lt32 raw pBody (kwEn - pBody)
                                                have hKnat := si_bv64_ofNat_toNat (n :=
                                                    stepImpClassifyKw raw pBody (kwEn -
                                                      pBody)) (by omega)
                                                apply wp_call_stepimp_skip_ws hSkipWs hLen
                                                  hBufL
                                                  (Or.inr (by rw [hKwNat]; exact hKwb.2))
                                                dsimp only [Arg.val]
                                                simp only [hKwNe, ↓reduceIte]; rw [hKwNat]
                                                cases hSw : stepImpSkipWs raw kwEn with
                                                | none =>
                                                  simp only [stepImpOptOffBv, stepImpErr]
                                                  sym => fsteps_nogrp; ftactic =>
                                                  rw [hLoopAtRec] at hPost
                                                  simp [recRes, siIndexRecRes, siIndexAfterRec,
                                                    beq_eq_false_iff_ne.mpr hNe40, hKw,
                                                      hSw] at hPost
                                                  exact hPost ws ml hWsL hml
                                                | some pOff =>
                                                  simp only [stepImpOptOffBv]
                                                  have hOb := skipWs_bounds_i hKwb.2 hSw
                                                  have hOne := si_bv64_ofNat_ne_err hOb.2 hMax
                                                  have hOnat :=
                                                    si_bv64_ofNat_toNat (n := pOff) (by omega)
                                                  sym => fsteps_nogrp; ftactic =>
                                                  apply wp_call_stepimp_skip_parens hSkipPar
                                                    hLen hBufL
                                                    (posBv := BitVec.ofNat 64 pOff)
                                                  dsimp only [Arg.val]; rw [hOnat]
                                                  cases hPar : stepImpSkipParens raw pOff with
                                                  | none =>
                                                    simp only [stepImpOptOffBv, stepImpErr]
                                                    sym => fsteps_nogrp; ftactic =>
                                                    rw [hLoopAtRec] at hPost
                                                    simp [recRes, siIndexRecRes, siIndexAfterRec,
                                                      beq_eq_false_iff_ne.mpr hNe40, hKw, hSw,
                                                        hPar] at hPost
                                                    exact hPost ws ml hWsL hml
                                                  | some pEn =>
                                                    simp only [stepImpOptOffBv]
                                                    have hPb := stepImpSkipParens_bounds hPar
                                                    have hPne := si_bv64_ofNat_ne_err hPb.2 hMax
                                                    have hPnat := si_bv64_ofNat_toNat (n :=
                                                        pEn) (by omega)
                                                    sym => fsteps_nogrp; ftactic =>
                                                    refine ⟨rfl, by rw [hKnat]; exact hKlt,
                                                      by rw [hOnat]; omega,
                                                        by rw [hOnat, hPnat]; omega,
                                                      by rw [hPnat]; exact hPb.2, ?_⟩
                                                    rw [hKnat, hOnat, hPnat]
                                                    simp [recRes, siIndexRecRes,
                                                      beq_eq_false_iff_ne.mpr hNe40, hKw, hSw, hPar]
                      · ftactic =>
                        rw [hAnat, hd0]
                        change ((raw.length - pA) * 2 + 0) < (raw.length - p.toNat) * 2 + 1
                        omega
                      · ftactic =>
                        -- Not '#': exit loop (dn := 1)
                        have hNe35 : stepImpByteAt raw pA ≠ 35 := by
                          intro heq; apply (by assumption : ¬ BitVec.setWidth 64 _ = 35)
                          apply BitVec.eq_of_toNat_eq
                          rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)]; exact heq
                        refine ⟨ws, hWsL, hml, by rw [hAnat]; exact hAb.2, hCntLe, hSort,
                          Or.inr rfl, fun h => absurd h (by decide),
                          fun _ => by rw [hAnat]; exact si_idx_not_hash (hE0 hd0) hW hAlt hNe35⟩
            · ftactic =>
              have hd1 : dn = 1 := hDn.resolve_left (by assumption)
              exact wp_trailer_chain hMatch hSkipWs hLen hMax hPLe hWsL hml hRo
                (hE1 hd1) hPost
    · intro Jchk hJchk
      sym =>
        fsteps_nogrp
        all_goals (ftactic =>
          first
          | exact rfl
          | (exfalso; exact hEntsNe (by c0_grind) (by assumption)))

#assert_std3 wp_call_stepimp_insert_ent
#assert_std3 brep_stepimp_insert_ent_wp
#assert_std3 brep_stepimp_index_entities_wp

end LeanQbe.T.Examples.BRep.Proofs
