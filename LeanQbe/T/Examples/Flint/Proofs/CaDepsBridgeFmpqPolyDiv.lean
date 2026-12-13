/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyAlg
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeFmpqPolyBase
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# `CaDeps` Bridges for FLINT `fmpq_poly` Division & Remainder (`divrem`, `rem`)

Discharges `fmpq_poly_divrem` (`q = 0`, `r ≠ 0`, `FmpqPolyReads`) and `fmpq_poly_rem`
(`fmpqPolyRemCapReadsSpec` and `CaDeps.fmpqPolyRemSpec` for `r ≠ 0#64`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## 1. `fmpq_poly_divrem` (`q = 0`, `r ≠ 0`) & `fmpq_poly_rem` Specs & Helpers -/

@[expose] public section

/-- Capacity-and-domain-preserving `fmpq_poly_divrem(ctx, 0, r, a, b)` with `r ≠ 0#64`,
aliasing-safe for `r = a`, and reading `a` (if `r ≠ a`) and `b` via `FmpqPolyReads`. -/
def fmpqPolyDivremNullQCapReadsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, q, r, a, b, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
      (allocR : Nat) (dR : BitVec 64 → Prop) (R : Mem 64 → Prop),
      q = 0#64 ∧ r ≠ 0#64 ∧ st.Wf ∧ ar.Wf ∧ B ≠ [] ∧
      (CaPolyCtxPtrs ctx pool arena st ar ⋆
       (if r = a then WithDom (FmpqPolyAtCap st r A allocR) dR
        else WithDom (FmpqPolySlotCap r allocR) dR) ⋆
       (fun mR => (r ≠ a → FmpqPolyReads st mR a A) ∧ FmpqPolyReads st mR b B ∧ R mR)) m ∧
      let needR := if A.length < B.length then A.length else B.length - 1
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocR' : Nat)
        (dR' : BitVec 64 → Prop) (rem : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dR dR' →
        (needR ≤ allocR → ar' = ar ∧ dR' = dR ∧ allocR' = allocR) →
        (rc = 1#64 → (∃ qp : FmpqPoly, qPolyDivremSpec qp rem A B) →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
           WithDom (FmpqPolyAtCap st' r rem allocR') dR' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
           WithDom (FmpqPolySlotCap r allocR') dR' ⋆ R) m' → Q (0#64, ()) m')

/-- Capacity-and-domain-preserving `fmpq_poly_rem(ctx, r, a, b)` (all `r`, `FmpqPolyReads`). -/
def fmpqPolyRemCapReadsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctx, r, a, b, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
      (allocR : Nat) (dR : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ B ≠ [] ∧
      (CaPolyCtxPtrs ctx pool arena st ar ⋆
       (if r = a then WithDom (FmpqPolyAtCap st r A allocR) dR
        else WithDom (FmpqPolySlotCap r allocR) dR) ⋆
       (fun mR => (r ≠ a → FmpqPolyReads st mR a A) ∧ FmpqPolyReads st mR b B ∧ R mR)) m ∧
      let needR := if A.length < B.length then A.length else B.length - 1
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocR' : Nat)
        (dR' : BitVec 64 → Prop) (rem : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dR dR' →
        (needR ≤ allocR → ar' = ar ∧ dR' = dR ∧ allocR' = allocR) →
        (rc = 1#64 → (∃ qp : FmpqPoly, qPolyDivremSpec qp rem A B) →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
           WithDom (FmpqPolyAtCap st' r rem allocR') dR' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
           WithDom (FmpqPolySlotCap r allocR') dR' ⋆ R) m' → Q (0#64, ()) m')

end

private theorem ca_divrem_lt_spec {A B : FmpqPoly}
    (hBne : B ≠ []) (hnA : qPolyIsNormal A) (hnB : qPolyIsNormal B) (hlt : A.length < B.length) :
    qPolyDivremSpec [] A A B := by
  refine ⟨by rw [← hnB]; exact hBne, qPolyIsNormal_nil, hnA, Or.inr (by rw [← hnB]; exact hlt), ?_⟩
  rw [← hnA, ← hnB]
  apply qPoly_eq_of_normal_evalC hnA (qPolyIsNormal_add _ _)
  intro z; rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_nil]
  simp only [cMul_eq, cAdd_eq]; grind

private theorem ca_divrem_list_set_getD {α : Type} [Inhabited α] {xs : List α} {idx t : Nat}
    {v d : α} (hidx : idx < xs.length) :
    (xs.set idx v).getD t d = if t = idx then v else xs.getD t d := by
  by_cases ht : t < xs.length
  · rw [list_getD_lt (by simp; exact ht), list_getD_lt ht]
    by_cases heq : t = idx
    · subst heq; simp
    · simp [heq, List.getElem_set_ne (Ne.symm heq)]
  · have hne : t ≠ idx := by omega
    rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; simp [hne]

private theorem ca_divrem_init_inv {csA csB : FmpzPoly} {lenQ : Nat}
    (hBne : csB ≠ []) (hle : csB.length ≤ csA.length) (hQ : lenQ = csA.length - csB.length + 1) :
    zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) 0) csA =
      zPolyAdd (zPolyMul (List.replicate lenQ (0 : Int)) csB) csA ∧
    (∀ t, lenQ + csB.length - 1 ≤ t → csA.getD t 0 = 0) ∧
    (∀ t, t < lenQ → (List.replicate lenQ (0 : Int)).getD t 0 = 0) := by
  have hBpos : 1 ≤ csB.length := by
    cases csB with | nil => exact absurd rfl hBne | cons _ _ => simp
  have h0 : zPolyNormalise (List.replicate lenQ 0) = [] := by
    apply zPoly_eq_of_normal_getD (zPolyIsNormal_normalise _) (by rfl : zPolyIsNormal [])
    intro t; rw [zPolyNormalise_getD]
    by_cases ht : t < lenQ
    · rw [list_getD_lt (by rw [List.length_replicate]; exact ht), List.getElem_replicate]; rfl
    · rw [list_getD_eq_zero_of_le (by rw [List.length_replicate]; omega)]; rfl
  refine ⟨?_, fun t ht => list_getD_eq_zero_of_le (by omega), fun t ht => by
      rw [list_getD_lt (by rw [List.length_replicate]; exact ht), List.getElem_replicate]⟩
  apply zPoly_eq_of_normal_evalC (zPolyIsNormal_scale _ _) (zPolyIsNormal_add _ _)
  intro z; rw [evalZPolyComplex_scale, evalZPolyComplex_add, evalZPolyComplex_mul,
    ← evalZPolyComplex_normalise (List.replicate lenQ 0), h0]
  change CComplex.ofRat ((1 : Int) : Rat) * evalZPolyComplex csA z =
    (0 : CComplex) * evalZPolyComplex csB z + evalZPolyComplex csA z; grind

private theorem ca_divrem_c0_inv {csA csB wZ qZ : FmpzPoly} {k steps : Nat}
    (hkLt : k < qZ.length) (hBpos : 1 ≤ csB.length)
    (hc0 : wZ.getD (k + csB.length - 1) 0 = 0)
    (hInv : zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps) csA =
      zPolyAdd (zPolyMul qZ csB) wZ)
    (hwDeg : ∀ t, k + csB.length ≤ t → wZ.getD t 0 = 0)
    (hqLow : ∀ t, t < k + 1 → qZ.getD t 0 = 0) :
    zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps) csA =
      zPolyAdd (zPolyMul (qZ.set k 0) csB) wZ ∧
    (∀ t, k + csB.length - 1 ≤ t → wZ.getD t 0 = 0) ∧
    (∀ t, t < k → (qZ.set k 0).getD t 0 = 0) := by
  have hqEq : qZ.set k 0 = qZ := by
    apply List.ext_getElem (by simp); intro t ht1 ht2
    by_cases hteq : t = k
    · subst hteq; simp only [List.getElem_set_self]
      have := hqLow t (by omega); rw [list_getD_lt ht2] at this; exact this.symm
    · exact List.getElem_set_ne (Ne.symm hteq) _
  rw [hqEq]; refine ⟨hInv, fun t ht => ?_, fun t ht => hqLow t (by omega)⟩
  by_cases hteq : t = k + csB.length - 1
  · subst hteq; exact hc0
  · exact hwDeg t (by omega)

private theorem ca_divrem_trim_eq {bufZ : FmpzPoly} {sd : Int} {rlen : Nat}
    (hzero : ∀ t, rlen ≤ t → bufZ.getD t 0 = 0) :
    qPolyNormalise ((bufZ.take rlen).map fun c : Int => (c : Rat) / (sd : Rat)) =
      qPolyNormalise (bufZ.map fun c : Int => (c : Rat) / (sd : Rat)) := by
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_normalise _)
  intro t; rw [qPolyNormalise_getD, qPolyNormalise_getD, qPolyDivMap_getD, qPolyDivMap_getD]
  by_cases ht : t < rlen
  · by_cases htb : t < bufZ.length
    · rw [list_getD_lt (by simp; omega), list_getD_lt htb, List.getElem_take]
    · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]
  · rw [list_getD_eq_zero_of_le (by simp; omega), hzero t (by omega)]

private theorem ca_divrem_cnz_step_inv {csA csB wZ wZ3 qZ qZ2 : FmpzPoly}
    {lenA lenQ k steps : Nat}
    (hBpos : 1 ≤ csB.length) (hAle : csB.length ≤ lenA) (hQdef : lenQ = lenA - csB.length + 1)
    (hkLt : k < lenQ) (hwZL : wZ.length = lenA) (hwZ3L : wZ3.length = lenA)
    (hqZL : qZ.length = lenQ) (hqZ2L : qZ2.length = lenQ)
    (hInv : zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps) csA =
      zPolyAdd (zPolyMul qZ csB) wZ)
    (hwDeg : ∀ t, (k + 1) + csB.length - 1 ≤ t → wZ.getD t 0 = 0)
    (hqLow : ∀ t, t < k + 1 → qZ.getD t 0 = 0)
    (hq2Get : ∀ t, t < lenQ → qZ2.getD t 0 =
      if k < t then qZ.getD t 0 * csB.getD (csB.length - 1) 0
      else if t = k then wZ.getD (k + csB.length - 1) 0 else 0)
    (hw3Get : ∀ t, t < lenA → wZ3.getD t 0 =
      if t < k then wZ.getD t 0 * csB.getD (csB.length - 1) 0
      else if t < k + csB.length - 1 then
        wZ.getD t 0 * csB.getD (csB.length - 1) 0 -
          wZ.getD (k + csB.length - 1) 0 * csB.getD (t - k) 0
      else 0) :
    zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) (steps + 1)) csA =
      zPolyAdd (zPolyMul qZ2 csB) wZ3 ∧
    (∀ t, k + csB.length - 1 ≤ t → wZ3.getD t 0 = 0) ∧
    (∀ t, t < k → qZ2.getD t 0 = 0) := by
  have hBne : csB ≠ [] := by cases csB with | nil => simp at hBpos | cons _ _ => simp
  have hInvN := qPolyDivrem_step (csA := csA) (csB := csB) (qOld := qZ) (qNew := qZ2)
    (wOld := wZ) (wNew := wZ3) (k := k) (steps := steps) hBne rfl hInv
    (fun t ht => hwDeg t (by omega)) (fun t ht => hqLow t (by omega))
    (fun t => by
      by_cases htq : t < lenQ
      · rw [hq2Get t htq]; by_cases h1 : t = k; subst h1; simp; simp [h1]
      · rw [list_getD_eq_zero_of_le (by omega : qZ2.length ≤ t),
          list_getD_eq_zero_of_le (by omega : qZ.length ≤ t)]
        simp [show t ≠ k by omega])
    (fun t => by
      by_cases hta : t < lenA
      · exact hw3Get t hta
      · rw [list_getD_eq_zero_of_le (by omega : wZ3.length ≤ t)]
        simp [show ¬ t < k by omega, show ¬ t < k + csB.length - 1 by omega])
  refine ⟨hInvN, fun t ht => ?_, fun t ht => ?_⟩
  · by_cases hta : t < lenA
    · rw [hw3Get t hta]; simp [show ¬ t < k by omega, show ¬ t < k + csB.length - 1 by omega]
    · exact list_getD_eq_zero_of_le (by omega)
  · rw [hq2Get t (by omega)]; simp [show ¬ k < t by omega, show t ≠ k by omega]

private theorem ca_divrem_alloc1 {arena w : BitVec 64} {ar : ArenaState} {lenA : Nat}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (harWf : ar.Wf) (hlenPos : 1 ≤ lenA) (hlenLt : lenA < 2 ^ 58)
    (hwRes : (w = 0#64 ∧ (FlintArenaAt arena ar.clearRetired ⋆ R) m1) ∨
      (w = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top ∧ w ≠ 0#64 ∧
       8 * lenA ≤ ar.clearRetired.cap - ar.clearRetired.top ∧
       (ar.clearRetired.bump (8 * lenA)).Wf ∧
       ar.clearRetired.Extends (ar.clearRetired.bump (8 * lenA)) ∧
       (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA)) ⋆ region w (8 * lenA) ⋆ R) m1)) :
    ∃ (ar1 : ArenaState) (dW : BitVec 64 → Prop),
      ar1.Wf ∧ ar1.bufPtr = ar.bufPtr ∧ ar1.cap = ar.cap ∧ ar.top ≤ ar1.top ∧
      ar1.retired = (fun _ => False) ∧
      (∀ k, dW k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k) ∧
      (w ≠ 0#64 → w = ar.bufPtr + BitVec.ofNat 64 ar.top ∧
        ar1 = ar.clearRetired.bump (8 * lenA) ∧ 8 * lenA ≤ ar.cap - ar.top) ∧
      (FlintArenaAt arena ar1 ⋆ MemDom dW ⋆ R) m1 := by
  rcases hwRes with ⟨rfl, hm1⟩ | ⟨hwEq, hwNe, hwLe, hwf1, _, hm1⟩
  · refine ⟨ar.clearRetired, fun _ => False, ArenaState.Wf.clearRetired harWf, rfl, rfl,
      Nat.le_refl _, rfl, fun k => by simp [ArenaState.clearRetired, inRange],
      fun h => absurd rfl h, by rw [memDom_empty]; framecalc using hm1⟩
  · refine ⟨ar.clearRetired.bump (8 * lenA), inRange w (8 * lenA), hwf1, rfl, rfl,
      Nat.le_add_right _ _, rfl,
      fun k => by rw [hwEq]; simp [ArenaState.clearRetired, ArenaState.bump],
      fun _ => ⟨hwEq, rfl, hwLe⟩, ?_⟩
    rw [← region_eq_memDom (by omega)]; framecalc using hm1

private theorem ca_divrem_alloc2 {arena w qbuf : BitVec 64} {ar ar1 : ArenaState}
    {lenA lenQ : Nat} {dW : BitVec 64 → Prop} {R : Mem 64 → Prop} {m2 : Mem 64}
    (harWf : ar.Wf) (har1Wf : ar1.Wf) (hlenLt : lenA < 2 ^ 58 ∧ lenQ < 2 ^ 58)
    (hbuf1 : ar1.bufPtr = ar.bufPtr) (hcap1 : ar1.cap = ar.cap) (htop1 : ar.top ≤ ar1.top)
    (hret1 : ar1.retired = fun _ => False)
    (hdW : ∀ k, dW k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hwOk : w ≠ 0#64 → w = ar.bufPtr + BitVec.ofNat 64 ar.top ∧
      ar1 = ar.clearRetired.bump (8 * lenA) ∧ 8 * lenA ≤ ar.cap - ar.top)
    (hqRes : (qbuf = 0#64 ∧ (FlintArenaAt arena ar1 ⋆ (MemDom dW ⋆ R)) m2) ∨
      (qbuf = ar1.bufPtr + BitVec.ofNat 64 ar1.top ∧ qbuf ≠ 0#64 ∧
       8 * lenQ ≤ ar1.cap - ar1.top ∧ (ar1.bump (8 * lenQ)).Wf ∧
       ar1.Extends (ar1.bump (8 * lenQ)) ∧
       (FlintArenaAt arena (ar1.bump (8 * lenQ)) ⋆ region qbuf (8 * lenQ) ⋆ (MemDom dW ⋆ R)) m2)) :
    ∃ (ar2 : ArenaState) (dQbuf : BitVec 64 → Prop),
      ar2.Wf ∧ ar2.bufPtr = ar.bufPtr ∧ ar2.cap = ar.cap ∧ ar.top ≤ ar2.top ∧
      ar2.retired = (fun _ => False) ∧
      (∀ k, (dW k ∨ dQbuf k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar2.top - ar.top) k) ∧
      (w ≠ 0#64 → qbuf ≠ 0#64 →
        w = ar.bufPtr + BitVec.ofNat 64 ar.top ∧
        qbuf = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * lenA) ∧
        ar2 = ar.clearRetired.bump (8 * lenA + 8 * lenQ) ∧
        8 * lenA + 8 * lenQ ≤ ar.cap - ar.top ∧
        (∀ k, dW k ↔ inRange w (8 * lenA) k) ∧ (∀ k, dQbuf k ↔ inRange qbuf (8 * lenQ) k)) ∧
      (FlintArenaAt arena ar2 ⋆ MemDom dW ⋆ MemDom dQbuf ⋆ R) m2 := by
  rcases hqRes with ⟨rfl, hm2⟩ | ⟨hqEq, hqNe, hleQ, hwf2, _, hm2⟩
  · refine ⟨ar1, fun _ => False, har1Wf, hbuf1, hcap1, htop1, hret1,
      fun k => by simp only [or_false]; exact hdW k, fun _ h => absurd rfl h,
      by rw [memDom_empty]; framecalc using hm2⟩
  · refine ⟨ar1.bump (8 * lenQ), inRange qbuf (8 * lenQ), hwf2, hbuf1, hcap1, by
      dsimp [ArenaState.bump]; omega, hret1, fun k => ?_, fun hwNe _ => ?_, ?_⟩
    · have hfit : (ar1.top - ar.top) + 8 * lenQ ≤ 2 ^ 64 := by
        have := harWf.2.1; have := har1Wf.1; omega
      rw [hdW k, hqEq, hbuf1]
      have hptr : ar.bufPtr + BitVec.ofNat 64 ar1.top =
          ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 (ar1.top - ar.top) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [hptr, ← inRange_add_iff hfit]
      dsimp only [ArenaState.bump]
      rw [show (ar1.top - ar.top) + 8 * lenQ = ar1.top + 8 * lenQ - ar.top by omega]
    · obtain ⟨hwEq, rfl, hleW⟩ := hwOk hwNe
      have hbEq : (ar.clearRetired.bump (8 * lenA)).bump (8 * lenQ) =
          ar.clearRetired.bump (8 * lenA + 8 * lenQ) := by simp [ArenaState.bump, Nat.add_assoc]
      refine ⟨hwEq, by rw [hqEq]; rfl, hbEq,
        by dsimp [ArenaState.bump, ArenaState.clearRetired] at hleQ; omega,
        fun k => by rw [hdW k, hwEq]; simp [ArenaState.bump, ArenaState.clearRetired],
        fun _ => Iff.rfl⟩
    · rw [← region_eq_memDom (by omega)]; framecalc using hm2

private theorem ca_divrem_release_both {arena w qbuf : BitVec 64} {ar : ArenaState}
    {lenA lenQ : Nat} {wWs qWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (har2Wf : (ar.clearRetired.bump (8 * lenA + 8 * lenQ)).Wf)
    (hwEq : w = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hqEq : qbuf = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * lenA))
    (hfit : 8 * lenA + 8 * lenQ ≤ 2 ^ 64) (hwL : wWs.length = lenA) (hqL : qWs.length = lenQ)
    (hm : (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆ MemDom ar.retired ⋆
      array64 w wWs ⋆ array64 qbuf qWs ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 : (array64 w wWs ⋆ (array64 qbuf qWs ⋆
      (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
       MemDom ar.retired ⋆ R))) m := by framecalc using hm
  have h2 : (MemDom (inRange w (8 * lenA)) ⋆
      (array64 qbuf qWs ⋆ (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
       MemDom ar.retired ⋆ R))) m :=
    sep_mono (P' := MemDom (inRange w (8 * lenA))) (fun _ ha =>
      region_to_memDom (by omega) (by rw [← hwL]; exact array64_to_region (by omega) ha)) h1
  have h3 : (MemDom (inRange qbuf (8 * lenQ)) ⋆ (MemDom (inRange w (8 * lenA)) ⋆
      (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
       MemDom ar.retired ⋆ R))) m :=
    sep_mono (P' := MemDom (inRange qbuf (8 * lenQ))) (fun _ ha =>
      region_to_memDom (by omega) (by rw [← hqL]; exact array64_to_region (by omega) ha))
      (by framecalc using h2 : (array64 qbuf qWs ⋆ _) m)
  have hmM := memDom_merge (by framecalc using h3 :
    (MemDom (inRange w (8 * lenA)) ⋆ MemDom (inRange qbuf (8 * lenQ)) ⋆ _) m)
  exact arena_release_frame (ar0 := ar) (arF := ar.clearRetired.bump (8 * lenA + 8 * lenQ))
    (dDead := fun k => inRange w (8 * lenA) k ∨ inRange qbuf (8 * lenQ) k)
    har2Wf rfl rfl (Nat.le_add_right _ _) (fun k => by
      have hptr : qbuf = w + BitVec.ofNat 64 (8 * lenA) := by
        rw [hqEq, hwEq, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hptr, ← inRange_add_iff hfit, hwEq]; simp [ArenaState.clearRetired, ArenaState.bump])
    (by framecalc using hmM)

private theorem ca_divrem_absorb_left {arena w qbuf : BitVec 64} {ar : ArenaState}
    {lenA lenQ : Nat} {dR dR' dRLeft : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (harWf : ar.Wf) (hleBoth : 8 * lenA + 8 * lenQ ≤ ar.cap - ar.top)
    (hwEq : w = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hqEq : qbuf = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * lenA))
    (hRCons : ∀ k, (dR' k ∨ dRLeft k) ↔ (dR k ∨ inRange w (8 * lenA) k))
    (hm : (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆ MemDom ar.retired ⋆
      MemDom (inRange qbuf (8 * lenQ)) ⋆ MemDom dRLeft ⋆ R) m) :
    let ar' :=
      (ar.bump (8 * lenA + 8 * lenQ)).retire (fun k => inRange qbuf (8 * lenQ) k ∨ dRLeft k)
    ar'.Wf ∧ ar.Extends ar' ∧ ar.Conserves ar' dR dR' ∧ (FlintArenaAt arena ar' ⋆ R) m := by
  intro ar'
  have hmM := memDom_merge
    (by framecalc using hm : (MemDom (inRange qbuf (8 * lenQ)) ⋆ MemDom dRLeft ⋆ _) m)
  have hmRet : (FlintArenaAt arena (ar.bump (8 * lenA + 8 * lenQ)) ⋆
      MemDom (fun k => inRange qbuf (8 * lenQ) k ∨ dRLeft k) ⋆ R) m := by
    have h1 : (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
        MemDom ar.retired ⋆
        (MemDom (fun k => inRange qbuf (8 * lenQ) k ∨ dRLeft k) ⋆ R)) m := by framecalc using hmM
    unfold FlintArenaAt at h1 ⊢; dsimp [ArenaState.clearRetired, ArenaState.bump] at h1 ⊢
    rw [memDom_empty] at h1; framecalc using h1
  have hAbs := arena_absorb_memDom hmRet
  refine ⟨ArenaState.Wf.retire (ArenaState.Wf.bump harWf hleBoth (by omega)),
    ArenaState.Extends.trans (ArenaState.Extends.bump ar _) (ArenaState.Extends.retire _ _),
    fun k => ?_, hAbs⟩
  have hfit : 8 * lenA + 8 * lenQ ≤ 2 ^ 64 := by have := harWf.2.1; omega
  have hptr : qbuf = w + BitVec.ofNat 64 (8 * lenA) := by
    rw [hqEq, hwEq, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hdlt : ar.Delta ar' k ↔ inRange w (8 * lenA) k ∨ inRange qbuf (8 * lenQ) k := by
    rw [hptr, ← inRange_add_iff hfit, hwEq]; simp [ar', ArenaState.Delta, ArenaState.retire,
      ArenaState.bump]
  have hrk := hRCons k
  dsimp only [ar', ArenaState.retire, ArenaState.bump] at hdlt ⊢
  grind

/-! ## 2. Modular `divrem` (`q = 0`) Sub-Block WP Lemmas -/

private abbrev caDivremScaleArrExpr (pool arena savedTop buf lim fac : Val i64)
    (kNext : Val i64 → Expr Val Cont [i64]) (idx0Arg : Arg Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
    caCmp CmpOp.ult (Arg.var p.fst) (Arg.var lim) fun pc =>
    Expr.jnz (Arg.var pc)
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        caOff p.fst 1 fun p1 => Expr.jump Js.fst (Arg.var p1, ())) Blocks.nil) fun Jn =>
       caLdIdx buf p.fst fun ld =>
       caCmp CmpOp.ne (Arg.var ld) (Arg.imm 1) fun pnz =>
       Expr.jnz (Arg.var pnz)
         (caLdIdx buf p.fst fun ld2 =>
          caCall1 [i64, i64, i64] "bi_mul" (Arg.var pool, Arg.var ld2, Arg.var fac, ()) fun r =>
          caCmp CmpOp.eq (Arg.var r) (Arg.imm 0) fun poom =>
          Expr.jnz (Arg.var poom) (caAbort arena savedTop)
            (caStIdx r buf p.fst (Expr.jump Jn.fst ())))
         (Expr.jump Jn.fst ()))
      (kNext p.fst)) Blocks.nil) fun Js => Expr.jump Js.fst (idx0Arg, ())

private theorem ca_divrem_scale_arr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    {pool arena savedTop buf lim fac : Val i64} {idx0Arg : Arg Val i64}
    {st0 : PoolState} {facZ : Int} {bufLen : Nat}
    {arrH0 : List (BitVec 64)} {arrZ0 : FmpzPoly} {R : Mem 64 → Prop} {m0 : Mem 64}
    {kNext : Val i64 → Expr Val Cont [i64]}
    (hwf0 : st0.Wf) (hfac : BigInt.Denotes st0 fac facZ)
    (hlo : idx0Arg.val.toNat ≤ lim.toNat) (hhi : lim.toNat ≤ bufLen) (hlt : bufLen < 2 ^ 58)
    (hHlen : arrH0.length = bufLen) (hZlen : arrZ0.length = bufLen)
    (hden0 : BigIntListDenotes st0 arrH0 arrZ0)
    (hm0 : (BiPool.At pool st0 ⋆ array64 buf arrH0 ⋆ R) m0)
    (hFail : ∀ {stF : PoolState} {arrHF : List (BitVec 64)} {mF : Mem 64},
      stF.Wf → st0.Extends stF → arrHF.length = bufLen →
      (BiPool.At pool stF ⋆ array64 buf arrHF ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop))
    (hNext : ∀ (stE : PoolState) (arrHE : List (BitVec 64)) (arrZE : FmpzPoly) (idxE : Val i64)
      (mE : Mem 64),
      stE.Wf → st0.Extends stE → idxE.toNat = lim.toNat →
      arrHE.length = bufLen → arrZE.length = bufLen → BigIntListDenotes stE arrHE arrZE →
      (∀ t, t < bufLen → arrZE.getD t 0 =
        if idx0Arg.val.toNat ≤ t ∧ t < lim.toNat then arrZ0.getD t 0 * facZ else arrZ0.getD t 0) →
      (BiPool.At pool stE ⋆ array64 buf arrHE ⋆ R) mE → wp Γ Q X (kNext idxE) mE) :
    wp Γ Q X (caDivremScaleArrExpr pool arena savedTop buf lim fac kNext idx0Arg) m0 := by
  let idx0 := idx0Arg.val
  dsimp only [caDivremScaleArrExpr, caOp2, caCmp, caOff, caIdx, caAbort, caLdIdx, caStIdx, caCall1]
  fwhile_vars (μ := fun idx => lim.toNat - idx.toNat)
    (inv := fun idx mi =>
      ∃ (sti : PoolState) (arrHi : List (BitVec 64)) (arrZi : FmpzPoly),
        sti.Wf ∧ st0.Extends sti ∧ idx0.toNat ≤ idx.toNat ∧ idx.toNat ≤ lim.toNat ∧
        arrHi.length = bufLen ∧ arrZi.length = bufLen ∧ BigIntListDenotes sti arrHi arrZi ∧
        (∀ t, t < bufLen → arrZi.getD t 0 =
          if idx0.toNat ≤ t ∧ t < idx.toNat then arrZ0.getD t 0 * facZ else arrZ0.getD t 0) ∧
        (BiPool.At pool sti ⋆ array64 buf arrHi ⋆ R) mi)
  · rintro ⟨sti, arrHi, arrZi, hwfI, hExt0I, hilo, hihi, hHL, hZL, hdenI, hgetI, hmi⟩
    fbranch hilt hige
    · have hiLt : idx.toNat < arrHi.length := by omega
      have hcurDen : BigInt.Denotes sti (arrHi[idx.toNat]'hiLt) (arrZ0.getD idx.toNat 0) := by
        have h1 := BigIntListDenotes.getElem hdenI idx.toNat hiLt (by omega)
        have h2 := hgetI idx.toNat (by omega)
        simp only [show ¬ (idx0.toNat ≤ idx.toNat ∧ idx.toNat < idx.toNat) by omega,
          ↓reduceIte] at h2
        rw [← list_getD_lt (by omega : idx.toNat < arrZi.length), h2] at h1; exact h1
      have hi1 := ca_bv_succ_toNat (x := idx) (by omega)
      refine wp_join_state0 (α := Unit) (fun _ mN =>
        ∃ (stN : PoolState) (arrHN : List (BitVec 64)) (arrZN : FmpzPoly),
          stN.Wf ∧ st0.Extends stN ∧ arrHN.length = bufLen ∧ arrZN.length = bufLen ∧
          BigIntListDenotes stN arrHN arrZN ∧
          (∀ t, t < bufLen → arrZN.getD t 0 =
            if idx0.toNat ≤ t ∧ t < idx.toNat + 1 then arrZ0.getD t 0 * facZ else arrZ0.getD t 0) ∧
          (BiPool.At pool stN ⋆ array64 buf arrHN ⋆ R) mN)
        (fun _ _ mN ⟨stN, arrHN, arrZN, hwfN, hExt0N, hHNL, hZNL, hdenN, hgetN, hmN⟩ => by
          wp_unfold
          exact hBack (idx + 1#64) mN (by omega) ⟨stN, arrHN, arrZN, hwfN, hExt0N, by omega,
            by omega, hHNL, hZNL, hdenN, by simpa [hi1] using hgetN, hmN⟩)
        (fun Jn hJn => ?_)
      wp_unfold
      refine ⟨arrHi[idx.toNat]'hiLt, qp_array64_load_idx hiLt (by framecalc using hmi), ?_⟩
      fbranch hnz hz
      · refine ⟨arrHi[idx.toNat]'hiLt, qp_array64_load_idx hiLt (by framecalc using hmi), ?_⟩
        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
        refine ⟨sti, arrZ0.getD idx.toNat 0, facZ, _, hwfI, hcurDen,
          BigInt.Denotes.mono hExt0I hfac, by framecalc using hmi, ?_⟩
        dsimp only; intro scH st1 m1 hwf1 hExtI1 hscRes hm1
        have hExt01 := PoolState.Extends.trans hExt0I hExtI1
        fbranch hoom hok
        · obtain ⟨hstT, hret⟩ := hFail (mF := m1) hwf1 hExt01 hHL (by framecalc using hm1)
          wp_unfold; exact ⟨hstT, hret⟩
        have hscDen := hscRes.resolve_left hok
        obtain ⟨hstA, hm2⟩ := qp_array64_store_idx (i := idx) (v := scH) hiLt
          (by framecalc using hm1 : (array64 buf arrHi ⋆ _) m1)
        wp_unfold; refine ⟨hstA, hJn () _ ⟨st1, arrHi.set idx.toNat scH,
          arrZi.set idx.toNat (arrZ0.getD idx.toNat 0 * facZ), hwf1, hExt01, by simp [hHL],
          by simp [hZL], qp_mul_set_denotes hExtI1 hdenI hscDen (by omega), fun t ht => ?_,
          by framecalc using hm2⟩⟩
        rw [ca_divrem_list_set_getD (by omega)]; by_cases hteq : t = idx.toNat
        · subst hteq; split <;> split <;> omega
        · simp only [hteq, ↓reduceIte, hgetI t ht]; congr 1; grind
      · have h0 : arrZ0.getD idx.toNat 0 = 0 := (BigInt.Denotes.eq_one_iff hcurDen).mp hz
        refine hJn () mi ⟨sti, arrHi, arrZi, hwfI, hExt0I, hHL, hZL, hdenI, fun t ht => ?_, hmi⟩
        rw [hgetI t ht]; by_cases hteq : t = idx.toNat
        · subst hteq; split <;> split <;> first | omega | (rw [h0, Int.zero_mul])
        · congr 1; grind
    · exact hNext sti arrHi arrZi idx mi hwfI hExt0I (by omega) hHL hZL hdenI
        (by simpa [show idx.toNat = lim.toNat by omega] using hgetI) hmi
  · wp_unfold
    exact hJ idx0 m0 ⟨st0, arrH0, arrZ0, hwf0, PoolState.Extends.refl st0, Nat.le_refl _, hlo,
      hHlen, hZlen, hden0, fun t _ => by
        simp only [show ¬ (idx0.toNat ≤ t ∧ t < idx0.toNat) by omega, ↓reduceIte], hm0⟩

private abbrev caDivremWLoop2Expr (pool arena savedTop w b lenB lb k' c steps : Val i64)
    (Jstep : Cont [i64, i64]) (i0 : Val i64) : Expr Val Cont [i64] :=
  let ab := caAbort arena savedTop
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
    caOp2 (OpCode.add i64) (Arg.var k') (Arg.var lenB) fun p1 =>
    caOp2 (OpCode.sub i64) (Arg.var p1) (Arg.imm 1) fun p2 =>
    caCmp CmpOp.ult (Arg.var p.fst) (Arg.var p2) fun pc =>
    Expr.jnz (Arg.var pc)
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun (pt1 : Val i64 × Unit) =>
        caCmp CmpOp.eq (Arg.var pt1.fst) (Arg.imm 0) fun po1 => Expr.jnz (Arg.var po1) ab
          (Expr.load i64 (Arg.var b) fun cB =>
           caOp2 (OpCode.sub i64) (Arg.var p.fst) (Arg.var k') fun pd =>
           caLdIdx cB pd fun bi =>
           Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun (pt2 : Val i64 × Unit) =>
             caCmp CmpOp.eq (Arg.var pt2.fst) (Arg.imm 0) fun po2 => Expr.jnz (Arg.var po2) ab
               (caCall1 [i64, i64, i64] "bi_sub"
                  (Arg.var pool, Arg.var pt1.fst, Arg.var pt2.fst, ()) fun d =>
                caCmp CmpOp.eq (Arg.var d) (Arg.imm 0) fun po3 => Expr.jnz (Arg.var po3) ab
                  (caStIdx d w p.fst (caOff p.fst 1 fun pn => Expr.jump Js.fst (Arg.var pn, ())))))
             Blocks.nil) fun Jt2 =>
           caCmp CmpOp.eq (Arg.var bi) (Arg.imm 1) fun pb0 =>
           Expr.jnz (Arg.var pb0) (Expr.jump Jt2.fst (Arg.imm 1, ()))
             (caCall1 [i64, i64, i64] "bi_mul" (Arg.var pool, Arg.var c, Arg.var bi, ()) fun m2 =>
              Expr.jump Jt2.fst (Arg.var m2, ())))) Blocks.nil) fun Jt1 =>
       caLdIdx w p.fst fun wi =>
       caCmp CmpOp.eq (Arg.var wi) (Arg.imm 1) fun pw0 =>
       Expr.jnz (Arg.var pw0) (Expr.jump Jt1.fst (Arg.imm 1, ()))
         (caLdIdx w p.fst fun wi2 =>
          caCall1 [i64, i64, i64] "bi_mul" (Arg.var pool, Arg.var wi2, Arg.var lb, ()) fun m1 =>
          Expr.jump Jt1.fst (Arg.var m1, ())))
      (caOp2 (OpCode.add i64) (Arg.var k') (Arg.var lenB) fun pe1 =>
       caOp2 (OpCode.sub i64) (Arg.var pe1) (Arg.imm 1) fun pe2 =>
       caIdx w pe2 fun pe4 => Expr.store (t := i64) (Arg.imm 1) (Arg.var pe4)
         (caOff steps 1 fun pst => Expr.jump Jstep (Arg.var p.fst, Arg.var pst, ()))))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var i0, ())

private theorem ca_divrem_wloop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "bi_mul" biMulOomSpec) (hSub : Γ.Has "bi_sub" biSubOomSpec)
    {pool arena savedTop w b cB lb k' c steps i0 : Val i64} {Jstep : Cont [i64, i64]}
    {st st0 : PoolState} {csB wZ wZ0 : FmpzPoly} {lenA : Nat}
    {wH0 : List (BitVec 64)} {R : Mem 64 → Prop} {mR m0 : Mem 64}
    (hwf0 : st0.Wf) (hExtInit : st.Extends st0)
    (hBpos : 1 ≤ csB.length) (hltA : lenA < 2 ^ 58) (hkb : k'.toNat + csB.length ≤ lenA)
    (hi0Eq : i0.toNat = k'.toNat)
    (hlb : BigInt.Denotes st0 lb (csB.getD (csB.length - 1) 0))
    (hc : BigInt.Denotes st0 c (wZ.getD (k'.toNat + csB.length - 1) 0))
    (hldCB : loadVal mR i64 b = some cB)
    (hldBi : ∀ (j : BitVec 64) (hj : j.toNat < csB.length),
      ∃ h : BitVec 64, loadVal mR i64 (cB + j * 8#64) = some h ∧
        BigInt.Denotes st h (csB[j.toNat]'hj))
    (hwH0L : wH0.length = lenA) (hwZ0L : wZ0.length = lenA) (hwZL : wZ.length = lenA)
    (hwDen0 : BigIntListDenotes st0 wH0 wZ0)
    (hwGet0 : ∀ t, t < lenA → wZ0.getD t 0 =
      if t < k'.toNat then wZ.getD t 0 * csB.getD (csB.length - 1) 0 else wZ.getD t 0)
    (hwDeg0 : ∀ t, k'.toNat + csB.length ≤ t → wZ.getD t 0 = 0)
    (hm0 : (BiPool.At pool st0 ⋆ array64 w wH0 ⋆ R ⋆ Eq mR) m0)
    (hFail : ∀ {stF : PoolState} {wHF : List (BitVec 64)} {mF : Mem 64},
      stF.Wf → st0.Extends stF → wHF.length = lenA →
      (BiPool.At pool stF ⋆ array64 w wHF ⋆ R ⋆ Eq mR) mF →
      storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop))
    (hDone : ∀ (st2 : PoolState) (wH3 : List (BitVec 64)) (wZ3 : FmpzPoly) (iEnd : Val i64)
      (mEnd : Mem 64),
      st2.Wf → st0.Extends st2 → wH3.length = lenA → wZ3.length = lenA →
      BigIntListDenotes st2 wH3 wZ3 →
      (∀ t, t < lenA → wZ3.getD t 0 =
        if t < k'.toNat then wZ.getD t 0 * csB.getD (csB.length - 1) 0
        else if t < k'.toNat + csB.length - 1 then
          wZ.getD t 0 * csB.getD (csB.length - 1) 0 -
            wZ.getD (k'.toNat + csB.length - 1) 0 * csB.getD (t - k'.toNat) 0
        else 0) →
      (BiPool.At pool st2 ⋆ array64 w wH3 ⋆ R ⋆ Eq mR) mEnd →
      Jstep (iEnd, steps + 1#64, ()) mEnd) :
    wp Γ Q X (caDivremWLoop2Expr pool arena savedTop w b (BitVec.ofNat 64 csB.length) lb k' c
      steps Jstep i0) m0 := by
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlimN : (k' + BitVec.ofNat 64 csB.length - 1).toNat = k'.toNat + csB.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_add, hlbNat, Nat.mod_eq_of_lt (by omega)]
        change 1 ≤ _; omega),
      BitVec.toNat_add, hlbNat, Nat.mod_eq_of_lt (by omega)]; rfl
  dsimp only [caDivremWLoop2Expr, caOp2, caCmp, caOff, caIdx, caAbort, caLdIdx, caStIdx, caCall1]
  fwhile_vars (μ := fun i => (k'.toNat + csB.length - 1) - i.toNat)
    (inv := fun i mi =>
      ∃ (sti : PoolState) (wHi : List (BitVec 64)) (wZi : FmpzPoly),
        sti.Wf ∧ st0.Extends sti ∧ k'.toNat ≤ i.toNat ∧ i.toNat ≤ k'.toNat + csB.length - 1 ∧
        wHi.length = lenA ∧ wZi.length = lenA ∧ BigIntListDenotes sti wHi wZi ∧
        (∀ t, t < lenA → wZi.getD t 0 =
          if t < k'.toNat then wZ.getD t 0 * csB.getD (csB.length - 1) 0
          else if t < i.toNat then
            wZ.getD t 0 * csB.getD (csB.length - 1) 0 -
              wZ.getD (k'.toNat + csB.length - 1) 0 * csB.getD (t - k'.toNat) 0
          else wZ.getD t 0) ∧
        (BiPool.At pool sti ⋆ array64 w wHi ⋆ R ⋆ Eq mR) mi)
  · rintro ⟨sti, wHi, wZi, hwfI, hExt0I, hgeK, hleLim, hwHiL, hwZiL, hwDenI, hwGetI, hmi⟩
    fbranch hilt hige
    · rw [hlimN] at hilt
      have hiLt : i.toNat < wHi.length := by omega
      have hwiDen : BigInt.Denotes sti (wHi[i.toNat]'hiLt) (wZ.getD i.toNat 0) := by
        have h1 := BigIntListDenotes.getElem hwDenI i.toNat hiLt (by omega)
        have h2 := hwGetI i.toNat (by omega)
        simp only [show ¬ i.toNat < k'.toNat by omega, Nat.lt_irrefl, ↓reduceIte] at h2
        rw [← list_getD_lt (by omega : i.toNat < wZi.length), h2] at h1; exact h1
      have hsubN : (i - k').toNat = i.toNat - k'.toNat :=
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hgeK)
      have hsubLt : (i - k').toNat < csB.length := by rw [hsubN]; omega
      refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun t1H m1 =>
        ∃ st1 : PoolState, st1.Wf ∧ sti.Extends st1 ∧
          (t1H = 0#64 ∨ BigInt.Denotes st1 t1H (wZ.getD i.toNat 0 * csB.getD (csB.length - 1) 0)) ∧
          (BiPool.At pool st1 ⋆ array64 w wHi ⋆ R ⋆ Eq mR) m1)
        (fun _ t1H m1 ⟨st1, hwf1, hExtI1, ht1Res, hm1⟩ => ?_) (fun Jt1 hJt1 => ?_)
      · have hExt01 := PoolState.Extends.trans hExt0I hExtI1
        wp_unfold; fbranch ht1Oom ht1Ok
        · exact hFail hwf1 hExt01 hwHiL hm1
        have ht1Den := ht1Res.resolve_left ht1Ok
        obtain ⟨biH, hldBiM, hbiDen0⟩ := hldBi (i - k') hsubLt
        have hbiDen : BigInt.Denotes st1 biH (csB.getD (i.toNat - k'.toNat) 0) := by
          rw [list_getD_lt (by omega : i.toNat - k'.toNat < csB.length)]
          have h1 := BigInt.Denotes.mono (PoolState.Extends.trans hExtInit hExt01) hbiDen0
          simpa [hsubN] using h1
        refine ⟨cB, qp_eq_loadVal hldCB (by framecalc using hm1 : (_ ⋆ Eq mR) m1),
          biH, qp_eq_loadVal hldBiM (by framecalc using hm1 : (_ ⋆ Eq mR) m1), ?_⟩
        refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun t2H m2 =>
          ∃ st2 : PoolState, st2.Wf ∧ st1.Extends st2 ∧
            (t2H = 0#64 ∨ BigInt.Denotes st2 t2H
              (wZ.getD (k'.toNat + csB.length - 1) 0 * csB.getD (i.toNat - k'.toNat) 0)) ∧
            (BiPool.At pool st2 ⋆ array64 w wHi ⋆ R ⋆ Eq mR) m2)
          (fun _ t2H m2 ⟨st2, hwf2, hExt12, ht2Res, hm2⟩ => ?_) (fun Jt2 hJt2 => ?_)
        · have hExt02 := PoolState.Extends.trans hExt01 hExt12
          wp_unfold; fbranch ht2Oom ht2Ok
          · exact hFail hwf2 hExt02 hwHiL hm2
          have ht2Den := ht2Res.resolve_left ht2Ok
          refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
          refine ⟨st2, wZ.getD i.toNat 0 * csB.getD (csB.length - 1) 0,
            wZ.getD (k'.toNat + csB.length - 1) 0 * csB.getD (i.toNat - k'.toNat) 0, _,
            hwf2, BigInt.Denotes.mono hExt12 ht1Den, ht2Den, by framecalc using hm2, ?_⟩
          dsimp only; intro diffH st3 m3 hwf3 hExt23 hdiffRes hm3
          have hExt03 := PoolState.Extends.trans hExt02 hExt23
          have hExtI3 := PoolState.Extends.trans hExtI1 (PoolState.Extends.trans hExt12 hExt23)
          fbranch hdOom hdOk
          · obtain ⟨hstT, hret⟩ := hFail (mF := m3) hwf3 hExt03 hwHiL (by framecalc using hm3)
            wp_unfold; exact ⟨hstT, hret⟩
          have hdiffDen := hdiffRes.resolve_left hdOk
          obtain ⟨hstW, hm4⟩ := qp_array64_store_idx (i := i) (v := diffH) hiLt
            (by framecalc using hm3 : (array64 w wHi ⋆ _) m3)
          have hi1 := ca_bv_succ_toNat (x := i) (by omega)
          wp_unfold; refine ⟨hstW, hBack (i + 1#64) _ (by omega) ⟨st3, wHi.set i.toNat diffH,
            wZi.set i.toNat (wZ.getD i.toNat 0 * csB.getD (csB.length - 1) 0 -
              wZ.getD (k'.toNat + csB.length - 1) 0 * csB.getD (i.toNat - k'.toNat) 0),
            hwf3, hExt03, by omega, by omega, by simp [hwHiL], by simp [hwZiL],
            qp_mul_set_denotes hExtI3 hwDenI hdiffDen (by omega), fun t ht => ?_,
            by framecalc using hm4⟩⟩
          rw [ca_divrem_list_set_getD (by omega), hi1]
          by_cases hteq : t = i.toNat
          · subst hteq; simp [show ¬ i.toNat < k'.toNat by omega]
          · simp only [hteq, ↓reduceIte, hwGetI t ht]; congr 1
            by_cases hc : t < i.toNat
            · simp only [hc, show t < i.toNat + 1 by omega, ↓reduceIte]
            · simp only [hc, show ¬ t < i.toNat + 1 by omega, ↓reduceIte]
        · fbranch hbi0 hbiNz
          · have hb0 : csB.getD (i.toNat - k'.toNat) 0 = 0 :=
              (BigInt.Denotes.eq_one_iff hbiDen).mp hbi0
            exact hJt2 1#64 m1 ⟨st1, hwf1, PoolState.Extends.refl st1,
              Or.inr (by rw [hb0, Int.mul_zero]; exact BigInt.Denotes.zero st1), hm1⟩
          · refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, wZ.getD (k'.toNat + csB.length - 1) 0, csB.getD (i.toNat - k'.toNat) 0, _,
              hwf1, BigInt.Denotes.mono hExt01 hc, hbiDen, by framecalc using hm1, ?_⟩
            dsimp only; intro m2H st2 m2 hwf2 hExt12 hm2Res hm2
            exact hJt2 m2H m2 ⟨st2, hwf2, hExt12, hm2Res, by framecalc using hm2⟩
      · wp_unfold; refine ⟨wHi[i.toNat]'hiLt, qp_array64_load_idx hiLt (by framecalc using hmi), ?_⟩
        fbranch hwi0 hwiNz
        · have hw0 : wZ.getD i.toNat 0 = 0 := (BigInt.Denotes.eq_one_iff hwiDen).mp hwi0
          exact hJt1 1#64 mi ⟨sti, hwfI, PoolState.Extends.refl sti,
            Or.inr (by rw [hw0, Int.zero_mul]; exact BigInt.Denotes.zero sti), hmi⟩
        · refine ⟨wHi[i.toNat]'hiLt, qp_array64_load_idx hiLt (by framecalc using hmi), ?_⟩
          refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
          refine ⟨sti, wZ.getD i.toNat 0, csB.getD (csB.length - 1) 0, _, hwfI, hwiDen,
            BigInt.Denotes.mono hExt0I hlb, by framecalc using hmi, ?_⟩
          dsimp only; intro m1H st1 m1 hwf1 hExtI1 hm1Res hm1
          exact hJt1 m1H m1 ⟨st1, hwf1, hExtI1, hm1Res, by framecalc using hm1⟩
    · rw [hlimN] at hige
      have hiEq : i.toNat = k'.toNat + csB.length - 1 := by omega
      have htopLt : (k' + BitVec.ofNat 64 csB.length - 1).toNat < wHi.length := by rw [hlimN]; omega
      obtain ⟨hstTop, hmEnd⟩ := qp_array64_store_idx (i := k' + BitVec.ofNat 64 csB.length - 1)
        (v := 1#64) htopLt (by framecalc using hmi : (array64 w wHi ⋆ _) mi)
      wp_unfold
      refine ⟨hstTop, hDone sti (wHi.set (k' + BitVec.ofNat 64 csB.length - 1).toNat 1#64)
        (wZi.set (k'.toNat + csB.length - 1) 0) i _ hwfI hExt0I (by simp [hwHiL]) (by simp [hwZiL])
        (by
          rw [hlimN]
          exact qp_mul_set_denotes (PoolState.Extends.refl sti) hwDenI
            (BigInt.Denotes.zero sti) (by omega))
        (fun t ht => ?_) (by framecalc using hmEnd)⟩
      rw [ca_divrem_list_set_getD (by omega)]
      by_cases hteq : t = k'.toNat + csB.length - 1
      · subst hteq; simp [show ¬ k'.toNat + csB.length - 1 < k'.toNat by omega]
      · simp only [hteq, ↓reduceIte, hwGetI t ht, hiEq]
        by_cases h1 : t < k'.toNat
        · simp [h1]
        · by_cases h2 : t < k'.toNat + csB.length - 1
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte]; exact hwDeg0 t (by omega)
  · wp_unfold
    exact hJ i0 m0 ⟨st0, wH0, wZ0, hwf0, PoolState.Extends.refl st0, by omega, by omega,
      hwH0L, hwZ0L, hwDen0, fun t ht => by
        rw [hwGet0 t ht]; by_cases h1 : t < k'.toNat
        · simp [h1]
        · simp [h1, show ¬ t < i0.toNat by omega], hm0⟩

private abbrev caDivremTrimExpr (buf : Val i64) (kNext : Val i64 → Expr Val Cont [i64])
    (len0 : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun pl =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => kNext pl.fst) Blocks.nil) fun Jt =>
    caCmp CmpOp.ugt (Arg.var pl.fst) (Arg.imm 0) fun ppos =>
    Expr.jnz (Arg.var ppos)
      (caOp2 (OpCode.sub i64) (Arg.var pl.fst) (Arg.imm 1) fun pm1 =>
       caLdIdx buf pm1 fun lc =>
       caCmp CmpOp.eq (Arg.var lc) (Arg.imm 1) fun pz =>
       Expr.jnz (Arg.var pz)
         (caOp2 (OpCode.sub i64) (Arg.var pl.fst) (Arg.imm 1) fun pm1' =>
          Expr.jump Js.fst (Arg.var pm1', ()))
         (Expr.jump Jt.fst ()))
      (Expr.jump Jt.fst ())) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var len0, ())

private theorem ca_divrem_trim_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {buf len0 : Val i64} {st : PoolState} {bufH : List (BitVec 64)} {bufZ : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} {kNext : Val i64 → Expr Val Cont [i64]}
    (hHlen : bufH.length = bufZ.length) (hle : len0.toNat ≤ bufZ.length)
    (hden : BigIntListDenotes st bufH bufZ) (hzero0 : ∀ t, len0.toNat ≤ t → bufZ.getD t 0 = 0)
    (hm : (array64 buf bufH ⋆ R) m)
    (hNext : ∀ l : Val i64, l.toNat ≤ len0.toNat → (∀ t, l.toNat ≤ t → bufZ.getD t 0 = 0) →
      wp Γ Q X (kNext l) m) :
    wp Γ Q X (caDivremTrimExpr buf kNext len0) m := by
  dsimp only [caDivremTrimExpr, caOp2, caCmp, caOff, caIdx, caLdIdx]
  fwhile_vars (μ := fun l => l.toNat)
    (inv := fun l ml => ml = m ∧ l.toNat ≤ len0.toNat ∧ ∀ t, l.toNat ≤ t → bufZ.getD t 0 = 0)
  · rintro ⟨hml, hleL, hz⟩; subst hml
    refine wp_join_state0 (α := Unit) (fun _ ml' => ml' = ml)
      (fun _ _ _ h => h ▸ hNext l hleL hz) (fun Jt hJt => ?_)
    wp_unfold; fbranch hpos h0
    · have hlGt : 0 < l.toNat := hpos
      have hm1 := ca_bv_pred_toNat hlGt
      have hlt : (l - 1#64).toNat < bufH.length := by omega
      refine ⟨bufH[(l - 1#64).toNat]'hlt, qp_array64_load_idx hlt hm, ?_⟩
      fbranch hcz hcnz
      · have hz1 : bufZ.getD (l.toNat - 1) 0 = 0 := by
          have hd := BigIntListDenotes.getElem hden (l.toNat - 1) (by omega) (by omega)
          rw [← list_getD_lt (by omega : l.toNat - 1 < bufZ.length)] at hd
          have h2 : bufH[(l - 1#64).toNat]'hlt = bufH[l.toNat - 1]'(by omega) := by congr 1
          rw [h2] at hcz; exact (BigInt.Denotes.eq_one_iff hd).mp hcz
        exact hBack (l - 1#64) ml (by omega) ⟨rfl, by omega, fun t ht =>
          if h : t = l.toNat - 1 then h ▸ hz1 else hz t (by omega)⟩
      · exact hJt () ml rfl
    · exact hJt () ml rfl
  · wp_unfold; exact hJ len0 m ⟨rfl, Nat.le_refl _, hzero0⟩

private abbrev caDivremCommitRExpr (pool arena savedTop r w lenA lenB sdH i0 kept0 : Val i64) :
    Expr Val Cont [i64] :=
  let fin (kept : Val i64) (retV : Int) :=
    Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm retV, ())) Blocks.nil) fun Jf =>
      caCmp CmpOp.eq (Arg.var kept) (Arg.imm 0) fun pk0 =>
        Expr.jnz (Arg.var pk0) (caStOff savedTop arena 8 (Expr.jump Jf.fst ()))
          (Expr.jump Jf.fst ())
  Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pR => fin pR.snd.fst 1) Blocks.nil)
    fun JrOut =>
    caCmp CmpOp.ne (Arg.var r) (Arg.imm 0) fun pr =>
    Expr.jnz (Arg.var pr)
      (caOp2 (OpCode.sub i64) (Arg.var lenB) (Arg.imm 1) fun pbm1 =>
       caDivremTrimExpr w (fun rl =>
         Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
           Expr.jump JrOut.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun JrIn =>
         caCmp CmpOp.eq (Arg.var rl) (Arg.imm 0) fun pr0 =>
         Expr.jnz (Arg.var pr0)
           (Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero" (Arg.var r, ()) fun _ =>
            Expr.jump JrIn.fst (Arg.var i0, Arg.var kept0, ()))
           (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pk =>
              caCallZ [i64, i64] "fmpq_poly_canonicalise" (Arg.var pool, Arg.var r, ())
                (fin pk.snd.fst 0) (Expr.jump JrIn.fst (Arg.var pk.fst, Arg.var pk.snd.fst, ())))
              Blocks.nil) fun Jc =>
            caLdOff r 24 fun al =>
            caCmp CmpOp.uge (Arg.var al) (Arg.var rl) fun pge =>
            Expr.jnz (Arg.var pge)
              (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun pi =>
                 caCmp CmpOp.ult (Arg.var pi.fst) (Arg.var rl) fun plt =>
                 Expr.jnz (Arg.var plt)
                   (Expr.load i64 (Arg.var r) fun cR =>
                    caIdx cR pi.fst fun pd => caLdIdx w pi.fst fun v =>
                    Expr.store (Arg.var v) (Arg.var pd)
                      (caOff pi.fst 1 fun p1 => Expr.jump Js.fst (Arg.var p1, ())))
                   (caStOff rl r 16 (caStOff sdH r 8
                     (Expr.jump Jc.fst (Arg.var pi.fst, Arg.var kept0, ())))))
                 Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
              (Expr.store (Arg.var w) (Arg.var r) (caStOff lenA r 24 (caStOff rl r 16
                (caStOff sdH r 8 (Expr.jump Jc.fst (Arg.var i0, Arg.imm 1, ())))))))) pbm1)
      (Expr.jump JrOut.fst (Arg.var i0, Arg.var kept0, ()))

private theorem ca_divrem_commit_r_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    {ctx pool arena r w qbuf sdH i0 kept0 : Val i64}
    {st stS : PoolState} {ar : ArenaState} {A B : FmpqPoly} {wZ : FmpzPoly}
    {scaleDen : Int} {lenA lenB lenQ allocR : Nat}
    {dR : BitVec 64 → Prop} {wH : List (BitVec 64)} {R : Mem 64 → Prop} {mR mS : Mem 64}
    (hrNe : r ≠ 0#64) (hkept0 : kept0 = 0#64) (hRmR : R mR)
    (hwfS : stS.Wf) (hExt0S : st.Extends stS) (harWf : ar.Wf)
    (har2Wf : (ar.clearRetired.bump (8 * lenA + 8 * lenQ)).Wf)
    (hwEq : w = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hqEq : qbuf = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * lenA))
    (hleBoth : 8 * lenA + 8 * lenQ ≤ ar.cap - ar.top)
    (hBpos : 1 ≤ lenB) (hAle : lenB ≤ lenA) (hQdef : lenQ = lenA - lenB + 1)
    (hltA : lenA < 2 ^ 58) (hsdNz : scaleDen ≠ 0)
    (hwHL : wH.length = lenA) (hwZL : wZ.length = lenA)
    (hwDen : BigIntListDenotes stS wH wZ)
    (hwDeg : ∀ t, lenB - 1 ≤ t → wZ.getD t 0 = 0)
    (hsdDen : BigInt.Denotes stS sdH scaleDen)
    (hremEx : ∃ Qp : FmpqPoly, qPolyDivremSpec Qp
      (qPolyNormalise (wZ.map fun c : Int => (c : Rat) / (scaleDen : Rat))) A B)
    (hNeed : (if A.length < B.length then A.length else B.length - 1) = lenB - 1)
    (hmS : (BiPool.At pool stS ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
      MemDom ar.retired ⋆ array64 w wH ⋆ MemDom (inRange qbuf (8 * lenQ)) ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ WithDom (FmpqPolySlotCap r allocR) dR ⋆ Eq mR) mS)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocR' : Nat)
      (dR' : BitVec 64 → Prop) (rem : FmpqPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dR dR' →
      ((if A.length < B.length then A.length else B.length - 1) ≤ allocR →
        ar' = ar ∧ dR' = dR ∧ allocR' = allocR) →
      (rc = 1#64 → (∃ qp : FmpqPoly, qPolyDivremSpec qp rem A B) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
         WithDom (FmpqPolyAtCap st' r rem allocR') dR' ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (FmpqPolySlotCap r allocR') dR' ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (caDivremCommitRExpr pool arena (BitVec.ofNat 64 ar.top) r w
      (BitVec.ofNat 64 lenA) (BitVec.ofNat 64 lenB) sdH i0 kept0) mS := by
  subst hkept0
  let Rp := qPolyNormalise (wZ.map fun c : Int => (c : Rat) / (scaleDen : Rat))
  have hlbNat : (BitVec.ofNat 64 lenB).toNat = lenB := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbm1Nat : (BitVec.ofNat 64 lenB - 1).toNat = lenB - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlbNat]; change 1 ≤ lenB; omega), hlbNat]; rfl
  have hfitBoth : 8 * lenA + 8 * lenQ ≤ 2 ^ 64 := by have := harWf.2.1; omega
  have hCovBoth : ∀ k, ((inRange w (8 * lenA) k ∨ inRange qbuf (8 * lenQ) k) ∨
      (ar.clearRetired.bump (8 * lenA + 8 * lenQ)).retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top)
        ((ar.clearRetired.bump (8 * lenA + 8 * lenQ)).top - ar.top) k := fun k => by
    have hptr : qbuf = w + BitVec.ofNat 64 (8 * lenA) := by
      rw [hqEq, hwEq, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hptr, ← inRange_add_iff hfitBoth, hwEq]; simp [ArenaState.clearRetired, ArenaState.bump]
  dsimp only [caDivremCommitRExpr, caOp2, caCmp, caOff, caIdx, caLdOff, caStOff, caLdIdx, caCallZ]
  let ar2 := ar.clearRetired.bump (8 * lenA + 8 * lenQ)
  have hFinish : ∀ (rc : BitVec 64) (retV : Int) (stF : PoolState) (allocR' : Nat)
      (dR' dRLeft : BitVec 64 → Prop) (P : Nat → (BitVec 64 → Prop) → Mem 64 → Prop)
      (kept : BitVec 64) (mF : Mem 64),
      (retV : BitVec 64) = rc → stF.Wf → st.Extends stF →
      (∀ k, (dR' k ∨ dRLeft k) ↔ (dR k ∨ inRange w (8 * lenA) k)) →
      (kept = 0#64 → allocR' = allocR ∧ dR' = dR ∧ dRLeft = inRange w (8 * lenA)) →
      (lenB - 1 ≤ allocR → kept = 0#64) →
      (BiPool.At pool stF ⋆ FlintArenaAt arena ar2 ⋆ MemDom ar.retired ⋆
        MemDom (inRange qbuf (8 * lenQ)) ⋆ MemDom dRLeft ⋆ cell64 ctx pool ⋆
        cell64 (ctx + 8#64) arena ⋆ P allocR' dR' ⋆ Eq mR) mF →
      (∀ arF alF dRF m', arF.Wf → ar.Extends arF → ar.Conserves arF dR dRF →
        ((if A.length < B.length then A.length else B.length - 1) ≤ allocR →
          arF = ar ∧ dRF = dR ∧ alF = allocR) →
        (CaPolyCtxPtrs ctx pool arena stF arF ⋆ P alF dRF ⋆ R) m' → Q (rc, ()) m') →
      wp Γ Q X (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm retV, ())) Blocks.nil) fun Jf =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var kept, Arg.imm 0, ()))
          fun pk0 =>
        Expr.jnz (Arg.var pk0.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
           Expr.store (Arg.var (t := i64) (BitVec.ofNat 64 ar.top)) (Arg.var pt.fst)
             (Expr.jump Jf.fst ()))
          (Expr.jump Jf.fst ())) mF := by
    intro rc retV stF allocR' dR' dRLeft P kept mF hrv _ _ hConsF hk0F hNoRF hmF hPost
    refine wp_join_state0 (α := Unit) (fun _ mf => Q (rc, ()) mf)
      (fun _ _ _ hq => by wp_unfold; simpa [hrv] using hq) (fun Jfin hJfin => ?_)
    fbranch hpk0 hpkNz
    · obtain ⟨hAlEq, hdREq, hdLEq⟩ := hk0F hpk0
      rw [hAlEq, hdREq, hdLEq] at hmF
      have hmM := memDom_merge (by framecalc using hmF :
        (MemDom (inRange w (8 * lenA)) ⋆ MemDom (inRange qbuf (8 * lenQ)) ⋆ _) mF)
      obtain ⟨hstTop, hmRel⟩ := arena_release_frame (ar0 := ar) (arF := ar2)
        (dDead := fun k => inRange w (8 * lenA) k ∨ inRange qbuf (8 * lenQ) k) (m := mF)
        har2Wf rfl rfl (Nat.le_add_right _ _) hCovBoth (by framecalc using hmM)
      have hctx : (CaPolyCtxPtrs ctx pool arena stF ar ⋆ P allocR dR ⋆ Eq mR)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
        unfold CaPolyCtxPtrs; framecalc using hmRel
      wp_unfold; refine ⟨hstTop, hJfin () _ (hPost ar allocR dR _ harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dR)
        (fun _ => ⟨rfl, rfl, rfl⟩) (qp_eq_to_R hRmR (by framecalc using hctx :
          (_ ⋆ Eq mR) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))))⟩
    · obtain ⟨har'Wf, hExtAr', hCons', hmAbs⟩ :=
        ca_divrem_absorb_left (m := mF) harWf hleBoth hwEq hqEq hConsF (by framecalc using hmF)
      let ar' := (ar.bump (8 * lenA + 8 * lenQ)).retire
        (fun k => inRange qbuf (8 * lenQ) k ∨ dRLeft k)
      have hctx : (CaPolyCtxPtrs ctx pool arena stF ar' ⋆ P allocR' dR' ⋆ Eq mR) mF := by
        unfold CaPolyCtxPtrs; framecalc using hmAbs
      exact hJfin () mF (hPost ar' allocR' dR' mF har'Wf hExtAr' hCons'
        (fun h => absurd (hNoRF (by omega)) hpkNz)
        (qp_eq_to_R hRmR (by framecalc using hctx : (_ ⋆ Eq mR) mF)))
  let InvR (p : BitVec 64 × BitVec 64) (mR1 : Mem 64) : Prop :=
    ∃ (stR : PoolState) (allocR' : Nat) (dR' dRLeft : BitVec 64 → Prop),
      (p.2 = 0#64 ∨ p.2 = 1#64) ∧ stR.Wf ∧ st.Extends stR ∧
      (∀ k, (dR' k ∨ dRLeft k) ↔ (dR k ∨ inRange w (8 * lenA) k)) ∧
      (p.2 = 0#64 → allocR' = allocR ∧ dR' = dR ∧ dRLeft = inRange w (8 * lenA)) ∧
      (lenB - 1 ≤ allocR → p.2 = 0#64) ∧
      (BiPool.At pool stR ⋆ FlintArenaAt arena ar2 ⋆ MemDom ar.retired ⋆
       MemDom (inRange qbuf (8 * lenQ)) ⋆ MemDom dRLeft ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ WithDom (FmpqPolyAtCap stR r Rp allocR') dR' ⋆ Eq mR) mR1
  refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ())) InvR
    (fun _ pR mR1 ⟨stR, allocR', dR', dRLeft, _, hwfR, hExt0R, hRCons, hk0, hNoR, hmR1⟩ =>
      hFinish 1#64 1 stR allocR' dR' dRLeft (fun al d => WithDom (FmpqPolyAtCap stR r Rp al) d)
        pR.2 mR1 rfl hwfR hExt0R hRCons hk0 hNoR hmR1
        (fun arF alF dRF m' harF hExtAr hConsAr hNoAr hm' =>
          (hQ 1#64 stR arF alF dRF Rp m' (Or.inr rfl) ⟨hwfR, hExt0R, harF, hExtAr⟩
            hConsAr hNoAr).1 rfl hremEx hm'))
    (fun JrOut hJrOut => ?_)
  fbranch _hrNz hr0
  · wp_unfold
    refine ca_divrem_trim_wp (m := mS) (by omega) (by rw [hbm1Nat, hwZL]; omega) hwDen
      (by rw [hbm1Nat]; exact hwDeg) (by framecalc using hmS) (fun rlen hrle hrz => ?_)
    refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ())) InvR
      (fun _ p mR1 hInv => hJrOut p mR1 hInv) (fun JrIn hJrIn => ?_)
    fbranch hrlen0 hrlenNz
    · have hRp0 : Rp = qPolyZero := by
        have hr0N : rlen.toNat = 0 := bv64_eq_zero_toNat hrlen0
        dsimp only [Rp]; rw [← ca_divrem_trim_eq hrz, hr0N]; rfl
      refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
      refine ⟨stS, allocR, dR, _, hwfS, by framecalc using hmS, ?_⟩
      dsimp only; intro m1 hm1; rw [← hRp0] at hm1
      have hmW : (MemDom (inRange w (8 * lenA)) ⋆ _) m1 :=
        sep_mono (P' := MemDom (inRange w (8 * lenA)))
          (fun _ ha => region_to_memDom (by omega)
            (by rw [← hwHL]; exact array64_to_region (by omega) ha))
          (by framecalc using hm1 : (array64 w wH ⋆ _) m1)
      exact hJrIn (i0, 0#64) m1 ⟨stS, allocR, dR, inRange w (8 * lenA), Or.inl rfl, hwfS,
        hExt0S, fun _ => Iff.rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, by framecalc using hmW⟩
    · have hrlenLe : rlen.toNat ≤ lenA := by rw [hbm1Nat] at hrle; omega
      have hRpEq : qPolyNormalise ((wZ.take rlen.toNat).map fun c : Int =>
          (c : Rat) / (scaleDen : Rat)) = Rp := ca_divrem_trim_eq hrz
      have hrlenBv : rlen = BitVec.ofNat 64 rlen.toNat := BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      obtain ⟨cR0, hdR0, nR0, wsR0, hnR0, hwsR0L, hltR0, hdR0', hflatR⟩ :=
        fmpqPolySlotCap_withDom_unpack
          (by framecalc using hmS : (WithDom (FmpqPolySlotCap r allocR) dR ⋆ _) mS)
      have halRN : (BitVec.ofNat 64 allocR).toNat = allocR := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine wp_join_state (ts := [i64, i64]) (fun pr : BitVec 64 × BitVec 64 => (pr.1, pr.2, ()))
        (fun pr m1 => ∃ (allocR' : Nat) (dR' dRLeft : BitVec 64 → Prop),
          (pr.2 = 0#64 ∨ pr.2 = 1#64) ∧
          (∀ k, (dR' k ∨ dRLeft k) ↔ (dR k ∨ inRange w (8 * lenA) k)) ∧
          (pr.2 = 0#64 → allocR' = allocR ∧ dR' = dR ∧ dRLeft = inRange w (8 * lenA)) ∧
          (rlen.toNat ≤ allocR → pr.2 = 0#64) ∧
          (BiPool.At pool stS ⋆ FlintArenaAt arena ar2 ⋆ MemDom ar.retired ⋆
           MemDom (inRange qbuf (8 * lenQ)) ⋆ MemDom dRLeft ⋆ cell64 ctx pool ⋆
           cell64 (ctx + 8#64) arena ⋆
           WithDom (FmpqPolyRawAtCap stS r (wZ.take rlen.toNat) scaleDen allocR') dR' ⋆ Eq mR) m1)
        (fun _ pr m1 ⟨allocR', dR', dRLeft, hkept', hCons', hk0', hle', hm1⟩ => ?_)
        (fun Jc hJc => ?_)
      · wp_unfold; refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
        refine ⟨stS, wZ.take rlen.toNat, scaleDen, allocR', dR', _, hwfS,
          by framecalc using hm1, ?_⟩
        dsimp only; intro rc stF mF hrc hwfF hExtSF
        have hExt0F := PoolState.Extends.trans hExt0S hExtSF
        constructor
        · intro _ hmF; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [hRpEq] at hmF
          exact hJrIn pr mF ⟨stF, allocR', dR', dRLeft, hkept', hwfF, hExt0F, hCons', hk0',
            fun h => hle' (by rw [hbm1Nat] at hrle; omega), by framecalc using hmF⟩
        · intro _ hmF; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          exact hFinish 0#64 0 stF allocR' dR' dRLeft (fun al d => WithDom (FmpqPolySlotCap r al) d)
            pr.2 mF rfl hwfF hExt0F hCons' hk0' (fun h => hle' (by rw [hbm1Nat] at hrle; omega))
            (by framecalc using hmF)
            (fun arF alF dRF m' harF hExtAr hConsAr hNoAr hm' =>
              (hQ 0#64 stF arF alF dRF [] m' (Or.inl rfl) ⟨hwfF, hExt0F, harF, hExtAr⟩
                hConsAr hNoAr).2 rfl hm')
      · wp_unfold; refine ⟨BitVec.ofNat 64 allocR, loadVal_cell64 (by framecalc using hflatR), ?_⟩
        fbranch hge hlt
        · rw [halRN] at hge
          fwhile_vars (μ := fun i => rlen.toNat - i.toNat)
            (inv := fun i mi => ∃ wsK : List (BitVec 64),
              i.toNat ≤ rlen.toNat ∧ wsK.length = allocR ∧ wsK.take i.toNat = wH.take i.toNat ∧
              (BiPool.At pool stS ⋆ FlintArenaAt arena ar2 ⋆ MemDom ar.retired ⋆
               MemDom (inRange qbuf (8 * lenQ)) ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               cell64 r cR0 ⋆ cell64 (r + 8#64) hdR0 ⋆ cell64 (r + 16#64) (BitVec.ofNat 64 nR0) ⋆
               cell64 (r + 24#64) (BitVec.ofNat 64 allocR) ⋆
               array64 cR0 wsK ⋆ array64 w wH ⋆ Eq mR) mi)
          · rintro ⟨wsK, hile, hwsKL, htk, hmi⟩
            fbranch hilt hige
            · have hiLt : i.toNat < wH.length := by omega
              obtain ⟨hstC, hmi1⟩ := qp_array64_store_idx (i := i) (v := wH[i.toNat]'hiLt)
                (by omega) (by framecalc using hmi : (array64 cR0 wsK ⋆ _) mi)
              have hi1 := ca_bv_succ_toNat (x := i) (by omega)
              wp_unfold; refine ⟨cR0, loadVal_cell64 (by framecalc using hmi),
                wH[i.toNat]'hiLt, qp_array64_load_idx hiLt (by framecalc using hmi), hstC,
                hBack (i + 1#64) _ (by omega) ⟨wsK.set i.toNat (wH[i.toNat]'hiLt), by omega,
                  by simp [hwsKL], by rw [hi1]; exact qp_mul_take_set_ca (by omega) hiLt htk,
                  by framecalc using hmi1⟩⟩
            · have hiEq : i.toNat = rlen.toNat := by omega
              rw [hiEq] at htk
              let m1 := storeMem mi i64 (r + 16#64) rlen
              let m2 := storeMem m1 i64 (r + 8#64) sdH
              obtain ⟨hstL, hmi1⟩ := store_cell64 rlen
                (by framecalc using hmi : (cell64 (r + 16#64) (BitVec.ofNat 64 nR0) ⋆ _) mi)
              change (_ ⋆ _) m1 at hmi1
              obtain ⟨hstD, hmi2⟩ := store_cell64 sdH
                (by framecalc using hmi1 : (cell64 (r + 8#64) hdR0 ⋆ _) m1)
              change (_ ⋆ _) m2 at hmi2
              have hsplit : wsK = wsK.take rlen.toNat ++ wsK.drop rlen.toNat :=
                (List.take_append_drop rlen.toNat wsK).symm
              have hpack : (WithDom (FmpqPolyRawAtCap stS r (wZ.take rlen.toNat) scaleDen allocR)
                  dR ⋆ (BiPool.At pool stS ⋆ FlintArenaAt arena ar2 ⋆ MemDom ar.retired ⋆
                  MemDom (inRange qbuf (8 * lenQ)) ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                  array64 w wH ⋆ Eq mR)) m2 :=
                fmpqPolyRawAtCap_withDom_pack (hs := wsK.take rlen.toNat)
                  (tail := wsK.drop rlen.toNat) hsdNz
                  (by rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)])
                  (by simp [hwsKL]; omega) hltR0
                  (by rw [htk]; exact BigIntListDenotes.take rlen.toNat hwDen) hsdDen hdR0'
                  (by rw [← hsplit, List.length_take_of_le (by omega), ← hrlenBv];
                      framecalc using hmi2)
              have hmW : (MemDom (inRange w (8 * lenA)) ⋆ _) m2 :=
                sep_mono (P' := MemDom (inRange w (8 * lenA)))
                  (fun _ ha => region_to_memDom (by omega)
                    (by rw [← hwHL]; exact array64_to_region (by omega) ha))
                  (by framecalc using hpack : (array64 w wH ⋆ _) m2)
              dsimp only [m2, m1] at hmW
              wp_unfold; refine ⟨hstL, hstD, hJc (i, 0#64) _ ⟨allocR, dR, inRange w (8 * lenA),
                Or.inl rfl, fun _ => Iff.rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl,
                by framecalc using hmW⟩⟩
          · wp_unfold; exact hJ 0#64 mS ⟨wsR0, Nat.zero_le _, hwsR0L, rfl,
              by framecalc using hflatR⟩
        · rw [halRN] at hlt
          let m1 := storeMem mS i64 r w
          let m2 := storeMem m1 i64 (r + 24#64) (BitVec.ofNat 64 lenA)
          let m3 := storeMem m2 i64 (r + 16#64) rlen
          let m4 := storeMem m3 i64 (r + 8#64) sdH
          obtain ⟨hstC, hm1s⟩ := store_cell64 w (by framecalc using hflatR : (cell64 r cR0 ⋆ _) mS)
          change (_ ⋆ _) m1 at hm1s
          obtain ⟨hstA, hm2s⟩ := store_cell64 (BitVec.ofNat 64 lenA)
            (by framecalc using hm1s : (cell64 (r + 24#64) (BitVec.ofNat 64 allocR) ⋆ _) m1)
          change (_ ⋆ _) m2 at hm2s
          obtain ⟨hstL, hm3s⟩ := store_cell64 rlen
            (by framecalc using hm2s : (cell64 (r + 16#64) (BitVec.ofNat 64 nR0) ⋆ _) m2)
          change (_ ⋆ _) m3 at hm3s
          obtain ⟨hstD, hm4s⟩ := store_cell64 sdH
            (by framecalc using hm3s : (cell64 (r + 8#64) hdR0 ⋆ _) m3)
          change (_ ⋆ _) m4 at hm4s
          have hsplit : wH = wH.take rlen.toNat ++ wH.drop rlen.toNat :=
            (List.take_append_drop rlen.toNat wH).symm
          let dNew : BitVec 64 → Prop := fun k => inRange r 32 k ∨ inRange w (8 * lenA) k
          let dLeft : BitVec 64 → Prop := inRange cR0 (8 * allocR)
          have hpack : (WithDom (FmpqPolyRawAtCap stS r (wZ.take rlen.toNat) scaleDen lenA) dNew ⋆
              (BiPool.At pool stS ⋆ FlintArenaAt arena ar2 ⋆ MemDom ar.retired ⋆
               MemDom (inRange qbuf (8 * lenQ)) ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               array64 cR0 wsR0 ⋆ Eq mR)) m4 :=
            fmpqPolyRawAtCap_withDom_pack (hs := wH.take rlen.toNat) (tail := wH.drop rlen.toNat)
              hsdNz (by rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)])
              (by simp [hwHL]; omega) hltA (BigIntListDenotes.take rlen.toNat hwDen) hsdDen
              (fun _ => Iff.rfl)
              (by rw [← hsplit, List.length_take_of_le (by omega), ← hrlenBv]; framecalc using hm4s)
          have hmOld : (MemDom dLeft ⋆ _) m4 :=
            sep_mono (P' := MemDom dLeft) (fun _ ha => region_to_memDom (by omega)
                (by rw [← hwsR0L]; exact array64_to_region (by omega) ha))
              (by framecalc using hpack : (array64 cR0 wsR0 ⋆ _) m4)
          dsimp only [m4, m3, m2, m1] at hmOld
          refine ⟨hstC, hstA, hstL, hstD, hJc (i0, 1#64) _ ⟨lenA, dNew, dLeft, Or.inr rfl,
            fun k => by have := hdR0' k; dsimp only [dNew, dLeft]; grind,
            fun h => absurd h (by dsimp only; decide), fun h => absurd h (by omega),
            by framecalc using hmOld⟩⟩
  · exact absurd hr0 hrNe

private abbrev caDivremCnzStepExpr (pool arena savedTop w qbuf b lenB lenQ lb k' c steps : Val i64)
    (Jstep : Cont [i64, i64]) : Expr Val Cont [i64] :=
  caDivremScaleArrExpr pool arena savedTop qbuf lenQ lb (fun _ =>
    caStIdx c qbuf k' (caDivremScaleArrExpr pool arena savedTop w k' lb
      (fun iEnd => caDivremWLoop2Expr pool arena savedTop w b lenB lb k' c steps Jstep iEnd)
      (Arg.imm 0))) (Arg.var (k' + 1#64))

private theorem ca_divrem_cnz_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "bi_mul" biMulOomSpec) (hSub : Γ.Has "bi_sub" biSubOomSpec)
    {pool arena savedTop w qbuf b cB lb k' c steps : Val i64} {Jstep : Cont [i64, i64]}
    {st stl : PoolState} {csA csB wZ qZ : FmpzPoly} {lenA lenQ : Nat}
    {wH qH : List (BitVec 64)} {Rbg : Mem 64 → Prop} {mR ml : Mem 64}
    (hwfL : stl.Wf) (hExt0L : st.Extends stl)
    (hBpos : 1 ≤ csB.length) (hAle : csB.length ≤ lenA) (hQdef : lenQ = lenA - csB.length + 1)
    (hltA : lenA < 2 ^ 58) (hk'Lt : k'.toNat < lenQ) (hstK : steps.toNat + (k'.toNat + 1) ≤ lenQ)
    (hwHL : wH.length = lenA) (hqHL : qH.length = lenQ)
    (hwZL : wZ.length = lenA) (hqZL : qZ.length = lenQ)
    (hwDenL : BigIntListDenotes stl wH wZ) (hqDenL : BigIntListDenotes stl qH qZ)
    (hlbDen : BigInt.Denotes st lb (csB.getD (csB.length - 1) 0))
    (hcDen : BigInt.Denotes stl c (wZ.getD (k'.toNat + csB.length - 1) 0))
    (hldCB : loadVal mR i64 b = some cB)
    (hldBi : ∀ (j : BitVec 64) (hj : j.toNat < csB.length),
      ∃ h : BitVec 64, loadVal mR i64 (cB + j * 8#64) = some h ∧
        BigInt.Denotes st h (csB[j.toNat]'hj))
    (hInvL : zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps.toNat) csA =
      zPolyAdd (zPolyMul qZ csB) wZ)
    (hwDegL : ∀ t, (k'.toNat + 1) + csB.length - 1 ≤ t → wZ.getD t 0 = 0)
    (hqLowL : ∀ t, t < k'.toNat + 1 → qZ.getD t 0 = 0)
    (hml : (BiPool.At pool stl ⋆ array64 w wH ⋆ array64 qbuf qH ⋆ Rbg ⋆ Eq mR) ml)
    (hFailBg : ∀ {stF : PoolState} {wWs qWs : List (BitVec 64)} {mF : Mem 64},
      stF.Wf → st.Extends stF → wWs.length = lenA → qWs.length = lenQ →
      (BiPool.At pool stF ⋆ array64 w wWs ⋆ array64 qbuf qWs ⋆ Rbg ⋆ Eq mR) mF →
      storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop))
    (hJstep : ∀ (p : BitVec 64 × BitVec 64) (m' : Mem 64),
      (∃ (st2 : PoolState) (wH3 qH2 : List (BitVec 64)) (wZ3 qZ2 : FmpzPoly),
        st2.Wf ∧ st.Extends st2 ∧ k'.toNat ≤ lenQ ∧ p.2.toNat + k'.toNat ≤ lenQ ∧
        wH3.length = lenA ∧ qH2.length = lenQ ∧ wZ3.length = lenA ∧ qZ2.length = lenQ ∧
        BigIntListDenotes st2 wH3 wZ3 ∧ BigIntListDenotes st2 qH2 qZ2 ∧
        zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) p.2.toNat) csA =
          zPolyAdd (zPolyMul qZ2 csB) wZ3 ∧
        (∀ t, k'.toNat + csB.length - 1 ≤ t → wZ3.getD t 0 = 0) ∧
        (∀ t, t < k'.toNat → qZ2.getD t 0 = 0) ∧
        (BiPool.At pool st2 ⋆ array64 w wH3 ⋆ array64 qbuf qH2 ⋆ Rbg ⋆ Eq mR) m') →
      Jstep (p.1, p.2, ()) m') :
    wp Γ Q X (caDivremCnzStepExpr pool arena savedTop w qbuf b (BitVec.ofNat 64 csB.length)
      (BitVec.ofNat 64 lenQ) lb k' c steps Jstep) ml := by
  have hk1N : (k' + 1#64).toNat = k'.toNat + 1 := ca_bv_succ_toNat (by omega)
  have hlenQNat : (BitVec.ofNat 64 lenQ).toNat = lenQ := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [caDivremCnzStepExpr, caStIdx, caIdx, caOp2]
  refine ca_divrem_scale_arr_wp hMul (m0 := ml) hwfL (BigInt.Denotes.mono hExt0L hlbDen)
    (by dsimp only [Arg.val]; rw [hk1N, hlenQNat]; omega)
    (by rw [hlenQNat]; exact Nat.le_refl _) (by omega) hqHL hqZL hqDenL (by framecalc using hml)
    (fun hwfF hExtLF hqFL hmF => hFailBg hwfF (PoolState.Extends.trans hExt0L hExtLF)
      hwHL hqFL (by framecalc using hmF))
    (fun stj qHj qZj _ mj hwfJ hExtLJ _ hqHjL hqZjL hqDenJ hqGetJ hmj => ?_)
  obtain ⟨hstQk, hmj1⟩ := qp_array64_store_idx (i := k') (v := c) (by omega)
    (by framecalc using hmj : (array64 qbuf qHj ⋆ _) mj)
  let qH2 := qHj.set k'.toNat c
  let qZ2 := qZj.set k'.toNat (wZ.getD (k'.toNat + csB.length - 1) 0)
  have hqDen2 : BigIntListDenotes stj qH2 qZ2 :=
    qp_mul_set_denotes (PoolState.Extends.refl stj) hqDenJ
      (BigInt.Denotes.mono hExtLJ hcDen) (by omega)
  have hq2Get : ∀ t, t < lenQ → qZ2.getD t 0 =
      if k'.toNat < t then qZ.getD t 0 * csB.getD (csB.length - 1) 0
      else if t = k'.toNat then wZ.getD (k'.toNat + csB.length - 1) 0 else 0 := by
    intro t ht; dsimp only [qZ2]; rw [ca_divrem_list_set_getD (by omega)]
    by_cases hteq : t = k'.toNat
    · subst hteq; simp
    · simp only [hteq, ↓reduceIte, hqGetJ t ht, Arg.val, hk1N, hlenQNat]
      by_cases hgt : k'.toNat < t
      · simp [hgt, show k'.toNat + 1 ≤ t by omega, ht]
      · simp [hgt, show ¬ k'.toNat + 1 ≤ t by omega]; exact hqLowL t (by omega)
  wp_unfold; refine ⟨hstQk, ?_⟩
  have hExt0J := PoolState.Extends.trans hExt0L hExtLJ
  refine ca_divrem_scale_arr_wp hMul (m0 := storeMem mj i64 (qbuf + k' * 8#64) c) hwfJ
    (BigInt.Denotes.mono hExt0J hlbDen) (Nat.zero_le _) (by omega) hltA hwHL hwZL
    (BigIntListDenotes.mono hExtLJ hwDenL) (by framecalc using hmj1)
    (fun hwfF hExtJF hwFL hmF => hFailBg (qWs := qH2) hwfF
      (PoolState.Extends.trans hExt0J hExtJF) hwFL (by simp [qH2, hqHjL])
      (by framecalc using hmF))
    (fun sti wHi wZi iEnd mi hwfI hExtJI hiEnd hwHiL hwZiL hwDenI hwGetI hmi => ?_)
  have hExt0I := PoolState.Extends.trans hExt0J hExtJI
  have hst1 := ca_bv_succ_toNat (x := steps) (by omega)
  refine ca_divrem_wloop2_wp hMul hSub (m0 := mi) hwfI hExt0I hBpos hltA (by omega) hiEnd
    (BigInt.Denotes.mono hExt0I hlbDen)
    (BigInt.Denotes.mono (PoolState.Extends.trans hExtLJ hExtJI) hcDen)
    hldCB hldBi hwHiL hwZiL hwZL hwDenI (fun t ht => by simpa using hwGetI t ht)
    (fun t ht => hwDegL t (by omega)) (by framecalc using hmi)
    (fun hwfF hExtIF hwFL hmF => hFailBg (qWs := qH2) hwfF
      (PoolState.Extends.trans hExt0I hExtIF) hwFL (by simp [qH2, hqHjL])
      (by framecalc using hmF))
    (fun st2 wH3 wZ3 iEnd2 mEnd hwf2 hExtI2 hwH3L hwZ3L hwDen3 hw3Get hmEnd => ?_)
  obtain ⟨hInvN, hwDegN, hqLowN⟩ := ca_divrem_cnz_step_inv hBpos hAle hQdef (by omega) hwZL hwZ3L
    hqZL (by simp [qZ2, hqZjL]) hInvL hwDegL hqLowL hq2Get hw3Get
  exact hJstep (iEnd2, steps + 1#64) mEnd ⟨st2, wH3, qH2, wZ3, qZ2, hwf2,
    PoolState.Extends.trans hExt0I hExtI2, by omega, by dsimp only; omega, hwH3L,
    by simp [qH2, hqHjL], hwZ3L, by simp [qZ2, hqZjL], hwDen3,
    BigIntListDenotes.mono (PoolState.Extends.trans hExtJI hExtI2) hqDen2,
    by dsimp only; rw [hst1]; exact hInvN, hwDegN, hqLowN, by framecalc using hmEnd⟩

public section

/-- `fmpq_poly_divrem(ctx, 0, r, a, b) -> {0, 1}` (`fmpqPolyDivremNullQCapReadsSpec`). -/
theorem fmpq_poly_divrem_nullq_ca_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetCaFullSpec)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hAlloc : Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hSub : Γ.Has "bi_sub" biSubOomSpec)
    (hPow : Γ.Has "fmpq_poly_pow_bi" fmpqPolyPowBiSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolyDivremNullQCapReadsSpec xs m Q X →
      Func.wp Γ fmpq_poly_divrem.body xs m Q X := by
  rintro ⟨ctx, q, r, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocR, dR, R, hq0, hrNe, hwf, harWf, hBne, hm, hQ⟩
  subst hq0
  obtain ⟨mR, cR0, hd0, n0, ws0, csA, da, cA, hdA, hsA, csB, db, cB, hdB,
    hRmR, hrB, hrA, hn0le, hws0L, hltR, hdR', hda, hnA, hPA, hPlA, hlenA, hltA, hdenA, hddA,
    hEqA, hNeA, hdb, hnB, hPB, hPlB, hltB, hddB, hldCB, hldDB, hldLB, hldBi,
    hmOrig, hmSl, hflat0⟩ := qp_bin_cap_pre_unpack hm
  have hcsBNe : csB ≠ [] := fun h => hBne (by rw [hPB, h]; rfl)
  have hlbPos : 1 ≤ csB.length := by
    cases csB with | nil => exact absurd rfl hcsBNe | cons _ _ => simp
  obtain ⟨hlaNat, hlbNat, hldLa, hldDa⟩ := qp_bin_pre_a_loads (m := m) hltA hltB hEqA hNeA
    (by framecalc using hflat0)
  dsimp only [Func.wp, fmpq_poly_divrem, fmpq_poly_divrem_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 csB.length,
    qp_eq_loadVal hldLB (by framecalc using hflat0 : (_ ⋆ Eq mR) m), ?_⟩
  fbranch hlb0 _hlbNz
  · exact absurd (by have := bv64_eq_zero_toNat hlb0; rwa [hlbNat] at this) (by omega)
  refine ⟨BitVec.ofNat 64 csA.length, hldLa,
    arena, loadVal_cell64 (by framecalc using hflat0),
    pool, loadVal_cell64 (by framecalc using hflat0), ?_⟩
  fbranch hltAB hgeAB
  · -- Case lenA < lenB: copy a -> r (or no-op if r = a), skip q = 0, return 1
    rw [hlaNat, hlbNat] at hltAB
    have hdivLt := ca_divrem_lt_spec (A := A) (B := B) hBne
      (by rw [hPA]; exact qPolyOfZPoly_isNormal _ _)
      (by rw [hPB]; exact qPolyOfZPoly_isNormal _ _) (by omega)
    have hNeedLt : (if A.length < B.length then A.length else B.length - 1) = A.length := by
      simp [show A.length < B.length by omega]
    refine wp_join_state0 (α := Unit) (fun _ m1 =>
      ∃ (ar1 : ArenaState) (allocR1 : Nat) (dR1 : BitVec 64 → Prop),
        ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dR dR1 ∧
        (A.length ≤ allocR → ar1 = ar ∧ dR1 = dR ∧ allocR1 = allocR) ∧
        (CaPolyCtxPtrs ctx pool arena st ar1 ⋆
         WithDom (FmpqPolyAtCap st r A allocR1) dR1 ⋆ Eq mR) m1)
      (fun _ _ m1 ⟨ar1, allocR1, dR1, har1, hExt1, hCons1, hNoR1, hm1⟩ => by
        refine wp_join_state0 (α := Unit) (fun _ m2 => m2 = m1)
          (fun _ _ _ h => h ▸ by
            wp_unfold
            exact (hQ 1#64 st ar1 allocR1 dR1 A m1 (Or.inr rfl)
              ⟨hwf, PoolState.Extends.refl st, har1, hExt1⟩ hCons1 (by rw [hNeedLt]; exact hNoR1)).1
              rfl ⟨[], hdivLt⟩ (qp_eq_to_R hRmR (by framecalc using hm1 : (_ ⋆ Eq mR) m1)))
          (fun Jq hJq => ?_)
        wp_unfold; fbranch hqNz _hqZ
        · exact absurd hqNz (by decide)
        · exact hJq () m1 rfl)
      (fun Jr hJr => ?_)
    fbranch _hrNz hr0
    · by_cases hEq : r = a
      · refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        refine Or.inl ⟨hEq, ?_⟩
        fbranch hset0 _hsetNz; · exact absurd hset0 (by decide)
        have hmOrig' : (CaPolyCtxPtrs ctx pool arena st ar ⋆
            WithDom (FmpqPolyAtCap st r A allocR) dR ⋆ Eq mR) m := by
          simpa [show (r = a) ↔ True from iff_true_intro hEq] using hmOrig
        exact hJr () m ⟨ar, allocR, dR, harWf, ArenaState.Extends.refl ar,
          ArenaState.Conserves.refl ar dR, fun _ => ⟨rfl, rfl, rfl⟩, hmOrig'⟩
      · refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        have h1 : ((FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap r allocR) dR) ⋆
            ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st) ⋆ Eq mR)) m := by
          framecalc using hmSl
        rcases sep_iff.mp h1 with ⟨mA, mB, rfl, hd, hA', hB'⟩
        rcases sep_iff.mp hB' with ⟨mC, mR', rfl, hdC, hC, rfl⟩
        have hResA : (fun mX => FmpqPolyReads st mX a A ∧
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mR) mX)
            (mC.union mR) :=
          ⟨FmpqPolyReads.mono_mem memSub_union_right (hrA hEq),
            by have := sep_iff.mpr ⟨mC, mR, rfl, hdC, hC, rfl⟩; framecalc using this⟩
        refine Or.inr ⟨st, ar, A, allocR, dR,
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mR,
          hwf, harWf, sep_iff.mpr ⟨mA, mC.union mR, rfl, hd, hA', hResA⟩, ?_⟩
        dsimp only; intro rc ar1 allocR1 dR1 m1 hrc har1 hExt1 hCons1 hNoR1
        constructor
        · intro _ hm1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hctx : (CaPolyCtxPtrs ctx pool arena st ar1 ⋆
              WithDom (FmpqPolyAtCap st r A allocR1) dR1 ⋆ Eq mR) m1 := by
            unfold CaPolyCtxPtrs; framecalc using hm1
          exact hJr () m1 ⟨ar1, allocR1, dR1, har1, hExt1, hCons1, hNoR1, hctx⟩
        · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hctx : (CaPolyCtxPtrs ctx pool arena st ar1 ⋆
              WithDom (FmpqPolySlotCap r allocR1) dR1 ⋆ Eq mR) m1 := by
            unfold CaPolyCtxPtrs; framecalc using hm1
          exact (hQ 0#64 st ar1 allocR1 dR1 [] m1 (Or.inl rfl)
            ⟨hwf, PoolState.Extends.refl st, har1, hExt1⟩ hCons1 (by rw [hNeedLt]; exact hNoR1)).2
            rfl (qp_eq_to_R hRmR (by framecalc using hctx : (_ ⋆ Eq mR) m1))
    · exact absurd hr0 hrNe
  -- Case lenA ≥ lenB
  rw [hlaNat, hlbNat] at hgeAB
  obtain ⟨lenQ, hlenQDef⟩ : ∃ x : Nat, x = csA.length - csB.length + 1 := ⟨_, rfl⟩
  have hlenQNat : (BitVec.ofNat 64 lenQ).toNat = lenQ := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenQBv : BitVec.ofNat 64 csA.length - BitVec.ofNat 64 csB.length + 1 =
      BitVec.ofNat 64 lenQ := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlaNat, hlbNat]; omega),
      hlaNat, hlbNat, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
      hlenQNat]; omega)
  have hbm1Nat : (BitVec.ofNat 64 csB.length - 1).toNat = csB.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlbNat]; change 1 ≤ csB.length; omega),
      hlbNat]; rfl
  obtain ⟨lbH, hldLbM, hlbDen0⟩ := hldBi (BitVec.ofNat 64 csB.length - 1) (by rw [hbm1Nat]; omega)
  have hlbDen : BigInt.Denotes st lbH (csB.getD (csB.length - 1) 0) := by
    rw [list_getD_lt (by omega : csB.length - 1 < csB.length)]
    have hidx : csB[(BitVec.ofNat 64 csB.length - 1).toNat]'(by rw [hbm1Nat]; omega) =
        csB[csB.length - 1]'(by omega) := by congr 1
    rwa [← hidx]
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hmSl; framecalc using hmSl)
  refine ⟨hdA, hldDa, hdB, qp_eq_loadVal hldDB (by framecalc using hflat0 : (_ ⋆ Eq mR) m),
    cB, qp_eq_loadVal hldCB (by framecalc using hflat0 : (_ ⋆ Eq mR) m),
    lbH, qp_eq_loadVal hldLbM (by framecalc using hflat0 : (_ ⋆ Eq mR) m),
    BitVec.ofNat 64 ar.top, hldTop, ?_⟩
  rw [hlenQBv]
  have halA8 := ca_align8_mul8 (n := csA.length) (by omega) hltA
  have halQ8 := ca_align8_mul8 (n := lenQ) (by omega) (by omega)
  have hEnter := arena_enter_frame (by framecalc using hflat0 : (FlintArenaAt arena ar ⋆ _) m)
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, by framecalc using hEnter, ?_⟩
  dsimp only; intro w m1 hwRes; rw [halA8] at hwRes
  obtain ⟨ar1, dW, har1Wf, hbuf1, hcap1, htop1, hret1, hdW, hwOk, hm1⟩ :=
    ca_divrem_alloc1 harWf (by omega) hltA hwRes
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar1, _, har1Wf, by framecalc using hm1, ?_⟩
  dsimp only; intro qbuf m2 hqRes
  have hlift : lift2 (fun {n} (x1 x2 : BitVec n) => x1 * x2) (fun x1 x2 => x1 && x2) i64
      (BitVec.ofNat 64 lenQ) 8 = BitVec.ofNat 64 lenQ * 8 := rfl
  rw [hlift, halQ8] at hqRes
  obtain ⟨ar2, dQbuf, har2Wf, hbuf2, hcap2, htop2, hret2, hcov2, hbothOk, hm2⟩ :=
    ca_divrem_alloc2 harWf har1Wf ⟨hltA, by omega⟩ hbuf1 hcap1 htop1 hret1 hdW hwOk hqRes
  refine wp_join_state0 (α := Unit) (fun _ mF => mF = m2) (fun _ _ mF hmF => ?_) (fun Jf hJf => ?_)
  · subst hmF
    have hmM := memDom_merge (by framecalc using hm2 : (MemDom dW ⋆ MemDom dQbuf ⋆ _) mF)
    obtain ⟨hstTop, hmRel⟩ := arena_release_frame (ar0 := ar) (arF := ar2)
      (dDead := fun k => dW k ∨ dQbuf k) (m := mF) har2Wf hbuf2 hcap2 htop2
      (fun k => by rw [hret2]; simp only [or_false]; exact hcov2 k) (by framecalc using hmM)
    have hsl : (WithDom (FmpqPolySlotCap r allocR) dR ⋆
        (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         BiPool.At pool st ⋆ Eq mR)) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
      fmpqPolySlotCap_withDom_pack hn0le hws0L hltR hdR' (by framecalc using hmRel)
    have hctx : (CaPolyCtxPtrs ctx pool arena st ar ⋆
        WithDom (FmpqPolySlotCap r allocR) dR ⋆ Eq mR)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
      unfold CaPolyCtxPtrs; framecalc using hsl
    wp_unfold; refine ⟨hstTop, (hQ 0#64 st ar allocR dR [] _ (Or.inl rfl)
      ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩
      (ArenaState.Conserves.refl ar dR) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
      (qp_eq_to_R hRmR (by framecalc using hctx :
        (_ ⋆ Eq mR) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))))⟩
  · fbranch hw0 hwNe; · exact hJf () m2 rfl
    fbranch hq0' hqNe; · exact hJf () m2 rfl
    obtain ⟨hwEq, hqEq, rfl, hleBoth, hdWEq, hdQEq⟩ := hbothOk hwNe hqNe
    rw [memDom_congr hdWEq, ← region_eq_memDom (by omega),
      memDom_congr hdQEq, ← region_eq_memDom (by omega)] at hm2
    obtain ⟨wInit, hwInitL, hm2W⟩ := qp_region_to_array64_sep (n := csA.length) (by omega)
      (by framecalc using hm2 : (region w (8 * csA.length) ⋆ _) m2)
    obtain ⟨qInit, hqInitL, hm2WQ⟩ := qp_region_to_array64_sep (n := lenQ) (by omega)
      (by framecalc using hm2W : (region qbuf (8 * lenQ) ⋆ _) m2)
    let Rbg : Mem 64 → Prop :=
      FlintArenaAt arena (ar.clearRetired.bump (8 * csA.length + 8 * lenQ)) ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ WithDom (FmpqPolySlotCap r allocR) dR
    have hm2Pack : (BiPool.At pool st ⋆ array64 w wInit ⋆ array64 qbuf qInit ⋆
        cell64 r cR0 ⋆ cell64 (r + 8#64) hd0 ⋆ cell64 (r + 16#64) (BitVec.ofNat 64 n0) ⋆
        cell64 (r + 24#64) (BitVec.ofNat 64 allocR) ⋆ array64 cR0 ws0 ⋆
        FlintArenaAt arena (ar.clearRetired.bump (8 * csA.length + 8 * lenQ)) ⋆ MemDom ar.retired ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ Eq mR) m2 := by framecalc using hm2WQ
    have hFailBg : ∀ {stF : PoolState} {wWs qWs : List (BitVec 64)} {mF : Mem 64},
        stF.Wf → st.Extends stF → wWs.length = csA.length → qWs.length = lenQ →
        (BiPool.At pool stF ⋆ array64 w wWs ⋆ array64 qbuf qWs ⋆ Rbg ⋆ Eq mR) mF →
        storeOk mF i64 (arena + 8#64) ∧
        Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
      intro stF wWs qWs mF hwfF hExtF hwL hqL hmF
      obtain ⟨hstTop, hmRel⟩ := ca_divrem_release_both (m := mF) har2Wf hwEq hqEq (by omega)
        hwL hqL (by dsimp only [Rbg] at hmF; framecalc using hmF)
      have hctx : (CaPolyCtxPtrs ctx pool arena stF ar ⋆
          WithDom (FmpqPolySlotCap r allocR) dR ⋆ Eq mR)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
        unfold CaPolyCtxPtrs; framecalc using hmRel
      exact ⟨hstTop, (hQ 0#64 stF ar allocR dR [] _ (Or.inl rfl)
        ⟨hwfF, hExtF, harWf, ArenaState.Extends.refl ar⟩
        (ArenaState.Conserves.refl ar dR) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl
        (qp_eq_to_R hRmR (by framecalc using hctx :
          (_ ⋆ Eq mR) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))))⟩
    -- Copy loop 1: w[0..lenA-1] = a->coeffs[0..lenA-1]
    fwhile_vars (μ := fun i => csA.length - i.toNat)
      (inv := fun i mi => ∃ wWs : List (BitVec 64),
        i.toNat ≤ csA.length ∧ wWs.length = csA.length ∧
        BigIntListDenotes st (wWs.take i.toNat) (csA.take i.toNat) ∧
        (BiPool.At pool st ⋆ array64 w wWs ⋆ array64 qbuf qInit ⋆
         cell64 r cR0 ⋆ cell64 (r + 8#64) hd0 ⋆ cell64 (r + 16#64) (BitVec.ofNat 64 n0) ⋆
         cell64 (r + 24#64) (BitVec.ofNat 64 allocR) ⋆ array64 cR0 ws0 ⋆
         FlintArenaAt arena (ar.clearRetired.bump (8 * csA.length + 8 * lenQ)) ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ Eq mR) mi)
    · rintro ⟨wWs, hile, hwWsL, hwDen, hmi⟩
      fbranch hilt hige
      · rw [hlaNat] at hilt
        obtain ⟨cP, hAi, hldCA, hldAi, hAiDen⟩ := qp_bin_load_a_coeff_init
          (PoolState.Extends.refl st) hilt hlenA hn0le hws0L hdenA hEqA hNeA
          (by framecalc using hmi : (cell64 r cR0 ⋆ array64 cR0 ws0 ⋆ _ ⋆ Eq mR) mi)
        obtain ⟨hstW, hmi1⟩ := qp_array64_store_idx (i := i) (v := hAi) (by omega)
          (by framecalc using hmi : (array64 w wWs ⋆ _) mi)
        have hi1 := ca_bv_succ_toNat (x := i) (by omega)
        wp_unfold; refine ⟨cP, hldCA, hAi, hldAi, hstW, ?_⟩
        refine hBack (i + 1#64) _ (by omega) ⟨wWs.set i.toNat hAi, by omega, by simp [hwWsL], ?_,
          by framecalc using hmi1⟩
        rw [hi1]; exact qp_take_set_denotes (PoolState.Extends.refl st) (by omega) hilt hwDen
          (by rwa [list_getD_lt hilt] at hAiDen)
      · rw [hlaNat] at hige
        have hiEq : i.toNat = csA.length := by omega
        rw [hiEq, List.take_of_length_le (by omega), List.take_of_length_le (Nat.le_refl _)]
          at hwDen
        have hmiRbg :
            (BiPool.At pool st ⋆ array64 w wWs ⋆ array64 qbuf qInit ⋆ Rbg ⋆ Eq mR) mi := by
          have hsl : (WithDom (FmpqPolySlotCap r allocR) dR ⋆
              (BiPool.At pool st ⋆ array64 w wWs ⋆ array64 qbuf qInit ⋆
               FlintArenaAt arena (ar.clearRetired.bump (8 * csA.length + 8 * lenQ)) ⋆
               MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ Eq mR)) mi :=
            fmpqPolySlotCap_withDom_pack hn0le hws0L hltR hdR' (by framecalc using hmi)
          dsimp only [Rbg]; framecalc using hsl
        -- Zero loop 2: qbuf[0..lenQ-1] = BI_ZERO
        fwhile_vars (μ := fun i => lenQ - i.toNat)
          (inv := fun i mj => ∃ qWs : List (BitVec 64),
            i.toNat ≤ lenQ ∧ qWs.length = lenQ ∧
            BigIntListDenotes st (qWs.take i.toNat) (List.replicate i.toNat 0) ∧
            (BiPool.At pool st ⋆ array64 w wWs ⋆ array64 qbuf qWs ⋆ Rbg ⋆ Eq mR) mj)
        · rintro ⟨qWs, hjle, hqWsL, hqDen, hmj⟩
          fbranch hjlt hjge
          · rw [hlenQNat] at hjlt
            obtain ⟨hstQ, hmj1⟩ := qp_array64_store_idx (i := i) (v := 1#64) (by omega)
              (by framecalc using hmj : (array64 qbuf qWs ⋆ _) mj)
            have hi1 := ca_bv_succ_toNat (x := i) (by omega)
            wp_unfold; refine ⟨hstQ, hBack (i + 1#64) _ (by omega) ⟨qWs.set i.toNat 1#64, by omega,
              by simp [hqWsL], by rw [hi1]; exact qp_mul_zero_take_step (by omega) hqDen,
              by dsimp only [Rbg]; framecalc using hmj1⟩⟩
          · rw [hlenQNat] at hjge
            have hjEq : i.toNat = lenQ := by omega
            rw [hjEq, List.take_of_length_le (by omega)] at hqDen
            -- Main pseudo-division loop
            fwhile_vars (μ := fun _ _ k => k.toNat)
              (inv := fun i steps k ml =>
                ∃ (stl : PoolState) (wH qH : List (BitVec 64)) (wZ qZ : FmpzPoly),
                  stl.Wf ∧ st.Extends stl ∧ k.toNat ≤ lenQ ∧ steps.toNat + k.toNat ≤ lenQ ∧
                  wH.length = csA.length ∧ qH.length = lenQ ∧
                  wZ.length = csA.length ∧ qZ.length = lenQ ∧
                  BigIntListDenotes stl wH wZ ∧ BigIntListDenotes stl qH qZ ∧
                  zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps.toNat) csA =
                    zPolyAdd (zPolyMul qZ csB) wZ ∧
                  (∀ t, k.toNat + csB.length - 1 ≤ t → wZ.getD t 0 = 0) ∧
                  (∀ t, t < k.toNat → qZ.getD t 0 = 0) ∧
                  (BiPool.At pool stl ⋆ array64 w wH ⋆ array64 qbuf qH ⋆ Rbg ⋆ Eq mR) ml)
            · rintro ⟨stl, wH, qH, wZ, qZ, hwfL, hExt0L, hkle, hstK, hwHL, hqHL, hwZL, hqZL,
                hwDenL, hqDenL, hInvL, hwDegL, hqLowL, hml⟩
              fbranch hkPos hkZero
              · have hkGt0 : 0 < k.toNat := hkPos
                let k' := k - 1#64
                have hk'N : k'.toNat = k.toNat - 1 := ca_bv_pred_toNat hkGt0
                have hidxN : (k' + BitVec.ofNat 64 csB.length - 1).toNat =
                    k'.toNat + csB.length - 1 := by
                  rw [BitVec.toNat_sub_of_le (by
                      rw [BitVec.le_def, BitVec.toNat_add, hlbNat, Nat.mod_eq_of_lt (by omega)]
                      change 1 ≤ _; omega),
                    BitVec.toNat_add, hlbNat, Nat.mod_eq_of_lt (by omega)]; rfl
                have hidxLt : (k' + BitVec.ofNat 64 csB.length - 1).toNat < wH.length := by
                  rw [hidxN, hwHL]; omega
                let cH := wH[(k' + BitVec.ofNat 64 csB.length - 1).toNat]'hidxLt
                have hcDen : BigInt.Denotes stl cH (wZ.getD (k'.toNat + csB.length - 1) 0) := by
                  dsimp only [cH]; rw [list_getD_lt (by omega)]
                  have h1 := BigIntListDenotes.getElem hwDenL (k'.toNat + csB.length - 1)
                    (by omega) (by omega)
                  have h2 : wH[(k' + BitVec.ofNat 64 csB.length - 1).toNat]'hidxLt =
                      wH[k'.toNat + csB.length - 1]'(by omega) := by congr 1
                  rw [h2]; exact h1
                wp_unfold; refine ⟨cH, qp_array64_load_idx hidxLt (by framecalc using hml), ?_⟩
                refine wp_join_state (ts := [i64, i64])
                  (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
                  (fun p mN => ∃ (st2 : PoolState) (wH2 qH2 : List (BitVec 64))
                    (wZ2 qZ2 : FmpzPoly),
                    st2.Wf ∧ st.Extends st2 ∧ k'.toNat ≤ lenQ ∧ p.2.toNat + k'.toNat ≤ lenQ ∧
                    wH2.length = csA.length ∧ qH2.length = lenQ ∧
                    wZ2.length = csA.length ∧ qZ2.length = lenQ ∧
                    BigIntListDenotes st2 wH2 wZ2 ∧ BigIntListDenotes st2 qH2 qZ2 ∧
                    zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) p.2.toNat) csA =
                      zPolyAdd (zPolyMul qZ2 csB) wZ2 ∧
                    (∀ t, k'.toNat + csB.length - 1 ≤ t → wZ2.getD t 0 = 0) ∧
                    (∀ t, t < k'.toNat → qZ2.getD t 0 = 0) ∧
                    (BiPool.At pool st2 ⋆ array64 w wH2 ⋆ array64 qbuf qH2 ⋆ Rbg ⋆ Eq mR) mN)
                  (fun _ p mN hInvN => hBack p.1 p.2 k' mN (by omega) hInvN)
                  (fun Jstep hJstep => ?_)
                fbranch hc0 _hcNz
                · have hcZ0 : wZ.getD (k'.toNat + csB.length - 1) 0 = 0 :=
                    (BigInt.Denotes.eq_one_iff hcDen).mp hc0
                  obtain ⟨hstQ, hml1⟩ := qp_array64_store_idx (i := k') (v := 1#64) (by omega)
                    (by framecalc using hml : (array64 qbuf qH ⋆ _) ml)
                  obtain ⟨hInv1, hwDeg1, hqLow1⟩ := ca_divrem_c0_inv (k := k'.toNat) (by omega)
                    hlbPos hcZ0 hInvL (fun t ht => hwDegL t (by omega))
                    (fun t ht => hqLowL t (by omega))
                  wp_unfold; refine ⟨hstQ, hJstep (i, steps) _ ⟨stl, wH, qH.set k'.toNat 1#64, wZ,
                    qZ.set k'.toNat 0, hwfL, hExt0L, by omega, by dsimp only; omega, hwHL,
                    by simp [hqHL], hwZL, by simp [hqZL], hwDenL,
                    qp_mul_set_denotes (PoolState.Extends.refl stl) hqDenL (BigInt.Denotes.zero stl)
                      (by omega), hInv1, hwDeg1, hqLow1, by dsimp only [Rbg]; framecalc using hml1⟩⟩
                · -- c ≠ BI_ZERO: single call to ca_divrem_cnz_step_wp
                  wp_unfold
                  exact ca_divrem_cnz_step_wp hMul hSub (k' := k') (ml := ml) hwfL hExt0L hlbPos
                    hgeAB hlenQDef hltA (by omega) (by omega) hwHL hqHL hwZL hqZL hwDenL hqDenL
                    hlbDen hcDen hldCB hldBi hInvL (fun t ht => hwDegL t (by omega))
                    (fun t ht => hqLowL t (by omega)) hml hFailBg hJstep
              · -- Main loop exit (k == 0): pow_bi + bi_mul + skip q=0 + commit r
                have hk0N : k.toNat = 0 := Nat.le_zero.mp hkZero
                rw [hk0N, Nat.zero_add] at hwDegL
                refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
                refine ⟨stl, csB.getD (csB.length - 1) 0, _, hwfL,
                  BigInt.Denotes.mono hExt0L hlbDen, by framecalc using hml, ?_⟩
                dsimp only; intro lbpH stP mP hwfP hExtLP hlbpRes hmP
                have hExt0P := PoolState.Extends.trans hExt0L hExtLP
                fbranch hlbpOom hlbpOk
                · obtain ⟨hstT, hret⟩ := hFailBg (mF := mP) hwfP hExt0P hwHL hqHL
                    (by dsimp only [Rbg]; framecalc using hmP)
                  wp_unfold; exact ⟨hstT, hret⟩
                have hlbpDen := hlbpRes.resolve_left hlbpOk
                refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                refine ⟨stP, polyIntPow (csB.getD (csB.length - 1) 0) steps.toNat, (da : Int), _,
                  hwfP, hlbpDen, BigInt.Denotes.mono hExt0P hddA, by framecalc using hmP, ?_⟩
                dsimp only; intro sdH stS mS hwfS hExtPS hsdRes hmS
                have hExt0S := PoolState.Extends.trans hExt0P hExtPS
                have hExtLS := PoolState.Extends.trans hExtLP hExtPS
                fbranch hsdOom hsdOk
                · obtain ⟨hstT, hret⟩ := hFailBg (mF := mS) hwfS hExt0S hwHL hqHL
                    (by dsimp only [Rbg]; framecalc using hmS)
                  wp_unfold; exact ⟨hstT, hret⟩
                have hsdDen := hsdRes.resolve_left hsdOk
                have hdivMath := qPolyDivrem_of_scaled hda hdb hnA hnB hcsBNe hInvL hwDegL
                rw [← hPA, ← hPB] at hdivMath
                have hfitQ : 8 * lenQ ≤ 2 ^ 64 :=
                  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hleBoth
                    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.le_of_lt harWf.2.1)
                      (by decide))))
                have hmQDom : (MemDom (inRange qbuf (8 * lenQ)) ⋆ _) mS :=
                  sep_mono (P' := MemDom (inRange qbuf (8 * lenQ)))
                    (fun _ ha => region_to_memDom hfitQ
                      (by rw [← hqHL]; exact array64_to_region (by rw [hqHL]; exact hfitQ) ha))
                    (by framecalc using hmS : (array64 qbuf qH ⋆ _) mS)
                have hNeed : (if A.length < B.length then A.length else B.length - 1) =
                    csB.length - 1 := by
                  rw [hPlA, hPlB]; simp only [show ¬ csA.length < csB.length by omega, ↓reduceIte]
                refine wp_join_state (ts := [i64, i64])
                  (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
                  (fun p mQ => mQ = mS ∧ p.2 = 0#64)
                  (fun _ p mQ ⟨rfl, hp2⟩ =>
                    ca_divrem_commit_r_wp hZero hCan hrNe hp2 hRmR hwfS hExt0S harWf har2Wf
                      hwEq hqEq hleBoth hlbPos hgeAB hlenQDef hltA hdivMath.1 hwHL hwZL
                      (BigIntListDenotes.mono hExtLS hwDenL) hwDegL hsdDen ⟨_, hdivMath.2⟩ hNeed
                      (by framecalc using hmQDom) hQ)
                  (fun JqOut hJqOut => ?_)
                wp_unfold; fbranch hqNz _hqZ
                · exact absurd hqNz (by decide)
                · exact hJqOut (i, 0#64) mS ⟨rfl, rfl⟩
            · obtain ⟨hInv0, hwDeg0, hqLow0⟩ := ca_divrem_init_inv hcsBNe hgeAB hlenQDef
              wp_unfold
              exact hJ i 0#64 (BitVec.ofNat 64 lenQ) mj ⟨st, wWs, qWs, csA, List.replicate lenQ 0,
                hwf, PoolState.Extends.refl st, by rw [hlenQNat]; exact Nat.le_refl _,
                by rw [hlenQNat]; simp, hwWsL, hqWsL, rfl, List.length_replicate, hwDen, hqDen,
                hInv0, by rw [hlenQNat]; exact hwDeg0, by rw [hlenQNat]; exact hqLow0, hmj⟩
        · wp_unfold
          exact hJ 0#64 mi ⟨qInit, Nat.zero_le _, hqInitL, by simp [BigIntListDenotes], hmiRbg⟩
    · wp_unfold
      exact hJ 0#64 m2 ⟨wInit, Nat.zero_le _, hwInitL, by simp [BigIntListDenotes], hm2Pack⟩

/-- `fmpq_poly_rem(ctx, r, a, b) -> {0, 1}` (`fmpqPolyRemCapReadsSpec`, unconditional on `r`). -/
theorem fmpq_poly_rem_cap_reads_wp (Γ : Env)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremNullQCapReadsSpec) :
    ∀ xs m Q X, fmpqPolyRemCapReadsSpec xs m Q X → Func.wp Γ fmpq_poly_rem.body xs m Q X := by
  rintro ⟨ctx, r, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocR, dR, R, hwf, harWf, hBne, hm, hQ⟩
  dsimp only [Func.wp, fmpq_poly_rem, fmpq_poly_rem_body]
  wp_unfold; fbranch hr0 hrNe
  · have hmSl : (CaPolyCtxPtrs ctx pool arena st ar ⋆
        WithDom (FmpqPolySlotCap r allocR) dR ⋆ R) m := by
      obtain ⟨mCS, mR, hu1, hd1, hCS, hR⟩ := sep_iff.mp hm
      have h1 : (CaPolyCtxPtrs ctx pool arena st ar ⋆
          (if r = a then WithDom (FmpqPolyAtCap st r A allocR) dR
           else WithDom (FmpqPolySlotCap r allocR) dR) ⋆ R) m :=
        sep_iff.mpr ⟨mCS, mR, hu1, hd1, hCS, hR.2.2⟩
      by_cases hra : r = a
      · simp only [hra, ↓reduceIte] at h1
        have h2 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
          (by framecalc using h1 : (WithDom (FmpqPolyAtCap st a A allocR) dR ⋆ _) m)
        rw [← hra] at h2; framecalc using h2
      · simp only [hra, ↓reduceIte] at h1; framecalc using h1
    exact (hQ 0#64 st ar allocR dR [] m (Or.inl rfl)
      ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩
      (ArenaState.Conserves.refl ar dR) (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hmSl
  · refine wp_call_spec hDivrem ?_; dsimp only [vals, Arg.val]
    exact ⟨pool, arena, st, ar, A, B, allocR, dR, R, rfl, hrNe, hwf, harWf, hBne, hm, hQ⟩

/-- `fmpq_poly_rem(ctx, r, a, b) -> {0, 1}` (`CaDeps.fmpqPolyRemSpec`, unconditional). -/
theorem fmpq_poly_rem_ca_wp (Γ : Env)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremNullQCapReadsSpec) :
    ∀ xs m Q X, CaDeps.fmpqPolyRemSpec xs m Q X → Func.wp Γ fmpq_poly_rem.body xs m Q X := by
  rintro ⟨ctx, r, a, b, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, B, R, hwf, harWf, hBne, hm, hQ⟩
  obtain ⟨allocR, dR, hmC⟩ := qp_bin_to_cap hm
  refine fmpq_poly_rem_cap_reads_wp Γ hDivrem (ctx, r, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, allocR, dR, R, hwf, harWf, hBne, hmC, ?_⟩
  dsimp only; intro rc st' ar' allocR' dR' rem m' hrc hStep _ _
  constructor
  · intro h1 hdiv hm'
    have h1' := qp_withDom_atCap_to_at
      (by framecalc using hm' : (WithDom (FmpqPolyAtCap st' r rem allocR') dR' ⋆ _) m')
    exact (hQ rc st' ar' rem m' hrc hStep).1 h1 hdiv (by framecalc using h1')
  · intro h0 hm'
    have h0' := qp_withDom_slotCap_to_slot
      (by framecalc using hm' : (WithDom (FmpqPolySlotCap r allocR') dR' ⋆ _) m')
    exact (hQ rc st' ar' rem m' hrc hStep).2 h0 (by framecalc using h0')

end

end LeanQbe.T.Examples.Flint.Proofs
