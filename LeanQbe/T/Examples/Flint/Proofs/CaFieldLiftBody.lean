/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Lift Helpers & `ℚ` Lift Branch (`Flint/Proofs/CaFieldLiftBody.lean`)

Shared heap/algebra helpers and `ca_lift_to_field_wp_qq` factored out of `CaFieldLift.lean`.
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
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps


public section

/-! ## 1. Slot, Read, Region, and Algebraic Helper Lemmas -/

theorem region_merge_lift {a : BitVec 64} {n1 n2 : Nat} {m : Mem 64}
    (h : n1 + n2 < 2 ^ 64)
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) :
    region a (n1 + n2) m := by
  have hm' : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ emp) m := by framecalc using hm
  have h1 := region_merge_step (p := a) (a := n1) (b := n2) (Nat.le_of_lt h) hm'
  framecalc using h1

theorem caLift_reads_load_special {st : PoolState} {m : Mem 64} {p : BitVec 64} {x : CaElemRef}
    (h : CaReads st m p x) :
    loadVal m i64 (p + 8#64) =
      some (match x with | .special tag => BitVec.ofNat 64 tag | _ => 0#64) := by
  cases x with
  | rat q => exact h.2.1
  | nf fi P => exact h.2.1
  | mpolyQ fi num den => exact h.2.1
  | special tag => exact h.2.1

theorem caReads_load_field_idx {st : PoolState} {m : Mem 64} {p : BitVec 64} {x : CaElemRef}
    (hx : ∀ tag, x ≠ .special tag) (h : CaReads st m p x) :
    loadVal m i64 p = some (BitVec.ofNat 64 (caElemFieldIdx x)) := by
  cases x with
  | rat q => exact h.1
  | nf fi P => exact h.1
  | mpolyQ fi num den => exact h.1
  | special tag => exact absurd rfl (hx tag)

theorem caUnaryPre_caReads {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m) :
    CaReads st m xPtr x := by
  unfold CaUnaryPre at hm
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm
    exact caFullAt_to_caReads (by framecalc using hm)
  · simp only [heq, ↓reduceIte] at hm
    obtain ⟨mCtx, mRest, rfl, hd1, hCtx, hRest⟩ := sep_iff.mp hm
    obtain ⟨mSl, mR, rfl, hd2, _, hRd, hR⟩ := sep_iff.mp hRest
    have hsub : memSub (mCtx.union mR) (mCtx.union (mSl.union mR)) := by
      intro k v hk
      simp only [union_eq, getElem?_union] at hk ⊢
      cases hr : mR[k]? with
      | some vr => simp only [hr, Option.or] at hk ⊢; exact hk
      | none =>
        cases hs : mSl[k]? with
        | none => simp only [hr, Option.or] at hk ⊢; exact hk
        | some ws =>
          exfalso; apply (eq_empty_iff_forall_not_mem.mp hd1 k)
          rw [inter_eq, mem_inter_iff]
          exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
            cases hc : mCtx[k]? with
            | none => simp [hr, hc, Option.or] at hk
            | some w => rfl),
            by
              rw [union_eq, mem_union_iff]; exact Or.inl
                                              (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
                                                (by rw [hs]; rfl))⟩
    have hdCR : mCtx.inter mR = ∅ := by
      rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
      by_cases hmR : k ∈ mR
      · simp only [hmR, ↓reduceIte]
        have hnone : mCtx[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmC =>
          (eq_empty_iff_forall_not_mem.mp hd1 k) (by
            rw [inter_eq, mem_inter_iff]
            exact ⟨hmC, by rw [union_eq, mem_union_iff]; exact Or.inr hmR⟩)
        rw [hnone]
      · simp only [hmR, ↓reduceIte]
    have hPre : (CaCtxFullAt L ctx st ar cs ⋆ CaReadPre L st cs xPtr x R) (mCtx.union mR) :=
      sep_iff.mpr ⟨mCtx, mR, rfl, hdCR, hCtx, hRd heq, hR⟩
    exact CaReads.mono_mem hsub (caReadable_to_caReads_full hPre)

theorem caFullSlot_of_cells_144 {p w0 w8 : BitVec 64} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w8 ⋆ region (p + 16#64) 16 ⋆
      region (p + 32#64) 32 ⋆ region (p + 64#64) 40 ⋆ region (p + 104#64) 40 ⋆ FR) m) :
    (CaFullSlot p ⋆ FR) m := by
  have h1 := sep_mono (P := cell64 p w0 ⋆ cell64 (p + 8#64) w8) (P' := region p 16)
    (fun m0 h => by
      have h1' := sep_mono (P := cell64 p w0) (P' := region p 8) (fun _ => cell64_to_region8) h
      have h2' := sep_mono (P := cell64 (p + 8#64) w8) (P' := region (p + 8#64) 8)
        (fun _ => cell64_to_region8) (by framecalc using h1' : (cell64 (p + 8#64) w8 ⋆ _) m0)
      exact region_merge_lift (a := p) (n1 := 8) (n2 := 8) (by omega) (by framecalc using h2'))
    (by framecalc using hm : ((cell64 p w0 ⋆ cell64 (p + 8#64) w8) ⋆ _) m)
  have h2 := sep_mono (P := region p 16 ⋆ region (p + 16#64) 16) (P' := region p 32)
    (fun _ h => region_merge_lift (a := p) (n1 := 16) (n2 := 16) (by omega) h)
    (by framecalc using h1 : ((region p 16 ⋆ region (p + 16#64) 16) ⋆ _) m)
  have h3 := sep_mono (P := region p 32 ⋆ region (p + 32#64) 32) (P' := region p 64)
    (fun _ h => region_merge_lift (a := p) (n1 := 32) (n2 := 32) (by omega) h)
    (by framecalc using h2 : ((region p 32 ⋆ region (p + 32#64) 32) ⋆ _) m)
  have h4 := sep_mono (P := region p 64 ⋆ region (p + 64#64) 40) (P' := region p 104)
    (fun _ h => region_merge_lift (a := p) (n1 := 64) (n2 := 40) (by omega) h)
    (by framecalc using h3 : ((region p 64 ⋆ region (p + 64#64) 40) ⋆ _) m)
  have h5 := sep_mono (P := region p 104 ⋆ region (p + 104#64) 40) (P' := region p 144)
    (fun _ h => region_merge_lift (a := p) (n1 := 104) (n2 := 40) (by omega) h)
    (by framecalc using h4 : ((region p 104 ⋆ region (p + 104#64) 40) ⋆ _) m)
  exact sep_mono (P := region p 144) (P' := CaFullSlot p)
    (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using h5 : (region p 144 ⋆ _) m)

theorem mpolyCells5_to_region40 {p c0 c1 c2 c3 c4 : BitVec 64} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p c0 ⋆ cell64 (p + 8#64) c1 ⋆ cell64 (p + 16#64) c2 ⋆
      cell64 (p + 24#64) c3 ⋆ cell64 (p + 32#64) c4 ⋆ FR) m) :
    (region p 40 ⋆ FR) m := by
  have h0 := sep_mono (P := cell64 p c0) (P' := region p 8) (fun _ => cell64_to_region8)
    (by framecalc using hm : (cell64 p c0 ⋆ _) m)
  have h1 :=
    sep_mono (P := cell64 (p + 8#64) c1) (P' := region (p + 8#64) 8) (fun _ => cell64_to_region8)
    (by framecalc using h0 : (cell64 (p + 8#64) c1 ⋆ _) m)
  have h2 :=
    sep_mono (P := cell64 (p + 16#64) c2) (P' := region (p + 16#64) 8) (fun _ => cell64_to_region8)
    (by framecalc using h1 : (cell64 (p + 16#64) c2 ⋆ _) m)
  have h3 :=
    sep_mono (P := cell64 (p + 24#64) c3) (P' := region (p + 24#64) 8) (fun _ => cell64_to_region8)
    (by framecalc using h2 : (cell64 (p + 24#64) c3 ⋆ _) m)
  have h4 :=
    sep_mono (P := cell64 (p + 32#64) c4) (P' := region (p + 32#64) 8) (fun _ => cell64_to_region8)
    (by framecalc using h3 : (cell64 (p + 32#64) c4 ⋆ _) m)
  have m1 := sep_mono (P := region p 8 ⋆ region (p + 8#64) 8) (P' := region p 16)
    (fun _ h => region_merge_lift (a := p) (n1 := 8) (n2 := 8) (by omega) h)
    (by framecalc using h4 : ((region p 8 ⋆ region (p + 8#64) 8) ⋆ _) m)
  have m2 := sep_mono (P := region p 16 ⋆ region (p + 16#64) 8) (P' := region p 24)
    (fun _ h => region_merge_lift (a := p) (n1 := 16) (n2 := 8) (by omega) h)
    (by framecalc using m1 : ((region p 16 ⋆ region (p + 16#64) 8) ⋆ _) m)
  have m3 := sep_mono (P := region p 24 ⋆ region (p + 24#64) 8) (P' := region p 32)
    (fun _ h => region_merge_lift (a := p) (n1 := 24) (n2 := 8) (by omega) h)
    (by framecalc using m2 : ((region p 24 ⋆ region (p + 24#64) 8) ⋆ _) m)
  have m4 := sep_mono (P := region p 32 ⋆ region (p + 32#64) 8) (P' := region p 40)
    (fun _ h => region_merge_lift (a := p) (n1 := 32) (n2 := 8) (by omega) h)
    (by framecalc using m3 : ((region p 32 ⋆ region (p + 32#64) 8) ⋆ _) m)
  framecalc using m4

theorem fmpqPolyEmptySlot_to_region32 {p : BitVec 64} {m : Mem 64}
    (h : FmpqPolyEmptySlot p m) : region p 32 m := by
  obtain ⟨cPtr, hd, hC⟩ := h
  have h0 := sep_mono (P := cell64 p cPtr) (P' := region p 8) (fun _ => cell64_to_region8)
    (by framecalc using hC : (cell64 p cPtr ⋆ _) m)
  have h1 :=
    sep_mono (P := cell64 (p + 8#64) hd) (P' := region (p + 8#64) 8) (fun _ => cell64_to_region8)
    (by framecalc using h0 : (cell64 (p + 8#64) hd ⋆ _) m)
  have h2 :=
    sep_mono (P := cell64 (p + 16#64) 0#64) (P' := region (p + 16#64) 8)
      (fun _ => cell64_to_region8)
    (by framecalc using h1 : (cell64 (p + 16#64) 0#64 ⋆ _) m)
  have h3 :=
    sep_mono (P := cell64 (p + 24#64) 0#64) (P' := region (p + 24#64) 8)
      (fun _ => cell64_to_region8)
    (by framecalc using h2 : (cell64 (p + 24#64) 0#64 ⋆ _) m)
  have m1 := sep_mono (P := region p 8 ⋆ region (p + 8#64) 8) (P' := region p 16)
    (fun _ h => region_merge_lift (a := p) (n1 := 8) (n2 := 8) (by omega) h)
    (by framecalc using h3 : ((region p 8 ⋆ region (p + 8#64) 8) ⋆ _) m)
  have m2 := sep_mono (P := region p 16 ⋆ region (p + 16#64) 8) (P' := region p 24)
    (fun _ h => region_merge_lift (a := p) (n1 := 16) (n2 := 8) (by omega) h)
    (by framecalc using m1 : ((region p 16 ⋆ region (p + 16#64) 8) ⋆ _) m)
  exact region_merge_lift (a := p) (n1 := 24) (n2 := 8) (by omega) (by framecalc using m2)

theorem fmpqPolyEmptySlot_to_slot {p : BitVec 64} {m : Mem 64}
    (h : FmpqPolyEmptySlot p m) : FmpqPolySlot p m := by
  obtain ⟨cPtr, hd, hC⟩ := h
  exact ⟨0, cPtr, hd, 0, [], Nat.le_refl _, rfl, by omega, by framecalc using hC⟩

theorem caLift_reads_rat_unpack {st : PoolState} {m : Mem 64} {p : BitVec 64} {q : Rat}
    (h : CaReads st m p (.rat q)) :
    ∃ hn hd : BitVec 64,
      loadVal m i64 (p + 16#64) = some hn ∧ loadVal m i64 (p + 24#64) = some hd ∧
      BigInt.Denotes st hn q.num ∧ BigInt.Denotes st hd (q.den : Int) := by
  obtain ⟨_, _, mSub, hSub, hn, hd, hCells, hDn, hDd⟩ := h
  refine ⟨hn, hd, loadVal_of_memSub hSub (loadVal_cell64 (by framecalc using hCells)), ?_, hDn, hDd⟩
  rw [show p + 24#64 = p + 16#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
  exact loadVal_of_memSub hSub (loadVal_cell64 (by framecalc using hCells))

theorem bi_denotes_zero_eq_one {st : PoolState} {h : BitVec 64}
    (hd : BigInt.Denotes st h 0) : h = 1#64 :=
  (BigInt.Denotes.eq_one_iff hd).mpr rfl

theorem bi_denotes_one_eq_zero {st : PoolState} {z : Int}
    (hd : BigInt.Denotes st 1#64 z) : z = 0 :=
  (BigInt.Denotes.eq_one_iff hd).mp rfl

theorem bigRatAtRat_to_region16 {st : PoolState} {p : BitVec 64} {q : Rat} {m : Mem 64}
    (h : BigRat.AtRat st p q m) : region p 16 m := by
  obtain ⟨hn, hd, hcells, _, _⟩ := h
  have h1 := sep_mono (P := cell64 p hn) (P' := region p 8) (fun _ => cell64_to_region8) hcells
  have h2 :=
    sep_mono (P := cell64 (p + 8#64) hd) (P' := region (p + 8#64) 8) (fun _ => cell64_to_region8)
    (by framecalc using h1 : (cell64 (p + 8#64) hd ⋆ _) m)
  exact region_merge_lift (a := p) (n1 := 8) (n2 := 8) (by omega) (by framecalc using h2)

theorem fmpzMpolySlot_to_reg_dom {p : BitVec 64} {m : Mem 64}
    (h : FmpzMpolySlot p m) : ∃ D : BitVec 64 → Prop, (region p 40 ⋆ MemDom D) m := by
  obtain ⟨cap, cP, eP, nvW, len, cs, es, _, _, _, _, hC⟩ := h
  have h40 := mpolyCells5_to_region40 (m := m) (by framecalc using hC)
  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp
    (by framecalc using h40 : (region p 40 ⋆ (array64 cP cs ⋆ array (t := i32) eP es)) m)
  exact ⟨fun k => k ∈ mb, sep_iff.mpr ⟨ma, mb, rfl, hd, ha, fun _ => Iff.rfl⟩⟩

theorem fmpqPolySlot_to_reg_dom {p : BitVec 64} {m : Mem 64}
    (h : FmpqPolySlot p m) : ∃ D : BitVec 64 → Prop, (region p 32 ⋆ MemDom D) m := by
  obtain ⟨cap, cP, hd, len, cs, _, _, _, hC⟩ := h
  have h0 := sep_mono (P := cell64 p cP) (P' := region p 8) (fun _ => cell64_to_region8)
    (by framecalc using hC : (cell64 p cP ⋆ _) m)
  have h1 :=
    sep_mono (P := cell64 (p + 8#64) hd) (P' := region (p + 8#64) 8) (fun _ => cell64_to_region8)
    (by framecalc using h0 : (cell64 (p + 8#64) hd ⋆ _) m)
  have h2 := sep_mono (P := cell64 (p + 16#64) (BitVec.ofNat 64 len)) (P' := region (p + 16#64) 8)
    (fun _ => cell64_to_region8)
    (by framecalc using h1 : (cell64 (p + 16#64) (BitVec.ofNat 64 len) ⋆ _) m)
  have h3 := sep_mono (P := cell64 (p + 24#64) (BitVec.ofNat 64 cap))
    (P' := region (p + 24#64) 8) (fun _ => cell64_to_region8)
    (by framecalc using h2 : (cell64 (p + 24#64) (BitVec.ofNat 64 cap) ⋆ _) m)
  have m1 := sep_mono (P := region p 8 ⋆ region (p + 8#64) 8) (P' := region p 16)
    (fun _ h => region_merge_lift (a := p) (n1 := 8) (n2 := 8) (by omega) h)
    (by framecalc using h3 : ((region p 8 ⋆ region (p + 8#64) 8) ⋆ _) m)
  have m2 := sep_mono (P := region p 16 ⋆ region (p + 16#64) 8) (P' := region p 24)
    (fun _ h => region_merge_lift (a := p) (n1 := 16) (n2 := 8) (by omega) h)
    (by framecalc using m1 : ((region p 16 ⋆ region (p + 16#64) 8) ⋆ _) m)
  have m3 := sep_mono (P := region p 24 ⋆ region (p + 24#64) 8) (P' := region p 32)
    (fun _ h => region_merge_lift (a := p) (n1 := 24) (n2 := 8) (by omega) h)
    (by framecalc using m2 : ((region p 24 ⋆ region (p + 24#64) 8) ⋆ _) m)
  obtain ⟨ma, mb, rfl, hdisj, ha, hb⟩ := sep_iff.mp
    (by framecalc using m3 : (region p 32 ⋆ array64 cP cs) m)
  exact ⟨fun k => k ∈ mb, sep_iff.mpr ⟨ma, mb, rfl, hdisj, ha, fun _ => Iff.rfl⟩⟩

theorem caFullSlot_of_mpoly_slots_lift {p w0 w8 : BitVec 64} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w8 ⋆ region (p + 16#64) 16 ⋆
      region (p + 32#64) 32 ⋆ FmpzMpolySlot (p + 64#64) ⋆ FmpzMpolySlot (p + 104#64) ⋆ FR) m) :
    (CaFullSlot p ⋆ FR) m := by
  obtain ⟨m1, mR1, rfl, hd1, hSl1, hR1⟩ := sep_iff.mp
    (by framecalc using hm : (FmpzMpolySlot (p + 64#64) ⋆ _) m)
  obtain ⟨D1, h1⟩ := fmpzMpolySlot_to_reg_dom hSl1
  have hm1 := sep_iff.mpr ⟨m1, mR1, rfl, hd1, h1, hR1⟩
  obtain ⟨m2, mR2, hEq2, hd2, hSl2, hR2⟩ := sep_iff.mp
    (by framecalc using hm1 : (FmpzMpolySlot (p + 104#64) ⋆ _) (m1.union mR1))
  obtain ⟨D2, h2⟩ := fmpzMpolySlot_to_reg_dom hSl2
  have hm2 := sep_iff.mpr ⟨m2, mR2, hEq2, hd2, h2, hR2⟩
  have hSl := caFullSlot_of_cells_144 (m := m1.union mR1) (by framecalc using hm2)
  obtain ⟨mS, mRS, hEqS, hdS, ⟨DS, hS⟩, hRS⟩ := sep_iff.mp hSl
  have hm3 := sep_iff.mpr ⟨mS, mRS, hEqS, hdS, hS, hRS⟩
  have hD12 := sep_mono (P := MemDom D1 ⋆ MemDom D2) (P' := MemDom (fun k => D1 k ∨ D2 k))
    (fun _ h => memDom_sep_merge h)
      (by framecalc using hm3 : ((MemDom D1 ⋆ MemDom D2) ⋆ _) (m1.union mR1))
  have hD12S := sep_mono (P := MemDom (fun k => D1 k ∨ D2 k) ⋆ MemDom DS)
    (P' := MemDom (fun k => (D1 k ∨ D2 k) ∨ DS k)) (fun _ h => memDom_sep_merge h)
    (by framecalc using hD12 : ((MemDom (fun k => D1 k ∨ D2 k) ⋆ MemDom DS) ⋆ _) (m1.union mR1))
  have hsp : ((CaHdrSlot p ⋆ MemDom (fun k => (D1 k ∨ D2 k) ∨ DS k)) ⋆ FR) (m1.union mR1) := by
    framecalc using hD12S
  obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨ma, mb, hEq, hd, ⟨_, ha⟩, hb⟩

theorem caFullSlot_of_fmpq_slot_lift {p w0 w8 : BitVec 64} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w8 ⋆ region (p + 16#64) 16 ⋆
      FmpqPolySlot (p + 32#64) ⋆ region (p + 64#64) 40 ⋆ region (p + 104#64) 40 ⋆ FR) m) :
    (CaFullSlot p ⋆ FR) m := by
  obtain ⟨m1, mR1, rfl, hd1, hSl1, hR1⟩ := sep_iff.mp
    (by framecalc using hm : (FmpqPolySlot (p + 32#64) ⋆ _) m)
  obtain ⟨D1, h1⟩ := fmpqPolySlot_to_reg_dom hSl1
  have hm1 := sep_iff.mpr ⟨m1, mR1, rfl, hd1, h1, hR1⟩
  have hSl := caFullSlot_of_cells_144 (m := m1.union mR1) (by framecalc using hm1)
  obtain ⟨mS, mRS, hEqS, hdS, ⟨DS, hS⟩, hRS⟩ := sep_iff.mp hSl
  have hm2 := sep_iff.mpr ⟨mS, mRS, hEqS, hdS, hS, hRS⟩
  have hDS := sep_mono (P := MemDom D1 ⋆ MemDom DS) (P' := MemDom (fun k => D1 k ∨ DS k))
    (fun _ h => memDom_sep_merge h)
      (by framecalc using hm2 : ((MemDom D1 ⋆ MemDom DS) ⋆ _) (m1.union mR1))
  have hsp : ((CaHdrSlot p ⋆ MemDom (fun k => D1 k ∨ DS k)) ⋆ FR) (m1.union mR1) := by
    framecalc using hDS
  obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨ma, mb, hEq, hd, ⟨_, ha⟩, hb⟩

theorem fmpzMpolyAt_to_slot_lift {st : PoolState} {p : BitVec 64} {P : FmpzMpoly} {m : Mem 64}
    (h : FmpzMpolyAt st p P m) (hNvLt : P.nvars < 2 ^ 64) : FmpzMpolySlot p m := by
  obtain ⟨cP, eP, hs, cT, eT, hCan, _, hHs, hAl, hET, _, hC⟩ := h
  have hEncLen : (mpolyEncodeExps P.terms).length = P.terms.length * P.nvars := by
    have haux : ∀ (ts : List MpolyTerm), (∀ t ∈ ts, t.exp.length = P.nvars) →
        (mpolyEncodeExps ts).length = ts.length * P.nvars := by
      intro ts; induction ts with
      | nil => intro _; simp [mpolyEncodeExps]
      | cons t rest ih =>
        intro hall
        simp only [mpolyEncodeExps, List.flatMap_cons, List.length_append, List.length_map,
          List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
        rw [hall t List.mem_cons_self, ih (fun u hu => hall u (List.mem_cons_of_mem _ hu)),
          Nat.add_comm]
    exact haux P.terms (fun t ht => (hCan.1 t ht).2)
  refine ⟨hs.length + cT.length, cP, eP, BitVec.ofNat 64 P.nvars, P.terms.length,
    hs ++ cT, mpolyEncodeExps P.terms ++ eT, by simp [hHs], by simp, hAl, ?_, hC⟩
  rw [List.length_append, hEncLen, hET, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNvLt, hHs,
    Nat.add_mul]

theorem caFullAt_retire_to_ctx {L : CaCtxLayout} {ctx p : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {FR : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p x ⋆ FR) m) :
    ∃ ar', ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ FR) m := by
  have hSl := sep_mono (P := CaFullAt st p x) (P' := CaFullSlot p) (fun _ => caFullAt_to_caFullSlot)
    (by framecalc using hm : (CaFullAt st p x ⋆ _) m)
  obtain ⟨ar1, har1, hE1, hm1⟩ := caCtxFullAt_retire_slot har
    (by framecalc using hSl : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot p ⋆ FR) m)
  obtain ⟨ar2, har2, hE2, hm2⟩ := caCtxFullAt_retire_region (n := 144) (m := m) har1 (by omega)
    (by dsimp only [CaHdrSlot] at hm1; framecalc using hm1)
  exact ⟨ar2, har2, ArenaState.Extends.trans hE1 hE2, hm2⟩

theorem caFullSlot_retire_to_ctx {L : CaCtxLayout} {ctx p : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {FR : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot p ⋆ FR) m) :
    ∃ ar', ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ FR) m := by
  obtain ⟨ar1, har1, hE1, hm1⟩ := caCtxFullAt_retire_slot har hm
  obtain ⟨ar2, har2, hE2, hm2⟩ := caCtxFullAt_retire_region (n := 144) (m := m) har1 (by omega)
    (by dsimp only [CaHdrSlot] at hm1; framecalc using hm1)
  exact ⟨ar2, har2, ArenaState.Extends.trans hE1 hE2, hm2⟩

theorem mpoly_const_eval (nv : Nat) (c : Int) (v : Nat → CComplex) :
    evalMpolyC ⟨nv, [⟨c, List.replicate nv 0⟩]⟩ v = (CReal.ofRat (c : Rat), 0) := by
  have h1 : ∀ (i k : Nat), evalMonomialCAux v i (List.replicate k 0) = (1, 0) := by
    intro i k; induction k generalizing i with
    | zero => rfl
    | succ k' ih =>
      simp only [List.replicate_succ, evalMonomialCAux, caComplexPow, ih (i + 1)]
      change (1 : CComplex) * 1 = 1; grind
  unfold evalMpolyC; simp only [List.foldl_cons, List.foldl_nil, h1]
  change (0 : CComplex) + (CReal.ofRat (c : Rat), 0) * 1 = (CReal.ofRat (c : Rat), 0); grind

theorem mpoly_const_canonical (nv : Nat) (c : Int) (hc : c ≠ 0) :
    mpolyIsCanonical ⟨nv, [⟨c, List.replicate nv 0⟩]⟩ :=
  ⟨fun t ht => by cases List.mem_singleton.mp ht; exact ⟨hc, List.length_replicate⟩, trivial⟩

theorem mpoly_const_u32 (nv : Nat) (c : Int) :
    mpolyExpsU32 [⟨c, List.replicate nv 0⟩] := fun t ht e he => by
  cases List.mem_singleton.mp ht
  have : e = 0 := List.eq_of_mem_replicate he
  omega

theorem mpolyEncodeExps_const (nv : Nat) (c : Int) :
    mpolyEncodeExps [⟨c, List.replicate nv 0⟩] = List.replicate nv 0#32 := by
  unfold mpolyEncodeExps
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_replicate]

theorem caComplexDiv_rat_num_den (q : Rat) :
    caComplexDiv (CReal.ofRat (q.num : Rat), 0) (CReal.ofRat (q.den : Rat), 0) = CComplex.ofRat q :=
      by
  have hden0 : (q.den : Rat) ≠ 0 := by
    intro h; have h1 := congrArg Rat.num h
    simp only [Rat.num_natCast] at h1
    have h2 : (q.den : Int) = 0 := h1
    exact q.den_nz (by omega)
  have hdenCNe : CReal.ofRat (q.den : Rat) ≠ 0 := fun h =>
    hden0 (CReal.ofRat_inj.mp (by rwa [CReal.ofRat_zero]))
  have hdivQ : (q.num : Rat) / (q.den : Rat) = q := by
    have h1 : Rat.divInt q.num q.den = q := by
      cases q with
      | mk' num den hnz hred =>
        have hg : num.natAbs.gcd den = 1 := hred
        unfold Rat.divInt mkRat Rat.normalize
        simp [hnz, hg]
    rw [Rat.divInt_eq_div] at h1; exact h1
  have hinv : caComplexInv (CReal.ofRat (q.den : Rat), 0) =
      (CReal.ofRat ((q.den : Rat)⁻¹), 0) := by
    unfold caComplexInv
    have hsq : CReal.ofRat (q.den : Rat) * CReal.ofRat (q.den : Rat) + 0 * 0 =
        CReal.ofRat ((q.den : Rat) * (q.den : Rat)) := by rw [CReal.ofRat_mul]; grind
    apply CComplex.ext
    · change CReal.ofRat (q.den : Rat) *
        (CReal.ofRat (q.den : Rat) * CReal.ofRat (q.den : Rat) + 0 * 0)⁻¹ =
        CReal.ofRat (q.den : Rat)⁻¹
      rw [hsq, ← CReal.ofRat_inv, ← CReal.ofRat_mul]
      congr 1
      have hmulInv : ((q.den : Rat) * (q.den : Rat))⁻¹ * (q.den : Rat) = (q.den : Rat)⁻¹ := by
        have h1 : ((q.den : Rat) * (q.den : Rat)) * ((q.den : Rat)⁻¹ * (q.den : Rat)⁻¹) = 1 := by
          rw [Rat.mul_assoc, ← Rat.mul_assoc (q.den : Rat) (q.den : Rat)⁻¹,
              Rat.mul_inv_cancel _ hden0, Rat.one_mul, Rat.mul_inv_cancel _ hden0]
        have h2 : ((q.den : Rat) * (q.den : Rat))⁻¹ = (q.den : Rat)⁻¹ * (q.den : Rat)⁻¹ := by
          have hsq0 : (q.den : Rat) * (q.den : Rat) ≠ 0 := fun h0 => by
            rcases Rat.mul_eq_zero.mp h0 with h' | h' <;> exact absurd h' hden0
          have := congrArg (((q.den : Rat) * (q.den : Rat))⁻¹ * ·) h1
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hsq0, Rat.one_mul, Rat.mul_one] at this
          exact this.symm
        rw [h2, Rat.mul_assoc, Rat.inv_mul_cancel _ hden0, Rat.mul_one]
      rw [Rat.mul_comm, hmulInv]
    · change (-0 : CReal) * _ = 0; grind
  unfold caComplexDiv; rw [hinv]
  change CComplex.cMul (CComplex.ofRat (q.num : Rat)) (CComplex.ofRat (q.den : Rat)⁻¹) =
    CComplex.ofRat q
  rw [← CComplex.ofRat_mul, ← Rat.div_def, hdivQ]

/-! ## 2. Reusable Lift Memory Helpers & Branch WPs (`QQ`, `NF`, `MPOLY`) -/

theorem caInitAt_to_caFullSlot {st : PoolState} {p : BitVec 64} {m : Mem 64}
    (h : CaInitAt st p m) : CaFullSlot p m := by
  apply caFullAt_to_caFullSlot (st := st) (x := .rat 0)
  unfold CaInitAt at h; unfold CaFullAt
  have h1 := sep_mono (P := FmpqPolyEmptySlot (p + 32#64)) (P' := region (p + 32#64) 32)
    (fun _ => fmpqPolyEmptySlot_to_region32)
      (by framecalc using h : (FmpqPolyEmptySlot (p + 32#64) ⋆ _) m)
  have h2 := mpolyCells5_to_region40 (p := p + 64#64) (m := m) (by framecalc using h1)
  have h3 := mpolyCells5_to_region40 (p := p + 104#64) (m := m) (by framecalc using h2)
  have h4 := sep_mono (P := region (p + 32#64) 32 ⋆ region (p + 64#64) 40)
    (P' := region (p + 32#64) 72)
    (fun _ h' => region_merge_lift (a := p + 32#64) (n1 := 32) (n2 := 40) (by omega)
      (by rw [show p + 32#64 + BitVec.ofNat 64 32 = p + 64#64 by
          rw [BitVec.add_assoc]; rfl]; exact h'))
    (by framecalc using h3 : ((region (p + 32#64) 32 ⋆ region (p + 64#64) 40) ⋆ _) m)
  have h5 := sep_mono (P := region (p + 32#64) 72 ⋆ region (p + 104#64) 40)
    (P' := region (p + 32#64) 112)
    (fun _ h' => region_merge_lift (a := p + 32#64) (n1 := 72) (n2 := 40) (by omega)
      (by rw [show p + 32#64 + BitVec.ofNat 64 72 = p + 104#64 by
          rw [BitVec.add_assoc]; rfl]; exact h'))
    (by framecalc using h4 : ((region (p + 32#64) 72 ⋆ region (p + 104#64) 40) ⋆ _) m)
  dsimp only [CaFullAt]; framecalc using h5

theorem caFullAt_disjoint_region144 {st : PoolState} {p : BitVec 64} {x : CaElemRef}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 144 ⋆ CaFullAt st p x ⋆ FR) m) : False := by
  have hSl := sep_mono (P := CaFullAt st p x) (P' := CaFullSlot p) (fun _ => caFullAt_to_caFullSlot)
    (by framecalc using hm : (CaFullAt st p x ⋆ _) m)
  obtain ⟨mS, mR, rfl, hd, ⟨D, hH⟩, hR⟩ := sep_iff.mp hSl
  have hm1 := sep_iff.mpr ⟨mS, mR, rfl, hd, hH, hR⟩
  have hpop : ∀ {q : BitVec 64} {R' : Mem 64 → Prop} {m' : Mem 64},
      (region q 144 ⋆ R') m' → ∃ w : BitVec 64, (cell64 q w ⋆ region (q + 8#64) 136 ⋆ R') m' := by
    intro q R' m' h
    have hr := sep_mono (P := region q 144)
      (P' := fun m0 => ∃ w0 w8 : BitVec 64,
        (cell64 q w0 ⋆ cell64 (q + 8#64) w8 ⋆ BigRat.Slot (q + 16#64) ⋆ region (q + 32#64) 112) m0)
      (fun _ h' => caHdrSlot_to_rat_slots h') h
    obtain ⟨ma, mb, hEq, hdj, ⟨w0, w8, ha⟩, hb⟩ := sep_iff.mp hr
    have h1 := sep_iff.mpr ⟨ma, mb, hEq, hdj, ha, hb⟩
    have h8 := sep_mono (P := cell64 (q + 8#64) w8) (P' := region (q + 8#64) 8)
      (fun _ => cell64_to_region8) (by framecalc using h1 : (cell64 (q + 8#64) w8 ⋆ _) m')
    have h16 := sep_mono (P := BigRat.Slot (q + 16#64)) (P' := region (q + 16#64) 16)
      (fun _ => bigRatSlot_to_region16) (by framecalc using h8 : (BigRat.Slot (q + 16#64) ⋆ _) m')
    have h24 :=
      sep_mono (P := region (q + 8#64) 8 ⋆ region (q + 16#64) 16) (P' := region (q + 8#64) 24)
      (fun _ h' => region_merge_lift (a := q + 8#64) (n1 := 8) (n2 := 16) (by omega)
        (by rw [show q + 8#64 + BitVec.ofNat 64 8 = q + 16#64 by
            rw [BitVec.add_assoc]; rfl]; exact h'))
      (by framecalc using h16 : ((region (q + 8#64) 8 ⋆ region (q + 16#64) 16) ⋆ _) m')
    have h136 :=
      sep_mono (P := region (q + 8#64) 24 ⋆ region (q + 32#64) 112) (P' := region (q + 8#64) 136)
      (fun _ h' => region_merge_lift (a := q + 8#64) (n1 := 24) (n2 := 112) (by omega)
        (by rw [show q + 8#64 + BitVec.ofNat 64 24 = q + 32#64 by
            rw [BitVec.add_assoc]; rfl]; exact h'))
      (by framecalc using h24 : ((region (q + 8#64) 24 ⋆ region (q + 32#64) 112) ⋆ _) m')
    exact ⟨w0, by framecalc using h136⟩
  obtain ⟨w1, hm2⟩ := hpop (by framecalc using hm1 : (region p 144 ⋆ _) (mS.union mR))
  obtain ⟨w2, hm3⟩ :=
    hpop (by dsimp only [CaHdrSlot] at hm2; framecalc using hm2 : (region p 144 ⋆ _) (mS.union mR))
  obtain ⟨_, hm4⟩ := store_cell64 (m := mS.union mR) (w2 + 1#64)
    (by framecalc using hm3 : (cell64 p w1 ⋆ _) (mS.union mR))
  have h1 : loadVal (storeMem (mS.union mR) i64 p (w2 + 1#64)) i64 p = some (w2 + 1#64) :=
    loadVal_cell64 (by framecalc using hm4)
  have h2 : loadVal (storeMem (mS.union mR) i64 p (w2 + 1#64)) i64 p = some w2 :=
    loadVal_cell64 (by framecalc using hm4)
  have hEq := Option.some.inj (h1.symm.trans h2)
  have h10 : (1#64 : BitVec 64) = 0#64 := by
    have ha : w2 + 1#64 - w2 = 1#64 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have hb : w2 - w2 = 0#64 := BitVec.sub_self w2
    exact ha.symm.trans ((congrArg (· - w2) hEq).trans hb)
  exact absurd h10 (by decide)

theorem caReadable_in_sep {L : CaCtxLayout} {ctx xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {A R1 : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ A ⋆
      (fun mR => CaReadable L st cs mR xPtr x ∧ R1 mR)) m) :
    CaReads st m xPtr x := by
  obtain ⟨mCtx, mRest, rfl, hd1, hCtx, hRest⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (A ⋆ _)) m)
  obtain ⟨mA, mR, rfl, _, _, hRd, hR1⟩ := sep_iff.mp hRest
  have hsub : memSub (mCtx.union mR) (mCtx.union (mA.union mR)) := by
    intro k v hk; simp only [union_eq, getElem?_union] at hk ⊢
    cases hr : mR[k]? with
    | some vr => simp only [hr, Option.or] at hk ⊢; exact hk
    | none =>
      cases hs : mA[k]? with
      | none => simp only [hr, Option.or] at hk ⊢; exact hk
      | some ws =>
        exfalso; apply (eq_empty_iff_forall_not_mem.mp hd1 k)
        rw [inter_eq, mem_inter_iff]
        exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
          cases hc : mCtx[k]? with
          | none => simp [hr, hc, Option.or] at hk
          | some _ => rfl),
          by
            rw [union_eq, mem_union_iff]; exact Or.inl
                                            (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
                                              (by rw [hs]; rfl))⟩
  have hdCR : mCtx.inter mR = ∅ := by
    rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
    by_cases hmR : k ∈ mR
    · simp only [hmR, ↓reduceIte]
      have hnone : mCtx[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmC =>
        (eq_empty_iff_forall_not_mem.mp hd1 k) (by
          rw [inter_eq, mem_inter_iff]
          exact ⟨hmC, by rw [union_eq, mem_union_iff]; exact Or.inr hmR⟩)
      rw [hnone]
    · simp only [hmR, ↓reduceIte]
  exact CaReads.mono_mem hsub (caReadable_to_caReads_full
    (sep_iff.mpr ⟨mCtx, mR, rfl, hdCR, hCtx, hRd, hR1⟩))

theorem caFullAt_retire_to_ctx_any_st {L : CaCtxLayout} {ctx p : BitVec 64}
    {st st' : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {FR : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st' ar cs ⋆ CaFullAt st p x ⋆ FR) m) :
    ∃ ar', ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st' ar' cs ⋆ FR) m := by
  have hSl := sep_mono (P := CaFullAt st p x) (P' := CaFullSlot p) (fun _ => caFullAt_to_caFullSlot)
    (by framecalc using hm : (CaFullAt st p x ⋆ _) m)
  exact caFullSlot_retire_to_ctx har (by framecalc using hSl)

theorem caFullAt_sep_to_readable {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st p x ⋆ R) m) :
    CaReadable L st cs m p x ∧ (CaFullAt st p x ⋆ R) m :=
  ⟨Or.inl (caFullAt_to_caReads hm), hm⟩

theorem ca_lift_retire_hdr {L : CaCtxLayout} {ctx resPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R1 R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf)
    (hRet : ∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
      ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
      ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m')
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆ R1) m) :
    ∃ ar', ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ CaFullSlot resPtr ⋆ R) m :=
  hRet st ar (CaFullSlot resPtr) m har (by framecalc using hm)

theorem ca_lift_zero_u32_loop_step {p : BitVec 64} {es : List (BitVec 32)} {i : Nat}
    {FR : Mem 64 → Prop} {m : Mem 64} (hi : i < es.length)
    (hm : (array (t := i32) p es ⋆ FR) m) :
    storeOk m i32 (p + BitVec.ofNat 64 i * 4#64) ∧
      (array (t := i32) p (es.set i 0#32) ⋆ FR)
        (storeMem m i32 (p + BitVec.ofNat 64 i * 4#64) 0#32) := by
  have h4 : BitVec.ofNat 64 i * 4#64 = BitVec.ofNat 64 (i32.bytes * i) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]; rfl
  rw [h4]
  exact store_array (t := i32) (a := p) (xs := es) (i := i) 0#32 (by decide) hi hm


theorem caCtxCoreAt_00_eq_full (L : CaCtxLayout) (ctxPtr : BitVec 64)
    (st : PoolState) (ar : ArenaState) (cs : CaCtxState) :
    CaCtxCoreAt L ctxPtr st ar cs 0 0 = CaCtxFullAt L ctxPtr st ar cs := by
  funext m; apply propext; unfold CaCtxCoreAt CaCtxFullAt
  simp only [Nat.add_zero]
  exact ⟨fun ⟨h1, _, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1.2.2.1, h1.2.2.2.1, h2⟩⟩

theorem ca_lift_copy_pre_reassoc {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (B ⋆ A)) m) : (A ⋆ (B ⋆ C)) m := by
  obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp h
  obtain ⟨mb1, mb2, rfl, hd2, hb1, hb2⟩ := sep_iff.mp hb
  have h1 : (B ⋆ C) (mb1.union ma) := sep_iff.mpr ⟨mb1, ma, rfl, by
    rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
    by_cases hka : k ∈ ma
    · simp only [hka, ↓reduceIte]
      have hnone : mb1[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkb1 =>
        (eq_empty_iff_forall_not_mem.mp hd k) (by
          rw [inter_eq, mem_inter_iff]
          exact ⟨hka, by rw [union_eq, mem_union_iff]; exact Or.inl hkb1⟩)
      rw [hnone]
    · simp only [hka, ↓reduceIte], hb1, ha⟩
  exact sep_iff.mpr ⟨mb2, mb1.union ma, by
    rw [← hEq]; ext k; simp only [union_eq, getElem?_union]
    cases hma : ma[k]? <;> cases hmb1 : mb1[k]? <;> cases hmb2 : mb2[k]? <;> simp [Option.or]
    all_goals (exfalso; first
      | exact (eq_empty_iff_forall_not_mem.mp hd k) (by
          rw [inter_eq, mem_inter_iff]
          exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hma]; rfl),
            by rw [union_eq, mem_union_iff]; first
              | exact Or.inl (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hmb1]; rfl))
              | exact Or.inr (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hmb2]; rfl))⟩)
      | exact (eq_empty_iff_forall_not_mem.mp hd2 k) (by
          rw [inter_eq, mem_inter_iff]
          exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hmb1]; rfl),
                 Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hmb2]; rfl)⟩)),
    by
      rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
      by_cases hk : k ∈ mb1.union ma
      · simp only [hk, ↓reduceIte]
        rw [union_eq, mem_union_iff] at hk
        have hnone : mb2[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkb2 => by
          rcases hk with hkb1 | hka
          · exact (eq_empty_iff_forall_not_mem.mp hd2 k)
              (by rw [inter_eq, mem_inter_iff]; exact ⟨hkb1, hkb2⟩)
          · exact (eq_empty_iff_forall_not_mem.mp hd k) (by
              rw [inter_eq, mem_inter_iff]
              exact ⟨hka, by rw [union_eq, mem_union_iff]; exact Or.inr hkb2⟩)
        rw [hnone]
      · simp only [hk, ↓reduceIte], hb2, h1⟩


theorem ca_lift_exec_alias_wp {Γ : Env} {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {J : Cont [i64]}
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hst : st.Wf) (har : ar.Wf) (hxWf : CaElemWf cs x)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m)
    (hQ0 : ∀ (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctx st ar' cs ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hJoin : ∀ (xs : Tup Val [i64]) (m1 : Mem 64),
      (match xs with
       | (xPtr', ()) =>
         ∃ (ar1 : ArenaState) (R1 : Mem 64 → Prop),
           ar1.Wf ∧ ar.Extends ar1 ∧
           (CaCtxFullAt L ctx st ar1 cs ⋆ CaHdrSlot resPtr ⋆
             (fun mR => CaReadable L st cs mR xPtr' x ∧ R1 mR)) m1 ∧
           (∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
             ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
             ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧
               (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m')) →
      J xs m1) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var resPtr, Arg.var xPtr, ()) } fun pEq =>
       Expr.jnz (Arg.var pEq.fst)
         (Expr.call "ca_field_arena_alloc" (as := [i64, i64]) (bs := [i64])
           (Arg.var L.arenaPtr, Arg.imm 144, ()) fun pSrc =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var pSrc.fst, Arg.imm 0, ()) } fun pNull =>
          Expr.jnz (Arg.var pNull.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
            (Expr.call "ca_init" (as := [i64]) (bs := []) (Arg.var pSrc.fst, ()) fun _ =>
             Expr.call "ca_copy_struct" (as := [i64, i64, i64]) (bs := [i64])
               (Arg.var ctx, Arg.var pSrc.fst, Arg.var xPtr, ()) fun pRc =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var pRc.fst, Arg.imm 0, ()) } fun pFail =>
             Expr.jnz (Arg.var pFail.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
               (Expr.jump J (Arg.var pSrc.fst, ()))))
         (Expr.jump J (Arg.var xPtr, ()))) m := by
  by_cases hEq : resPtr = xPtr
  · subst hEq
    wp_unfold
    unfold CaUnaryPre at hm; simp only [↓reduceIte] at hm
    have hmDrop : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st resPtr x ⋆ R) m := by
      have h := sep_mono (P := fun mR => (¬resPtr = resPtr → CaReadable L st cs mR resPtr x) ∧ R mR)
        (P' := R) (fun _ h => h.2)
        (by framecalc using hm :
          ((fun mR => (¬resPtr = resPtr → CaReadable L st cs mR resPtr x) ∧ R mR) ⋆ _) m)
      framecalc using h
    obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena
      (by framecalc using hmDrop : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, FA ⋆ CaFullAt st resPtr x ⋆ R, har, by framecalc using hSpA,
      fun src m1 hRes => ?_⟩
    rcases hRes with ⟨hNull, hm1⟩ | ⟨_, hNonNull, _, har1, hE1, hm1⟩
    · have hm1C := hReA ar (CaFullAt st resPtr x ⋆ R) m1 (by framecalc using hm1)
      have hSl := sep_mono (P := CaFullAt st resPtr x) (P' := CaFullSlot resPtr)
        (fun _ => caFullAt_to_caFullSlot)
        (by framecalc using hm1C : (CaFullAt st resPtr x ⋆ _) m1)
      wp_unfold; fbranch _h0 hbad0
      · exact hQ0 ar m1 har (ArenaState.Extends.refl ar) (by framecalc using hSl)
      · exact absurd hNull hbad0
    · have hal144 :
        ((if BitVec.toNat (144 : BitVec 64) = 0 then 8 else BitVec.toNat (144 : BitVec 64)) + 7) /
          8 * 8 = 144 := by decide
      rw [hal144] at har1 hE1 hm1
      have hm1C := hReA (ar.bump 144) (region src 144 ⋆ CaFullAt st resPtr x ⋆ R) m1
        (by framecalc using hm1)
      have hSrcNe : src ≠ resPtr := fun hsr => by
        subst hsr; exact caFullAt_disjoint_region144 (m := m1) (by framecalc using hm1C)
      wp_unfold; fbranch hbad0 _hNz; · exact absurd hbad0 hNonNull
      refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
      refine ⟨st, CaCtxFullAt L ctx st (ar.bump 144) cs ⋆ CaFullAt st resPtr x ⋆ R, hst,
        by dsimp only [CaHdrSlot]; framecalc using hm1C, fun m2 hm2 => ?_⟩
      have hSrcSl := sep_mono (P := CaInitAt st src) (P' := CaFullSlot src)
        (fun _ => caInitAt_to_caFullSlot) (by framecalc using hm2 : (CaInitAt st src ⋆ _) m2)
      refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
      refine Or.inl ⟨L, st, ar.bump 144, cs, x, CaFullAt st resPtr x ⋆ R, hst, har1, hxWf,
        ?_, fun rcC ar2 m3 _ har2 hE12 => ⟨fun _ hm3 => ?_, fun _ hm3 => ?_⟩⟩
      · unfold CaUnaryPre; simp only [hSrcNe, ↓reduceIte]
        have hPre : ((fun mR => (src ≠ resPtr → CaReadable L st cs mR resPtr x) ∧
            (CaFullAt st resPtr x ⋆ R) mR) ⋆
            (CaFullSlot src ⋆ CaCtxFullAt L ctx st (ar.bump 144) cs)) m2 :=
          sep_mono (P := CaFullAt st resPtr x ⋆ R)
            (P' := fun mR => (src ≠ resPtr → CaReadable L st cs mR resPtr x) ∧
              (CaFullAt st resPtr x ⋆ R) mR)
            (fun _ h => ⟨fun _ => (caFullAt_sep_to_readable h).1, h⟩)
            (by framecalc using hSrcSl : ((CaFullAt st resPtr x ⋆ R) ⋆ _) m2)
        exact ca_lift_copy_pre_reassoc hPre
      · wp_unfold; fbranch hbad0 _hNz; · exact absurd hbad0 (by decide)
        have hResSl := sep_mono (P := CaFullAt st resPtr x) (P' := CaFullSlot resPtr)
          (fun _ => caFullAt_to_caFullSlot)
          (by framecalc using hm3 : (CaFullAt st resPtr x ⋆ _) m3)
        obtain ⟨ar3, har3, hE23, hm3'⟩ := caCtxFullAt_retire_slot (m := m3) har2
          (by framecalc using hResSl)
        have hRdSrc := sep_mono (P := CaFullAt st src x ⋆ R)
          (P' := fun mR => CaReadable L st cs mR src x ∧ (CaFullAt st src x ⋆ R) mR)
          (fun _ => caFullAt_sep_to_readable)
          (by framecalc using hm3' : ((CaFullAt st src x ⋆ R) ⋆ _) m3)
        exact hJoin (src, ()) m3 ⟨ar3, CaFullAt st src x ⋆ R, har3,
          ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12 hE23),
          by framecalc using hRdSrc,
          fun st' ar' FR m' har' hm' => by
            obtain ⟨ar'', har'', hE'', hm''⟩ := caFullAt_retire_to_ctx_any_st (FR := FR ⋆ R)
              (m := m') har' (by framecalc using hm')
            exact ⟨ar'', har'', hE'', by framecalc using hm''⟩⟩
      · wp_unfold; fbranch _h0 hbad0
        · obtain ⟨ar3, har3, hE23, hm3'⟩ := caFullSlot_retire_to_ctx (m := m3) har2
            (by framecalc using hm3)
          have hSl := sep_mono (P := CaFullAt st resPtr x) (P' := CaFullSlot resPtr)
            (fun _ => caFullAt_to_caFullSlot)
            (by framecalc using hm3' : (CaFullAt st resPtr x ⋆ _) m3)
          exact hQ0 ar3 m3 har3
            (ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12 hE23))
            (by framecalc using hSl)
        · exact absurd rfl hbad0
  · wp_unfold; fbranch hBadEq _hNe; · exact absurd hBadEq hEq
    unfold CaUnaryPre at hm; simp only [hEq, ↓reduceIte] at hm
    obtain ⟨ar1, har1, hE1, hm1⟩ := caCtxFullAt_retire_slot har
      (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆ _) m)
    have hRd : (CaCtxFullAt L ctx st ar1 cs ⋆ CaHdrSlot resPtr ⋆
        (fun mR => CaReadable L st cs mR xPtr x ∧ R mR)) m := by
      have h := sep_mono (P := fun mR => (¬resPtr = xPtr → CaReadable L st cs mR xPtr x) ∧ R mR)
        (P' := fun mR => CaReadable L st cs mR xPtr x ∧ R mR)
        (fun _ ⟨h1, h2⟩ => ⟨h1 hEq, h2⟩)
        (by framecalc using hm1 :
          ((fun mR => (¬resPtr = xPtr → CaReadable L st cs mR xPtr x) ∧ R mR) ⋆ _) m)
      framecalc using h
    exact hJoin (xPtr, ()) m ⟨ar1, R, har1, hE1, hRd,
      fun _ ar' _ _ har' hm' => ⟨ar', har', ArenaState.Extends.refl _, hm'⟩⟩

theorem ca_lift_mpoly_init_withDom {p : BitVec 64} {nv : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) ⋆ F) m) :
    ∃ d : BitVec 64 → Prop,
      (WithDom (fun m0 => ∃ c e : BitVec 64,
        (cell64 p c ⋆ cell64 (p + 8#64) e ⋆ cell64 (p + 16#64) 0#64 ⋆
         cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) m0) d ⋆ F) m := by
  obtain ⟨m0, mR, hEq, hd, hCells, hR⟩ := sep_iff.mp hm
  exact
    ⟨fun k => k ∈ m0, sep_iff.mpr ⟨m0, mR, hEq, hd, ⟨⟨0#64, 0#64, hCells⟩, fun _ => Iff.rfl⟩, hR⟩⟩

theorem ca_lift_const_mpoly_pack {st : PoolState} {p cP eP h0 : BitVec 64}
    {nv al : Nat} {c : Int} {cT : List (BitVec 64)} {es' : List (BitVec 32)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hcNz : c ≠ 0) (hAl1 : 1 ≤ al) (hAlLt : al < 2 ^ 56)
    (hCs : 1 + cT.length = al) (hLN : es'.length = al * nv)
    (hZ : ∀ k (hk : k < nv), es'[k]'(by
      have := Nat.le_mul_of_pos_left nv hAl1; omega) = 0#32)
    (hDen : BigInt.Denotes st h0 c)
    (hm : (cell64 p cP ⋆ cell64 (p + 8#64) eP ⋆ cell64 (p + 16#64) 1#64 ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 al) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      cell64 cP h0 ⋆ array64 (cP + 8#64) cT ⋆ array (t := i32) eP es' ⋆ F) m) :
    (FmpzMpolyAt st p ⟨nv, [⟨c, List.replicate nv 0⟩]⟩ ⋆ F) m := by
  have hSplit : es' = List.replicate nv 0#32 ++ es'.drop nv := by
    have htake : es'.take nv = List.replicate nv 0#32 := by
      have hle : nv ≤ al * nv := Nat.le_mul_of_pos_left nv hAl1
      apply List.ext_getElem (by simp [List.length_take, hLN, Nat.min_eq_left hle])
      intro k hk1 _
      simp only [List.getElem_take, List.getElem_replicate]
      exact hZ k (by simp [List.length_take] at hk1; omega)
    rw [← htake, List.take_append_drop]
  let P : FmpzMpoly := ⟨nv, [⟨c, List.replicate nv 0⟩]⟩
  have hAlEq : [h0].length + cT.length = al := by simp; omega
  have hsp :
    ((cell64 p cP ⋆ cell64 (p + 8#64) eP ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ([h0].length + cT.length)) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cP ([h0] ++ cT) ⋆ array (t := i32) eP (mpolyEncodeExps P.terms ++ es'.drop nv)) ⋆
        F) m := by
    rw [hAlEq, mpolyEncodeExps_const, ← hSplit]
    simp only [P, List.length_singleton, List.cons_append, List.nil_append, array64]
    framecalc using hm
  obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨ma, mb, hEq, hd,
    ⟨cP, eP, [h0], cT, es'.drop nv, mpoly_const_canonical nv c hcNz, mpoly_const_u32 nv c,
     rfl, by omega, by simp [List.length_drop, hLN, ← hAlEq, Nat.add_mul, Nat.one_mul],
     ⟨hDen, trivial⟩, ha⟩, hb⟩

theorem ca_lift_qq_mpoly_nz_fail_den {L : CaCtxLayout}
    {ctx resPtr xPtr' dstFi cNP eNP : BitVec 64} {st : PoolState} {ar3 : ArenaState}
    {cs : CaCtxState} {q : Rat} {es : List Nat} {alN : Nat}
    {csN : List (BitVec 64)} {esN : List (BitVec 32)} {dD' : BitVec 64 → Prop}
    {FA R1 R : Mem 64 → Prop} {m7 : Mem 64}
    (har3 : ar3.Wf) (hEsLt24 : es.length < 2 ^ 24) (hAlNLt : alN < 2 ^ 56)
    (hCsN : csN.length = alN) (hEsN : esN.length = alN * es.length)
    (hReA : ∀ ar' F' m', (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ F') m' →
      (CaCtxFullAt L ctx st ar' cs ⋆ F') m')
    (hRet : ∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
      ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
      ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m')
    (hm7 : (FlintArenaAt L.arenaPtr ar3 ⋆ WithDom (FmpzMpolySlot (resPtr + 104#64)) dD' ⋆
      FA ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
      BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
      cell64 (resPtr + 64#64) cNP ⋆ cell64 (resPtr + 72#64) eNP ⋆
      cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) (BitVec.ofNat 64 alN) ⋆
      cell64 (resPtr + 96#64) (BitVec.ofNat 64 es.length) ⋆
      array64 cNP csN ⋆ array (t := i32) eNP esN ⋆
      (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m7) :
    ∃ ar4, ar4.Wf ∧ ar3.Extends ar4 ∧ (CaCtxFullAt L ctx st ar4 cs ⋆ CaFullSlot resPtr ⋆ R) m7 := by
  obtain ⟨mD, mRD, hEqD, hdD, ⟨hDSl, _⟩, hRD⟩ := sep_iff.mp
    (by framecalc using hm7 : (WithDom (FmpzMpolySlot (resPtr + 104#64)) dD' ⋆ _) m7)
  have hm7u := sep_iff.mpr ⟨mD, mRD, hEqD, hdD, hDSl, hRD⟩
  have hm7C := hReA ar3 (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
    BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
    cell64 (resPtr + 64#64) cNP ⋆ cell64 (resPtr + 72#64) eNP ⋆
    cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) (BitVec.ofNat 64 alN) ⋆
    cell64 (resPtr + 96#64) (BitVec.ofNat 64 es.length) ⋆
    array64 cNP csN ⋆ array (t := i32) eNP esN ⋆ FmpzMpolySlot (resPtr + 104#64) ⋆
    (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m7 (by framecalc using hm7u)
  have hm7d := sep_mono (P := fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR) (P' := R1)
    (fun _ hx => hx.2)
      (by framecalc using hm7C : ((fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR) ⋆ _) m7)
  have hR16 := sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := region (resPtr + 16#64) 16)
    (fun _ => bigRatAtRat_to_region16)
      (by framecalc using hm7d : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m7)
  have hR32 := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64)) (P' := region (resPtr + 32#64) 32)
    (fun _ => fmpqPolyEmptySlot_to_region32)
      (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m7)
  have hNSl : (FmpzMpolySlot (resPtr + 64#64) ⋆
      (CaCtxFullAt L ctx st ar3 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
       region (resPtr + 16#64) 16 ⋆ region (resPtr + 32#64) 32 ⋆
       FmpzMpolySlot (resPtr + 104#64) ⋆ R1)) m7 := by
    have hsp : ((cell64 (resPtr + 64#64) cNP ⋆ cell64 (resPtr + 64#64 + 8#64) eNP ⋆
        cell64 (resPtr + 64#64 + 16#64) (BitVec.ofNat 64 0) ⋆
        cell64 (resPtr + 64#64 + 24#64) (BitVec.ofNat 64 alN) ⋆
        cell64 (resPtr + 64#64 + 32#64) (BitVec.ofNat 64 es.length) ⋆
        array64 cNP csN ⋆ array (t := i32) eNP esN) ⋆
        (CaCtxFullAt L ctx st ar3 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
         region (resPtr + 16#64) 16 ⋆ region (resPtr + 32#64) 32 ⋆
         FmpzMpolySlot (resPtr + 104#64) ⋆ R1)) m7 := by framecalc using hR32
    obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
    exact sep_iff.mpr ⟨ma, mb, hEq, hd,
      ⟨alN, cNP, eNP, BitVec.ofNat 64 es.length, 0, csN, esN, Nat.zero_le _, hCsN, by omega,
       by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hEsN, ha⟩, hb⟩
  have hSl := caFullSlot_of_mpoly_slots_lift (m := m7) (by framecalc using hNSl)
  exact ca_lift_retire_hdr (m := m7) har3 hRet (by framecalc using hSl)

theorem ca_lift_mpoly_slot_reg_retire {L : CaCtxLayout} {ctx resPtr dstFi : BitVec 64}
    {st st' : PoolState} {ar2 : ArenaState} {cs : CaCtxState}
    {R1 R : Mem 64 → Prop} {m : Mem 64}
    (har2 : ar2.Wf)
    (hRet : ∀ (st0 : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
      ar'.Wf → (CaCtxFullAt L ctx st0 ar' cs ⋆ FR ⋆ R1) m' →
      ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st0 ar'' cs ⋆ FR ⋆ R) m')
    (hm : (CaCtxFullAt L ctx st' ar2 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
      BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
      FmpzMpolySlot (resPtr + 64#64) ⋆ region (resPtr + 104#64) 40 ⋆ R1) m) :
    ∃ ar3, ar3.Wf ∧ ar2.Extends ar3 ∧ (CaCtxFullAt L ctx st' ar3 cs ⋆ CaFullSlot resPtr ⋆ R) m := by
  have hR16 := sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := region (resPtr + 16#64) 16)
    (fun _ => bigRatAtRat_to_region16)
      (by framecalc using hm : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m)
  have hR32 := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64)) (P' := region (resPtr + 32#64) 32)
    (fun _ => fmpqPolyEmptySlot_to_region32)
      (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m)
  obtain ⟨mS, mRS, hEqS, hdS, hSlS, hRS⟩ := sep_iff.mp
    (by framecalc using hR32 : (FmpzMpolySlot (resPtr + 64#64) ⋆ _) m)
  obtain ⟨DS, hDS⟩ := fmpzMpolySlot_to_reg_dom hSlS
  have hms := sep_iff.mpr ⟨mS, mRS, hEqS, hdS, hDS, hRS⟩
  have hSl := caFullSlot_of_cells_144 (m := m) (by framecalc using hms)
  obtain ⟨mC, mRC, hEqC, hdC, ⟨DC, hC⟩, hRC⟩ := sep_iff.mp hSl
  have hmc := sep_iff.mpr ⟨mC, mRC, hEqC, hdC, hC, hRC⟩
  have hDm := sep_mono (P := MemDom DS ⋆ MemDom DC) (P' := MemDom (fun k => DS k ∨ DC k))
    (fun _ h => memDom_sep_merge h) (by framecalc using hmc : ((MemDom DS ⋆ MemDom DC) ⋆ _) m)
  have hSlF : (CaFullSlot resPtr ⋆ (CaCtxFullAt L ctx st' ar2 cs ⋆ R1)) m := by
    have hsp : ((CaHdrSlot resPtr ⋆ MemDom (fun k => DS k ∨ DC k)) ⋆
        (CaCtxFullAt L ctx st' ar2 cs ⋆ R1)) m := by framecalc using hDm
    obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
    exact sep_iff.mpr ⟨ma, mb, hEq, hd, ⟨_, ha⟩, hb⟩
  exact ca_lift_retire_hdr (m := m) har2 hRet (by framecalc using hSlF)

theorem ca_lift_mpoly_raw_q {st : PoolState} {resPtr : BitVec 64} {num1 den1 : FmpzMpoly}
    {F : Mem 64 → Prop} {m : Mem 64} (hNv : num1.nvars = den1.nvars) (hDenNe : den1.terms ≠ [])
    (hm : (FmpzMpolyAt st (resPtr + 64#64) num1 ⋆ FmpzMpolyAt st (resPtr + 104#64) den1 ⋆ F) m) :
    (FmpzMpolyQRawAt st (resPtr + 64#64) ⟨num1, den1⟩ ⋆ F) m := by
  have hsp :
    ((FmpzMpolyAt st (resPtr + 64#64) num1 ⋆ FmpzMpolyAt st (resPtr + 104#64) den1) ⋆ F) m :=
    by framecalc using hm
  obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
  refine sep_iff.mpr ⟨ma, mb, hEq, hd, ⟨hNv, hDenNe, ?_⟩, hb⟩
  rw [show resPtr + 64#64 + 40#64 = resPtr + 104#64 by rw [BitVec.add_assoc]; rfl]; exact ha

theorem ca_lift_mpoly_remap_pre {L : CaCtxLayout} {ctx dstPtr xPtr' srcPtr sfPtr dfPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi dstFi : Nat}
    {num den srcP : FmpzMpoly} {sf df : CaFieldEntry}
    {dSlot : BitVec 64 → Prop} {F R1 : Mem 64 → Prop} {m : Mem 64}
    (hsf : cs.fields[fi]? = some sf) (hdf : cs.fields[dstFi]? = some df)
    (hSfAddr : sfPtr = L.fieldsPtr + BitVec.ofNat 64 (96 * fi))
    (hDfAddr : dfPtr = L.fieldsPtr + BitVec.ofNat 64 (96 * dstFi))
    (hPart : (srcPtr = xPtr' + 64#64 ∧ srcP = num) ∨ (srcPtr = xPtr' + 104#64 ∧ srcP = den))
    (hm : (WithDom (FmpzMpolyInitSlot dstPtr) dSlot ⋆ CaCtxCoreAt L ctx st ar cs 0 0 ⋆
      F ⋆ (fun mR' => CaReadable L st cs mR' xPtr' (.mpolyQ fi num den) ∧ R1 mR')) m) :
    (CaCtxCoreAt L ctx st ar cs 0 0 ⋆ WithDom (FmpzMpolyInitSlot dstPtr) dSlot ⋆
      (fun mR =>
        (FmpzMpolyReads st mR srcPtr srcP ∨
          ∃ xp fi' Nx Dx, CaReadable L st cs mR xp (.mpolyQ fi' Nx Dx) ∧
            ((srcPtr = xp + 64#64 ∧ srcP = Nx) ∨ (srcPtr = xp + 104#64 ∧ srcP = Dx))) ∧
        CaFieldReadable L st cs mR sfPtr sf ∧ CaFieldReadable L st cs mR dfPtr df ∧
        (F ⋆ (fun mR' => CaReadable L st cs mR' xPtr' (.mpolyQ fi num den) ∧ R1 mR')) mR)) m := by
  have h1 := sep_mono
    (P := F ⋆ (fun mR' => CaReadable L st cs mR' xPtr' (.mpolyQ fi num den) ∧ R1 mR'))
    (P' := fun mR =>
      (FmpzMpolyReads st mR srcPtr srcP ∨
        ∃ xp fi' Nx Dx, CaReadable L st cs mR xp (.mpolyQ fi' Nx Dx) ∧
          ((srcPtr = xp + 64#64 ∧ srcP = Nx) ∨ (srcPtr = xp + 104#64 ∧ srcP = Dx))) ∧
      CaFieldReadable L st cs mR sfPtr sf ∧ CaFieldReadable L st cs mR dfPtr df ∧
      (F ⋆ (fun mR' => CaReadable L st cs mR' xPtr' (.mpolyQ fi num den) ∧ R1 mR')) mR)
    (fun mR h => by
      refine ⟨Or.inr ⟨xPtr', fi, num, den, ?_, hPart⟩,
        Or.inr ⟨fi, hsf, hSfAddr⟩, Or.inr ⟨dstFi, hdf, hDfAddr⟩, h⟩
      obtain ⟨_, mSub, rfl, _, _, hRd, _⟩ := sep_iff.mp h
      exact CaReadable.mono_mem memSub_union_right hRd)
    (by framecalc using hm :
      ((F ⋆ (fun mR' => CaReadable L st cs mR' xPtr' (.mpolyQ fi num den) ∧ R1 mR')) ⋆
        (WithDom (FmpzMpolyInitSlot dstPtr) dSlot ⋆ CaCtxCoreAt L ctx st ar cs 0 0)) m)
  rw [sep_assoc]; exact ca_lift_copy_pre_reassoc h1

theorem ca_lift_qq_mpoly_nz_pack_full {L : CaCtxLayout} {ctx resPtr dstFi : BitVec 64}
    {st : PoolState} {ar3 : ArenaState} {cs : CaCtxState} {q : Rat} {es : List Nat}
    {ideal : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {R1 : Mem 64 → Prop} {m : Mem 64}
    (hqNumNz : q.num ≠ 0) (hdstBv : BitVec.ofNat 64 dstFi.toNat = dstFi)
    (hdf : cs.fields[dstFi.toNat]? = some (.mpoly es ideal iv sc vp))
    (hm :
      (FmpzMpolyAt st (resPtr + 104#64) ⟨es.length, [⟨(q.den : Int), List.replicate es.length 0⟩]⟩ ⋆
      (CaCtxFullAt L ctx st ar3 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
       BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
       FmpzMpolyAt st (resPtr + 64#64) ⟨es.length, [⟨q.num, List.replicate es.length 0⟩]⟩ ⋆
         R1)) m) :
    let numQ : FmpzMpoly := ⟨es.length, [⟨q.num, List.replicate es.length 0⟩]⟩
    let denQ : FmpzMpoly := ⟨es.length, [⟨(q.den : Int), List.replicate es.length 0⟩]⟩
    mpolyQIsCanonical ⟨numQ, denQ⟩ ∧
    (CaCtxFullAt L ctx st ar3 cs ⋆ CaFullAt st resPtr (.mpolyQ dstFi.toNat numQ denQ) ⋆ R1) m ∧
    (∀ z : CComplex, caDen cs.toRef (.rat q) = some z →
      caDen cs.toRef (.mpolyQ dstFi.toNat numQ denQ) = some z ∧
      caElemFieldIdx (.mpolyQ dstFi.toNat numQ denQ) = dstFi.toNat) := by
  dsimp only
  let numQ : FmpzMpoly := ⟨es.length, [⟨q.num, List.replicate es.length 0⟩]⟩
  let denQ : FmpzMpoly := ⟨es.length, [⟨(q.den : Int), List.replicate es.length 0⟩]⟩
  have hSlQ := sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0)
    (P' := BigRat.Slot (resPtr + 16#64)) (fun _ => bigRatAtRat_to_slot)
    (by framecalc using hm : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m)
  have hR32 := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64))
    (P' := region (resPtr + 32#64) 32) (fun _ => fmpqPolyEmptySlot_to_region32)
    (by framecalc using hSlQ : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m)
  have hCanQ : mpolyQIsCanonical ⟨numQ, denQ⟩ :=
    ⟨rfl, mpoly_const_canonical es.length q.num hqNumNz,
     mpoly_const_canonical es.length (q.den : Int) (by have := q.den_nz; omega),
     by simp [denQ], (fun h => by cases h),
     by change 0 < (q.den : Int); have := q.den_nz; omega⟩
  have hFull : (CaCtxFullAt L ctx st ar3 cs ⋆
      CaFullAt st resPtr (.mpolyQ dstFi.toNat numQ denQ) ⋆ R1) m := by
    have hsp : ((FmpzMpolyAt st (resPtr + 64#64) numQ ⋆ FmpzMpolyAt st (resPtr + 104#64) denQ) ⋆
        (CaCtxFullAt L ctx st ar3 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
         BigRat.Slot (resPtr + 16#64) ⋆ region (resPtr + 32#64) 32 ⋆ R1)) m := by
      framecalc using hR32
    obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
    have hQAt : (FmpzMpolyQAt st (resPtr + 64#64) ⟨numQ, denQ⟩ ⋆
        (CaCtxFullAt L ctx st ar3 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
         BigRat.Slot (resPtr + 16#64) ⋆ region (resPtr + 32#64) 32 ⋆ R1)) m :=
      sep_iff.mpr ⟨ma, mb, hEq, hd, ⟨hCanQ, by
        rw [show resPtr + 64#64 + 40#64 = resPtr + 104#64 by rw [BitVec.add_assoc]; rfl]; exact ha⟩,
        hb⟩
    dsimp only [CaFullAt]; rw [hdstBv]; framecalc using hQAt
  refine ⟨hCanQ, hFull, fun z hz => ?_⟩
  unfold caDen CaCtxState.toRef at hz ⊢
  simp only [List.getElem?_map, hdf, Option.map_some] at hz ⊢
  rw [mpoly_const_eval, mpoly_const_eval]
  have hdenNe : (CReal.ofRat (q.den : Rat), (0 : CReal)) ≠ (0, 0) := fun h => by
    have h1 : (q.den : Rat) = 0 :=
      CReal.ofRat_inj.mp (by rw [CReal.ofRat_zero]; exact congrArg Prod.fst h)
    have h2 := congrArg Rat.num h1
    have hnum0 : (0 : Rat).num = 0 := rfl
    rw [Rat.num_natCast, hnum0] at h2; exact q.den_nz (by omega)
  simp only [Rat.intCast_natCast, hdenNe, ↓reduceIte, caComplexDiv_rat_num_den]
  exact ⟨hz, rfl⟩


private theorem ca_lift_to_field_wp_qq_nf (Γ : Env)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hQZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hQOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr dstFi : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {q : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) {eIdx : Nat} {minp : FmpqPoly}
      (hdf : cs.fields[dstFi.toNat]? = some (.nf eIdx minp)) (hdstNz : dstFi ≠ 0#64)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.rat q) R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (x' : CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → CaElemWf cs x' →
        ((∀ tag, CaElemRef.rat q ≠ .special tag) →
          (∀ tag, x' ≠ .special tag) ∧ caElemFieldIdx x' = dstFi.toNat) →
        (caFieldScale cs (caElemFieldIdx (.rat q)) = 1 → (CaFieldEntry.nf eIdx minp).scale = 1 →
          caFieldScale cs (caElemFieldIdx x') = 1) →
        (CaFieldCompatible cs (caElemFieldIdx (.rat q)) dstFi.toNat →
          (∀ z : CComplex, caDen cs.toRef (.rat q) = some z →
            caDen cs.toRef x' = some z ∧ caElemFieldIdx x' = dstFi.toNat) ∧
          (CaIsPole cs (.rat q) → CaIsPole cs x')) →
        (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullAt st' resPtr x' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_lift_to_field.body (ctx, resPtr, xPtr, dstFi, ()) m Q X := by
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hdstLt : dstFi.toNat < cs.fields.length := by
    cases h : decide (dstFi.toNat < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hdf; cases hdf
    · simpa using h
  have hdstElem : cs.fields[dstFi.toNat]'hdstLt = (.nf eIdx minp) :=
    Option.some.inj ((List.getElem?_eq_getElem hdstLt).symm.trans hdf)
  have hdstLt24 : dstFi.toNat < 2 ^ 24 := by
    have := hctxWf.2.2.1; have := hctxWf.1.2.2.2.2.2.2.1; omega
  have hdstBv : BitVec.ofNat 64 dstFi.toNat = dstFi := by apply BitVec.eq_of_toNat_eq; simp
  have h0Lt : 0 < cs.fields.length := by omega
  have h0Elem : cs.fields[0]'h0Lt = .qq := by
    have h0 := hctxWf.2.2.2.2.1
    exact Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans h0)
  have hRd0 := caUnaryPre_caReads hm
  have hldSp0 : loadVal m i64 (xPtr + 8#64) = some 0#64 := caLift_reads_load_special hRd0
  have hldFi0 : loadVal m i64 xPtr = some 0#64 :=
    caReads_load_field_idx (fun _ h => by cases h) hRd0
  have hldPoly0 := caCtxFullAt_load_poly (m := m) (by framecalc using hm)
  have hldArena0 := caCtxFullAt_load_arena (m := m) (by framecalc using hm)
  dsimp only [Func.wp, ca_lift_to_field, ca_lift_to_field_body]
  wp_unfold
  refine ⟨0#64, hldSp0, ?_⟩
  fbranch hbadSp _hSp; · exact absurd hbadSp (by decide)
  refine ⟨0#64, hldFi0, ?_⟩
  fbranch hbadFi _hFi; · exact absurd hbadFi.symm hdstNz
  refine ⟨L.polyPtr, hldPoly0, L.arenaPtr, hldArena0, ?_⟩
  -- Join after `if (res == x)`
  refine wp_join_group
    (fun (xPtr', ()) m1 =>
      ∃ (ar1 : ArenaState) (R1 : Mem 64 → Prop),
        ar1.Wf ∧ ar.Extends ar1 ∧
        (CaCtxFullAt L ctx st ar1 cs ⋆ CaHdrSlot resPtr ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m1 ∧
        (∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
          ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
          ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m'))
    (fun _ (xPtr', ()) m1 ⟨ar1, R1, har1, hE1, hm1, hRet⟩ => ?_)
    (fun _ hJoin => ?_)
  -- After `if (res == x)`: load sf, (.nf eIdx minp), call `ca_init(res)`, store `res->field_idx =
  -- dstFi`
  ·
    have hldFields1 := caCtxFullAt_load_fields (m := m1) (by framecalc using hm1)
    have hRd1 : CaReads st m1 xPtr' (.rat q) := caReadable_in_sep hm1
    have hldFi1 : loadVal m1 i64 xPtr' = some 0#64 :=
      caReads_load_field_idx (fun _ h => by cases h) hRd1
    wp_unfold
    refine ⟨L.fieldsPtr, hldFields1, 0#64, hldFi1, L.fieldsPtr, hldFields1, ?_⟩
    -- Call `ca_init(res)`
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine
      ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR),
      hst, by framecalc using hm1, fun m2 hm2 => ?_⟩
    unfold CaInitAt at hm2
    obtain ⟨okFi, hm3⟩ := store_cell64 (m := m2) dstFi
      (by framecalc using hm2 : (cell64 resPtr 0#64 ⋆ _) m2)
    have hldSfKind : loadVal (storeMem m2 i64 resPtr dstFi) i64 (L.fieldsPtr + 0#64 * 96#64) =
      some 0#64 := by
      have h :=
        caCtxFullAt_load_field_kind (m := storeMem m2 i64 resPtr dstFi) h0Lt
          (by framecalc using hm3)
      rw [h0Elem] at h; simpa [caFieldKindBv] using h
    have hDfAddr : L.fieldsPtr + dstFi * 96#64 = L.fieldsPtr + BitVec.ofNat 64 (96 * dstFi.toNat) :=
      by
      congr 1
      rw [← hdstBv, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_mul,
        Nat.mul_comm]
      simp [hdstBv]
    have hldDfKind : loadVal (storeMem m2 i64 resPtr dstFi) i64 (L.fieldsPtr + dstFi * 96#64) =
        some (caFieldKindBv (.nf eIdx minp)) := by
      have h :=
        caCtxFullAt_load_field_kind (m := storeMem m2 i64 resPtr dstFi) hdstLt
          (by framecalc using hm3)
      rw [hdstElem] at h; simpa [hDfAddr] using h
    have hRd3 : CaReads st (storeMem m2 i64 resPtr dstFi) xPtr' (.rat q) :=
      caReadable_in_sep (by framecalc using hm3 :
        (CaCtxFullAt L ctx st ar1 cs ⋆
          (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
            BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
            cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
            cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
            cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
            cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
            cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64) ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) _)
    obtain ⟨hnX, hdX, hldXn, hldXd, hDenXn, hDenXd⟩ := caLift_reads_rat_unpack hRd3
    have hDropR1 : ∀ (A : Mem 64 → Prop) (m' : Mem 64),
        (A ⋆ (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m' → (A ⋆ R1) m' := by
      intro A m' h
      have h' := sep_mono (P := fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR) (P' := R1)
        (fun _ hx => hx.2)
          (by framecalc using h : ((fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR) ⋆ A) m')
      framecalc using h'
    wp_unfold
    refine ⟨okFi, 0#64, hldSfKind, fun _ => ?_, fun h => absurd rfl h⟩
    refine ⟨caFieldKindBv (.nf eIdx minp), hldDfKind, ?_⟩
    dsimp only [caFieldKindBv]
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    refine ⟨hnX, hldXn, ?_⟩
    fbranch hQnZ hQnNz
    · -- q.num == 0 -> fmpq_poly_zero(&res->nf)
      have hqZero : q = 0 := by
        subst hQnZ
        have h0 : q.num = 0 := bi_denotes_one_eq_zero hDenXn
        cases q with
        | mk' num den hnz hred =>
          simp only at h0; subst h0
          have hd1 : den = 1 := by have : (0 : Int).natAbs.gcd den = 1 := hred; simpa using this
          subst hd1; rfl
      have hm3s := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64))
        (P' := FmpqPolySlot (resPtr + 32#64)) (fun _ => fmpqPolyEmptySlot_to_slot)
        (by framecalc using hm3 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _)
          (storeMem m2 i64 resPtr dstFi))
      refine wp_call_spec hQZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
        BigRat.AtRat st (resPtr + 16#64) 0 ⋆
        cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
        cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
        cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
        cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
        cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆
        (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR),
        hst, by framecalc using hm3s, fun m4 hm4 => ?_⟩
      have hm4d := hDropR1 _ m4 (by framecalc using hm4)
      have hSlQ :=
        sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := BigRat.Slot (resPtr + 16#64))
        (fun _ => bigRatAtRat_to_slot)
          (by framecalc using hm4d : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m4)
      have hR40a :=
        mpolyCells5_to_region40 (p := resPtr + 64#64) (m := m4) (by framecalc using hSlQ)
      have hR40b :=
        mpolyCells5_to_region40 (p := resPtr + 104#64) (m := m4) (by framecalc using hR40a)
      have hR80 := sep_mono (P := region (resPtr + 64#64) 40 ⋆ region (resPtr + 104#64) 40)
        (P' := region (resPtr + 64#64) 80)
        (fun _ h => region_merge_lift (a := resPtr + 64#64) (n1 := 40) (n2 := 40) (by omega)
          (by rw [show resPtr + 64#64 + BitVec.ofNat 64 40 = resPtr + 104#64 by
              rw [BitVec.add_assoc]; rfl]; exact h))
        (by framecalc using hR40b :
          ((region (resPtr + 64#64) 40 ⋆ region (resPtr + 104#64) 40) ⋆ _) m4)
      have hFull :
        (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullAt st resPtr (.nf dstFi.toNat []) ⋆ R1) m4 := by
        dsimp only [CaFullAt]; rw [hdstBv]; framecalc using hR80
      obtain ⟨ar2, har2, hE12, hm4'⟩ :=
        hRet st ar1 (CaFullAt st resPtr (.nf dstFi.toNat [])) m4 har1 hFull
      wp_unfold
      exact (hQ 1#64 st ar2 (.nf dstFi.toNat []) m4 (Or.inr rfl)
        ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hE1 hE12⟩).1 rfl
        ⟨hdstLt, ⟨eIdx, minp, hdf⟩, rfl⟩
        (fun _ => ⟨(fun _ h => by cases h), rfl⟩)
        (fun _ _ => by simp [caFieldScale, caElemFieldIdx, hdf, CaFieldEntry.scale])
        (fun _ => ⟨fun z hz => by
          subst hqZero
          unfold caDen CaCtxState.toRef at hz ⊢
          simp only [List.getElem?_map, hdf, Option.map_some, evalQPolyC] at hz ⊢
          have hz0 : z = (0, 0) := by
            have h := (Option.some.inj hz).symm
            simpa [CComplex.ofRat, CReal.ofRat_zero] using h
          exact ⟨by rw [hz0], rfl⟩,
          fun h => by simp [CaIsPole] at h⟩)
        (by framecalc using hm4')
    -- q.num != 0 -> fmpq_poly_one(arena, &res->nf), set coeffs[0]=x->q.num, den=x->q.den, length=1
    ·
      have hqNz : q ≠ 0 := by
        intro h0; subst h0
        exact hQnNz (bi_denotes_zero_eq_one hDenXn)
      have hm3s := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64))
        (P' := FmpqPolySlot (resPtr + 32#64)) (fun _ => fmpqPolyEmptySlot_to_slot)
        (by framecalc using hm3 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _)
          (storeMem m2 i64 resPtr dstFi))
      obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena
        (by framecalc using hm3s : (CaCtxFullAt L ctx st ar1 cs ⋆ _) (storeMem m2 i64 resPtr dstFi))
      refine wp_call_spec hQOne ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar1, FA ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
        BigRat.AtRat st (resPtr + 16#64) 0 ⋆
        cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
        cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
        cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
        cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
        cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆
        (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR),
        hst, har1, by framecalc using hSpA,
        fun rc1 ar2 m4 _ har2 hE12 => ⟨fun _ hm4 => ?_, fun _ hm4 => ?_⟩⟩
      · -- fmpq_poly_one succeeded!
        have hm4C := hReA ar2 (FmpqPolyAt st (resPtr + 32#64) [1] ⋆
          cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
          BigRat.AtRat st (resPtr + 16#64) 0 ⋆
          cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
          cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
          cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
          cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
          cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m4 (by framecalc using hm4)
        have hRd4 : CaReads st m4 xPtr' (.rat q) :=
          caReadable_in_sep (by framecalc using hm4C :
            (CaCtxFullAt L ctx st ar2 cs ⋆ _ ⋆
              (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m4)
        obtain ⟨hnX4, hdX4, hldXn4, hldXd4, hDenXn4, hDenXd4⟩ := caLift_reads_rat_unpack hRd4
        obtain ⟨mP, mRP, hEqP, hdP, ⟨cs1, den1, hDen1Pos, hZNorm1, _, _, hEqRat1,
          cP, hd1, hs1, tail1, _, hHs1, hCap1, _, _, hPCells⟩, hRP⟩ := sep_iff.mp
          (by framecalc using hm4C : (FmpqPolyAt st (resPtr + 32#64) [1] ⋆ _) m4)
        have hCs1Len : cs1.length = 1 := by
          have hnorm : ∀ (xs : FmpzPoly), zPolyIsNormal xs →
              qPolyNormalise (xs.map (fun (c : Int) => (c : Rat) / (den1 : Rat))) =
                xs.map (fun (c : Int) => (c : Rat) / (den1 : Rat)) := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons c rest ih =>
              intro hn
              have hzn : zPolyNormalise (c :: rest) = c :: rest := hn.symm
              simp only [zPolyNormalise] at hzn
              cases hr : zPolyNormalise rest with
              | nil =>
                rw [hr] at hzn
                by_cases hc0 : c = 0
                · simp [hc0] at hzn
                · simp only [hc0, ↓reduceIte, List.cons.injEq, true_and] at hzn
                  subst hzn
                  have hdiv : (c : Rat) / (den1 : Rat) ≠ 0 := by
                    intro h0
                    have hden0 : (den1 : Rat) ≠ 0 := by
                      intro hd; have := congrArg Rat.num hd
                      have hnum0 : (0 : Rat).num = 0 := rfl
                      rw [Rat.num_natCast, hnum0] at this; omega
                    have h1 := congrArg (· * (den1 : Rat)) h0
                    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hden0, Rat.mul_one,
                      Rat.zero_mul] at h1
                    have := congrArg Rat.num h1
                    have hnum0 : (0 : Rat).num = 0 := rfl
                    rw [Rat.num_intCast, hnum0] at this; exact hc0 this
                  simp [qPolyNormalise, hdiv]
              | cons r0 rs =>
                rw [hr] at hzn
                simp only [List.cons.injEq, true_and] at hzn
                have hih := ih (hr.trans hzn).symm
                simp only [List.map_cons, qPolyNormalise, hih]
                rw [← hzn]; rfl
          have h1 := congrArg List.length hEqRat1
          simp only [qPolyOfZPoly, hnorm cs1 hZNorm1, List.length_map, List.length_singleton] at h1
          exact h1.symm
        have hHs1Len : hs1.length = 1 := by omega
        rcases hs1 with _ | ⟨h10, _ | _⟩ <;> simp at hHs1Len
        have hm4u := sep_iff.mpr ⟨mP, mRP, hEqP, hdP, hPCells, hRP⟩
        simp only [List.cons_append, List.nil_append, array64] at hm4u
        have hldCP : loadVal m4 i64 (resPtr + 32#64) = some cP :=
          loadVal_cell64 (by framecalc using hm4u)
        obtain ⟨okC0, hm5⟩ :=
          store_cell64 (m := m4) hnX4 (by framecalc using hm4u : (cell64 cP h10 ⋆ _) m4)
        have hRd5 : CaReads st (storeMem m4 i64 cP hnX4) xPtr' (.rat q) :=
          caReadable_in_sep (by framecalc using hm5 :
            (CaCtxFullAt L ctx st ar2 cs ⋆ _ ⋆
              (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) _)
        obtain ⟨_, hdX5, _, hldXd5, _, hDenXd5⟩ := caLift_reads_rat_unpack hRd5
        obtain ⟨okDen, hm6⟩ := store_cell64 (m := storeMem m4 i64 cP hnX4) hdX5
          (by framecalc using hm5 : (cell64 (resPtr + 40#64) hd1 ⋆ _) _)
        obtain ⟨okLen, hm7⟩ :=
          store_cell64 (m := storeMem (storeMem m4 i64 cP hnX4) i64 (resPtr + 40#64) hdX5) 1#64
          (by framecalc using hm6 : (cell64 (resPtr + 48#64) (BitVec.ofNat 64 cs1.length) ⋆ _) _)
        have hm7d :=
          hDropR1 _ (storeMem (storeMem (storeMem m4 i64 cP hnX4) i64 (resPtr + 40#64) hdX5)
          i64 (resPtr + 48#64) 1#64) (by framecalc using hm7)
        -- Pack FmpqPolyAt st (resPtr + 32#64) [q]
        have hNormQ : qPolyIsNormal [q] := by unfold qPolyIsNormal; simp [qPolyNormalise, hqNz]
        have hqNumNz : q.num ≠ 0 := fun h0 => hqNz (by
          cases q with | mk' num den hnz hred =>
            simp only at h0; subst h0
            have hd1 : den = 1 := by have : (0 : Int).natAbs.gcd den = 1 := hred; simpa using this
            subst hd1; rfl)
        have hQPoly : (FmpqPolyAt st (resPtr + 32#64) [q] ⋆
            (CaCtxFullAt L ctx st ar2 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
             BigRat.AtRat st (resPtr + 16#64) 0 ⋆
             cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
             cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
             cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
             cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
             cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆ R1))
            (storeMem (storeMem (storeMem m4 i64 cP hnX4) i64 (resPtr + 40#64) hdX5) i64
              (resPtr + 48#64) 1#64) := by
          have hsp : ((cell64 (resPtr + 32#64) cP ⋆ cell64 (resPtr + 32#64 + 8#64) hdX5 ⋆
              cell64 (resPtr + 32#64 + 16#64) (BitVec.ofNat 64 [q.num].length) ⋆
              cell64 (resPtr + 32#64 + 24#64) (BitVec.ofNat 64 ([hnX4].length + tail1.length)) ⋆
              array64 cP ([hnX4] ++ tail1)) ⋆
              (CaCtxFullAt L ctx st ar2 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
               BigRat.AtRat st (resPtr + 16#64) 0 ⋆
               cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
               cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
               cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
               cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
               cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆ R1))
              (storeMem (storeMem (storeMem m4 i64 cP hnX4) i64 (resPtr + 40#64) hdX5) i64
                (resPtr + 48#64) 1#64) := by
            simp only [List.length_singleton, List.cons_append, List.nil_append, array64]
            framecalc using hm7d
          obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
          have hdivQ : Rat.divInt q.num q.den = q := by
            cases q with | mk' num den hnz hred =>
              have hg : num.natAbs.gcd den = 1 := hred
              unfold Rat.divInt mkRat Rat.normalize; simp [hnz, hg]
          refine sep_iff.mpr ⟨ma, mb, hEq, hd,
            ⟨[q.num], q.den, Nat.pos_of_ne_zero q.den_nz,
             (by unfold zPolyIsNormal; simp [zPolyNormalise, hqNumNz]),
             (fun h => by cases h),
             (fun _ => by
               have hc : zPolyContent [q.num] = q.num.natAbs := by unfold zPolyContent; simp
               rw [hc]; exact q.reduced),
             (by unfold qPolyOfZPoly; rw
               [Rat.divInt_eq_div, Rat.intCast_natCast] at hdivQ; simp only
                                                                    [List.map_cons, List.map_nil,
                                                                      hdivQ]; exact hNormQ),
             cP, hdX5, [hnX4], tail1, by have := q.den_nz; omega, rfl, hCap1,
             ⟨hDenXn4, trivial⟩, hDenXd5, ha⟩, hb⟩
        have hSlQ :=
          sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := BigRat.Slot (resPtr + 16#64))
          (fun _ => bigRatAtRat_to_slot)
            (by framecalc using hQPoly : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _)
            (storeMem (storeMem (storeMem m4 i64 cP hnX4) i64 (resPtr + 40#64) hdX5) i64
              (resPtr + 48#64) 1#64))
        have hR40a := mpolyCells5_to_region40 (p := resPtr + 64#64)
          (m :=
            storeMem (storeMem (storeMem m4 i64 cP hnX4) i64 (resPtr + 40#64) hdX5) i64
              (resPtr + 48#64) 1#64)
          (by framecalc using hSlQ)
        have hR40b := mpolyCells5_to_region40 (p := resPtr + 104#64)
          (m :=
            storeMem (storeMem (storeMem m4 i64 cP hnX4) i64 (resPtr + 40#64) hdX5) i64
              (resPtr + 48#64) 1#64)
          (by framecalc using hR40a)
        have hR80 := sep_mono (P := region (resPtr + 64#64) 40 ⋆ region (resPtr + 104#64) 40)
          (P' := region (resPtr + 64#64) 80)
          (fun _ h => region_merge_lift (a := resPtr + 64#64) (n1 := 40) (n2 := 40) (by omega)
            (by rw [show resPtr + 64#64 + BitVec.ofNat 64 40 = resPtr + 104#64 by
                rw [BitVec.add_assoc]; rfl]; exact h))
          (by framecalc using hR40b :
            ((region (resPtr + 64#64) 40 ⋆ region (resPtr + 104#64) 40) ⋆ _)
            (storeMem (storeMem (storeMem m4 i64 cP hnX4) i64 (resPtr + 40#64) hdX5) i64
              (resPtr + 48#64) 1#64))
        have hFull : (CaCtxFullAt L ctx st ar2 cs ⋆ CaFullAt st resPtr (.nf dstFi.toNat [q]) ⋆ R1)
            (storeMem (storeMem (storeMem m4 i64 cP hnX4) i64 (resPtr + 40#64) hdX5) i64
              (resPtr + 48#64) 1#64) := by
          dsimp only [CaFullAt]; rw [hdstBv]; framecalc using hR80
        obtain ⟨ar3, har3, hE23, hm7'⟩ := hRet st ar2 (CaFullAt st resPtr (.nf dstFi.toNat [q]))
          (storeMem (storeMem (storeMem m4 i64 cP hnX4) i64 (resPtr + 40#64) hdX5) i64
            (resPtr + 48#64) 1#64)
          har2 hFull
        wp_unfold; fbranch hbad0 _hNz; · exact absurd hbad0 (by decide)
        have hC0P : cP + (0 : BitVec 64) * 8 = cP := by simp
        refine ⟨cP, hldCP, hnX4, hldXn4, by simpa [hC0P] using okC0,
          hdX5, by simpa [hC0P] using hldXd5, by simpa [hC0P] using okDen,
          by simpa [hC0P] using okLen, ?_⟩
        rw [hC0P]
        exact (hQ 1#64 st ar3 (.nf dstFi.toNat [q]) _ (Or.inr rfl)
          ⟨hst, PoolState.Extends.refl st, har3,
           ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12 hE23)⟩).1 rfl
          ⟨hdstLt, ⟨eIdx, minp, hdf⟩, hNormQ⟩
          (fun _ => ⟨(fun _ h => by cases h), rfl⟩)
          (fun _ _ => by simp [caFieldScale, caElemFieldIdx, hdf, CaFieldEntry.scale])
          (fun _ => ⟨fun z hz => by
            unfold caDen CaCtxState.toRef at hz ⊢
            simp only [List.getElem?_map, hdf, Option.map_some, evalQPolyC] at hz ⊢
            have hzEq : z = CComplex.ofRat q := (Option.some.inj hz).symm
            refine
              ⟨by rw [hzEq]; change some (CComplex.ofRat q + _ * 0) =
                some (CComplex.ofRat q); congr 1; grind, rfl⟩,
            fun h => by simp [CaIsPole] at h⟩)
          (by framecalc using hm7')
      · -- fmpq_poly_one returned 0
        have hm4C := hReA ar2 (FmpqPolySlot (resPtr + 32#64) ⋆
          cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
          BigRat.AtRat st (resPtr + 16#64) 0 ⋆
          cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
          cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
          cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
          cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
          cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m4 (by framecalc using hm4)
        have hm4d := hDropR1 _ m4 (by framecalc using hm4C)
        have hR16 :=
          sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := region (resPtr + 16#64) 16)
          (fun _ => bigRatAtRat_to_region16)
            (by framecalc using hm4d : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m4)
        have hR40a :=
          mpolyCells5_to_region40 (p := resPtr + 64#64) (m := m4) (by framecalc using hR16)
        have hR40b :=
          mpolyCells5_to_region40 (p := resPtr + 104#64) (m := m4) (by framecalc using hR40a)
        have hSl := caFullSlot_of_fmpq_slot_lift (m := m4) (by framecalc using hR40b)
        obtain ⟨ar3, har3, hE23, hm4'⟩ :=
          ca_lift_retire_hdr (m := m4) har2 hRet (by framecalc using hSl)
        wp_unfold; fbranch _h0 hbad0
        · exact (hQ 0#64 st ar3 (.rat 0) m4 (Or.inl rfl)
            ⟨hst, PoolState.Extends.refl st, har3,
             ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12 hE23)⟩).2 rfl
            (by framecalc using hm4')
        · exact absurd rfl hbad0
  · exact ca_lift_exec_alias_wp (x := .rat q) hCopy hAlloc hInit hst har trivial hm
      (fun ar' m' har' hE hm' => (hQ 0#64 st ar' (.rat 0) m' (Or.inl rfl)
        ⟨hst, PoolState.Extends.refl st, har', hE⟩).2 rfl hm') hJoin


private theorem ca_lift_to_field_wp_qq_mpoly_z (Γ : Env)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr dstFi : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {q : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool} {sc : Int}
      {vp : FmpzPoly}
    (hdf : cs.fields[dstFi.toNat]? = some (.mpoly es ideal iv sc vp)) (hq0 : q = 0)
      (hdstNz : dstFi ≠ 0#64)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.rat q) R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (x' : CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → CaElemWf cs x' →
        ((∀ tag, CaElemRef.rat q ≠ .special tag) →
          (∀ tag, x' ≠ .special tag) ∧ caElemFieldIdx x' = dstFi.toNat) →
        (caFieldScale cs (caElemFieldIdx (.rat q)) = 1 →
          (CaFieldEntry.mpoly es ideal iv sc vp).scale = 1 →
          caFieldScale cs (caElemFieldIdx x') = 1) →
        (CaFieldCompatible cs (caElemFieldIdx (.rat q)) dstFi.toNat →
          (∀ z : CComplex, caDen cs.toRef (.rat q) = some z →
            caDen cs.toRef x' = some z ∧ caElemFieldIdx x' = dstFi.toNat) ∧
          (CaIsPole cs (.rat q) → CaIsPole cs x')) →
        (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullAt st' resPtr x' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_lift_to_field.body (ctx, resPtr, xPtr, dstFi, ()) m Q X := by
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hdstLt : dstFi.toNat < cs.fields.length := by
    cases h : decide (dstFi.toNat < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hdf; cases hdf
    · simpa using h
  have hdstElem : cs.fields[dstFi.toNat]'hdstLt = (.mpoly es ideal iv sc vp) :=
    Option.some.inj ((List.getElem?_eq_getElem hdstLt).symm.trans hdf)
  have hdstLt24 : dstFi.toNat < 2 ^ 24 := by
    have := hctxWf.2.2.1; have := hctxWf.1.2.2.2.2.2.2.1; omega
  have hdstBv : BitVec.ofNat 64 dstFi.toNat = dstFi := by apply BitVec.eq_of_toNat_eq; simp
  have h0Lt : 0 < cs.fields.length := by omega
  have h0Elem : cs.fields[0]'h0Lt = .qq := by
    have h0 := hctxWf.2.2.2.2.1
    exact Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans h0)
  have hRd0 := caUnaryPre_caReads hm
  have hldSp0 : loadVal m i64 (xPtr + 8#64) = some 0#64 := caLift_reads_load_special hRd0
  have hldFi0 : loadVal m i64 xPtr = some 0#64 :=
    caReads_load_field_idx (fun _ h => by cases h) hRd0
  have hldPoly0 := caCtxFullAt_load_poly (m := m) (by framecalc using hm)
  have hldArena0 := caCtxFullAt_load_arena (m := m) (by framecalc using hm)
  dsimp only [Func.wp, ca_lift_to_field, ca_lift_to_field_body]
  wp_unfold
  refine ⟨0#64, hldSp0, ?_⟩
  fbranch hbadSp _hSp; · exact absurd hbadSp (by decide)
  refine ⟨0#64, hldFi0, ?_⟩
  fbranch hbadFi _hFi; · exact absurd hbadFi.symm hdstNz
  refine ⟨L.polyPtr, hldPoly0, L.arenaPtr, hldArena0, ?_⟩
  -- Join after `if (res == x)`
  refine wp_join_group
    (fun (xPtr', ()) m1 =>
      ∃ (ar1 : ArenaState) (R1 : Mem 64 → Prop),
        ar1.Wf ∧ ar.Extends ar1 ∧
        (CaCtxFullAt L ctx st ar1 cs ⋆ CaHdrSlot resPtr ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m1 ∧
        (∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
          ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
          ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m'))
    (fun _ (xPtr', ()) m1 ⟨ar1, R1, har1, hE1, hm1, hRet⟩ => ?_)
    (fun _ hJoin => ?_)
  -- After `if (res == x)`: load sf, (.mpoly es ideal iv sc vp), call `ca_init(res)`, store
  -- `res->field_idx = dstFi`
  ·
    have hldFields1 := caCtxFullAt_load_fields (m := m1) (by framecalc using hm1)
    have hRd1 : CaReads st m1 xPtr' (.rat q) := caReadable_in_sep hm1
    have hldFi1 : loadVal m1 i64 xPtr' = some 0#64 :=
      caReads_load_field_idx (fun _ h => by cases h) hRd1
    wp_unfold
    refine ⟨L.fieldsPtr, hldFields1, 0#64, hldFi1, L.fieldsPtr, hldFields1, ?_⟩
    -- Call `ca_init(res)`
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine
      ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR),
      hst, by framecalc using hm1, fun m2 hm2 => ?_⟩
    unfold CaInitAt at hm2
    obtain ⟨okFi, hm3⟩ := store_cell64 (m := m2) dstFi
      (by framecalc using hm2 : (cell64 resPtr 0#64 ⋆ _) m2)
    have hldSfKind : loadVal (storeMem m2 i64 resPtr dstFi) i64 (L.fieldsPtr + 0#64 * 96#64) =
      some 0#64 := by
      have h :=
        caCtxFullAt_load_field_kind (m := storeMem m2 i64 resPtr dstFi) h0Lt
          (by framecalc using hm3)
      rw [h0Elem] at h; simpa [caFieldKindBv] using h
    have hDfAddr : L.fieldsPtr + dstFi * 96#64 = L.fieldsPtr + BitVec.ofNat 64 (96 * dstFi.toNat) :=
      by
      congr 1
      rw [← hdstBv, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_mul,
        Nat.mul_comm]
      simp [hdstBv]
    have hldDfKind : loadVal (storeMem m2 i64 resPtr dstFi) i64 (L.fieldsPtr + dstFi * 96#64) =
        some (caFieldKindBv (.mpoly es ideal iv sc vp)) := by
      have h :=
        caCtxFullAt_load_field_kind (m := storeMem m2 i64 resPtr dstFi) hdstLt
          (by framecalc using hm3)
      rw [hdstElem] at h; simpa [hDfAddr] using h
    have hRd3 : CaReads st (storeMem m2 i64 resPtr dstFi) xPtr' (.rat q) :=
      caReadable_in_sep (by framecalc using hm3 :
        (CaCtxFullAt L ctx st ar1 cs ⋆
          (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
            BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
            cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
            cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
            cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
            cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
            cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64) ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) _)
    obtain ⟨hnX, hdX, hldXn, hldXd, hDenXn, hDenXd⟩ := caLift_reads_rat_unpack hRd3
    have hDropR1 : ∀ (A : Mem 64 → Prop) (m' : Mem 64),
        (A ⋆ (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m' → (A ⋆ R1) m' := by
      intro A m' h
      have h' := sep_mono (P := fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR) (P' := R1)
        (fun _ hx => hx.2)
          (by framecalc using h : ((fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR) ⋆ A) m')
      framecalc using h'
    wp_unfold
    refine ⟨okFi, 0#64, hldSfKind, fun _ => ?_, fun h => absurd rfl h⟩
    refine ⟨caFieldKindBv (.mpoly es ideal iv sc vp), hldDfKind, ?_⟩
    -- QQ -> MPOLY!
    dsimp only [caFieldKindBv]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hfw := hctxWf.2.2.2.2.2.2.1 _ (List.getElem_mem hdstLt)
    rw [hdstElem] at hfw
    obtain ⟨_, _, hEsLt24, _, _, _, _, _⟩ := hfw
    have hldNv : loadVal (storeMem m2 i64 resPtr dstFi) i64 (L.fieldsPtr + dstFi * 96#64 + 8#64) =
        some (BitVec.ofNat 64 es.length) := by
      obtain ⟨_, hu⟩ := caCtxFullAt_unpack (by framecalc using hm3 :
        (CaCtxFullAt L ctx st ar1 cs ⋆ _) (storeMem m2 i64 resPtr dstFi))
      obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hdstLt
        (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _)
          (storeMem m2 i64 resPtr dstFi))
      rw [hdstElem] at hsp
      rw [hDfAddr]
      exact caFieldFullAt_load_len (m := storeMem m2 i64 resPtr dstFi) (by framecalc using hsp)
    obtain ⟨okNv1, hm4⟩ :=
      store_cell64 (m := storeMem m2 i64 resPtr dstFi) (BitVec.ofNat 64 es.length)
      (by framecalc using hm3 : (cell64 (resPtr + 96#64) 0#64 ⋆ _) (storeMem m2 i64 resPtr dstFi))
    obtain ⟨okNv2, hm5⟩ :=
      store_cell64 (m := storeMem (storeMem m2 i64 resPtr dstFi) i64 (resPtr + 96#64)
        (BitVec.ofNat 64 es.length)) (BitVec.ofNat 64 es.length)
      (by framecalc using hm4 : (cell64 (resPtr + 136#64) 0#64 ⋆ _) _)
    have hRd5 : CaReads st (storeMem (storeMem (storeMem m2 i64 resPtr dstFi) i64 (resPtr + 96#64)
        (BitVec.ofNat 64 es.length)) i64 (resPtr + 136#64) (BitVec.ofNat 64 es.length)) xPtr'
          (.rat q) :=
      caReadable_in_sep (by framecalc using hm5 :
        (CaCtxFullAt L ctx st ar1 cs ⋆ _ ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR))
          (storeMem (storeMem (storeMem m2 i64 resPtr dstFi) i64 (resPtr + 96#64)
            (BitVec.ofNat 64 es.length)) i64 (resPtr + 136#64) (BitVec.ofNat 64 es.length)))
    obtain ⟨hnX5, _, hldXn5, _, hDenXn5, _⟩ := caLift_reads_rat_unpack hRd5
    refine ⟨BitVec.ofNat 64 es.length, hldNv, okNv1, okNv2, hnX5, hldXn5, ?_⟩
    fbranch hQnZ hQnNz
    · -- q.num == 0 -> res->mq.num.length = 0; return fmpz_mpoly_one(arena, &res->mq.den)
      have hqZero : q = 0 := by
        subst hQnZ
        have h0 : q.num = 0 := bi_denotes_one_eq_zero hDenXn5
        cases q with
        | mk' num den hnz hred =>
          simp only at h0; subst h0
          have hd1 : den = 1 := by have : (0 : Int).natAbs.gcd den = 1 := hred; simpa using this
          subst hd1; rfl
      obtain ⟨okLen0, hm6⟩ := store_cell64 (m := storeMem (storeMem (storeMem m2 i64 resPtr dstFi)
          i64 (resPtr + 96#64) (BitVec.ofNat 64 es.length)) i64 (resPtr + 136#64)
            (BitVec.ofNat 64 es.length))
        0#64 (by framecalc using hm5 : (cell64 (resPtr + 80#64) 0#64 ⋆ _) _)
      have hm6d := hDropR1 _ (storeMem (storeMem (storeMem (storeMem m2 i64 resPtr dstFi)
          i64 (resPtr + 96#64) (BitVec.ofNat 64 es.length)) i64 (resPtr + 136#64)
            (BitVec.ofNat 64 es.length))
          i64 (resPtr + 80#64) 0#64) (by framecalc using hm6)
      obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena
        (by framecalc using hm6d : (CaCtxFullAt L ctx st ar1 cs ⋆ _)
          (storeMem (storeMem (storeMem (storeMem m2 i64 resPtr dstFi)
            i64 (resPtr + 96#64) (BitVec.ofNat 64 es.length)) i64 (resPtr + 136#64)
              (BitVec.ofNat 64 es.length))
            i64 (resPtr + 80#64) 0#64))
      refine ⟨okLen0, ?_⟩
      refine wp_call_spec hMOne ?_; dsimp only [vals, Arg.val]
      have hDenInit : ((FlintArenaAt L.arenaPtr ar1 ⋆ (fun m0 => ∃ c e : BitVec 64,
          (cell64 (resPtr + 104) c ⋆ cell64 (resPtr + 104 + 8#64) e ⋆
           cell64 (resPtr + 104 + 16#64) 0#64 ⋆ cell64 (resPtr + 104 + 24#64) 0#64 ⋆
           cell64 (resPtr + 104 + 32#64) (BitVec.ofNat 64 es.length)) m0)) ⋆
          (FA ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
           BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
           cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
           cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
           cell64 (resPtr + 96#64) (BitVec.ofNat 64 es.length) ⋆ R1))
          (storeMem (storeMem (storeMem (storeMem m2 i64 resPtr dstFi)
            i64 (resPtr + 96#64) (BitVec.ofNat 64 es.length)) i64 (resPtr + 136#64)
              (BitVec.ofNat 64 es.length))
            i64 (resPtr + 80#64) 0#64) := by
        have hsp : ((FlintArenaAt L.arenaPtr ar1 ⋆
            (cell64 (resPtr + 104) 0#64 ⋆ cell64 (resPtr + 104 + 8#64) 0#64 ⋆
             cell64 (resPtr + 104 + 16#64) 0#64 ⋆ cell64 (resPtr + 104 + 24#64) 0#64 ⋆
             cell64 (resPtr + 104 + 32#64) (BitVec.ofNat 64 es.length))) ⋆
            (FA ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
             BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
             cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
             cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
             cell64 (resPtr + 96#64) (BitVec.ofNat 64 es.length) ⋆ R1))
            (storeMem (storeMem (storeMem (storeMem m2 i64 resPtr dstFi)
              i64 (resPtr + 96#64) (BitVec.ofNat 64 es.length)) i64 (resPtr + 136#64)
                (BitVec.ofNat 64 es.length))
              i64 (resPtr + 80#64) 0#64) := by
          framecalc using hSpA
        obtain ⟨mAB, mC, hEq1, hd1, hAB, hC⟩ := sep_iff.mp hsp
        obtain ⟨mA, mB, rfl, hd2, hA, hB⟩ := sep_iff.mp hAB
        exact sep_iff.mpr
          ⟨mA.union mB, mC, hEq1, hd1, sep_iff.mpr ⟨mA, mB, rfl, hd2, hA, ⟨0#64, 0#64, hB⟩⟩, hC⟩
      refine ⟨st, ar1, es.length, FA ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
        BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
        cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
        cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
        cell64 (resPtr + 96#64) (BitVec.ofNat 64 es.length) ⋆ R1,
        hst, har1, hEsLt24, hDenInit,
        fun rc1 ar2 m7 _ har2 hE12 => ⟨fun _ hm7 => ?_, fun _ hm7 => ?_⟩⟩
      · -- fmpz_mpoly_one succeeded!
        have hm7C :=
          hReA ar2
            (FmpzMpolyAt st (resPtr + 104#64) ⟨es.length, [⟨1, List.replicate es.length 0⟩]⟩ ⋆
          cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
          BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
          cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
          cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
          cell64 (resPtr + 96#64) (BitVec.ofNat 64 es.length) ⋆ R1) m7 (by framecalc using hm7)
        have hNum0 : (FmpzMpolyAt st (resPtr + 64#64) ⟨es.length, []⟩ ⋆
            (CaCtxFullAt L ctx st ar2 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
             BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
             FmpzMpolyAt st (resPtr + 104#64) ⟨es.length, [⟨1, List.replicate es.length 0⟩]⟩ ⋆
               R1)) m7 := by
          have hsp : ((cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 64#64 + 8#64) 0#64 ⋆
              cell64 (resPtr + 64#64 + 16#64) (BitVec.ofNat 64 0) ⋆
              cell64 (resPtr + 64#64 + 24#64) (BitVec.ofNat 64 0) ⋆
              cell64 (resPtr + 64#64 + 32#64) (BitVec.ofNat 64 es.length) ⋆
              array64 0#64 [] ⋆ array (t := i32) 0#64 []) ⋆
              (CaCtxFullAt L ctx st ar2 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
               BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
               FmpzMpolyAt st (resPtr + 104#64) ⟨es.length, [⟨1, List.replicate es.length 0⟩]⟩ ⋆
                 R1)) m7 := by
            simp only [array64, array]; framecalc using hm7C
          obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
          exact sep_iff.mpr ⟨ma, mb, hEq, hd,
            ⟨0#64, 0#64, [], [], [], ⟨(fun _ h => by cases h), trivial⟩, (fun _ h => by cases h),
             rfl, by simp, by simp, trivial, ha⟩, hb⟩
        have hSlQ :=
          sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := BigRat.Slot (resPtr + 16#64))
          (fun _ => bigRatAtRat_to_slot)
            (by framecalc using hNum0 : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m7)
        have hR32 :=
          sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64)) (P' := region (resPtr + 32#64) 32)
          (fun _ => fmpqPolyEmptySlot_to_region32)
            (by framecalc using hSlQ : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m7)
        let num0 : FmpzMpoly := ⟨es.length, []⟩
        let den1 : FmpzMpoly := ⟨es.length, [⟨1, List.replicate es.length 0⟩]⟩
        have hCanQ : mpolyQIsCanonical ⟨num0, den1⟩ :=
          ⟨rfl, ⟨(fun _ h => by cases h), trivial⟩, mpoly_const_canonical es.length 1 (by omega),
           by simp [den1], fun _ => rfl, by dsimp only [den1]; omega⟩
        have hFull : (CaCtxFullAt L ctx st ar2 cs ⋆
            CaFullAt st resPtr (.mpolyQ dstFi.toNat num0 den1) ⋆ R1) m7 := by
          have hsp :
            ((FmpzMpolyAt st (resPtr + 64#64) num0 ⋆ FmpzMpolyAt st (resPtr + 104#64) den1) ⋆
              (CaCtxFullAt L ctx st ar2 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
               BigRat.Slot (resPtr + 16#64) ⋆ region (resPtr + 32#64) 32 ⋆ R1)) m7 :=
                 by framecalc using hR32
          obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
          have hQAt : (FmpzMpolyQAt st (resPtr + 64#64) ⟨num0, den1⟩ ⋆ _) m7 :=
            sep_iff.mpr ⟨ma, mb, hEq, hd, ⟨hCanQ, by
              rw [show resPtr + 64#64 + 40#64 = resPtr + 104#64 by
                  rw [BitVec.add_assoc]; rfl]; exact ha⟩, hb⟩
          dsimp only [CaFullAt]; rw [hdstBv]; framecalc using hQAt
        obtain ⟨ar3, har3, hE23, hm7'⟩ := hRet st ar2
          (CaFullAt st resPtr (.mpolyQ dstFi.toNat num0 den1)) m7 har2 hFull
        exact (hQ 1#64 st ar3 (.mpolyQ dstFi.toNat num0 den1) m7 (Or.inr rfl)
          ⟨hst, PoolState.Extends.refl st, har3,
           ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12 hE23)⟩).1 rfl
          ⟨es, ideal, iv, sc, vp, hdf, rfl, rfl, hCanQ, (fun _ h => by cases h),
            mpoly_const_u32 es.length 1⟩
          (fun _ => ⟨(fun _ h => by cases h), rfl⟩)
          (fun _ hSc => by simp [caFieldScale, caElemFieldIdx, hdf, hSc])
          (fun _ => ⟨fun z hz => by
            subst hqZero
            unfold caDen CaCtxState.toRef at hz ⊢
            simp only [List.getElem?_map, hdf, Option.map_some] at hz ⊢
            rw [mpoly_const_eval]
            have h1ne : (CReal.ofRat (1 : Rat), (0 : CReal)) ≠ (0, 0) := fun h => by
              have h1 : (1 : Rat) = 0 :=
                CReal.ofRat_inj.mp (by rw [CReal.ofRat_zero]; exact congrArg Prod.fst h)
              exact absurd h1 (by decide)
            have h1ne' : (CReal.ofRat ((1 : Int) : Rat), (0 : CReal)) ≠ (0, 0) := by
              simpa using h1ne
            simp only [h1ne', ↓reduceIte]
            have hz0 : z = (0, 0) := by
              have h := (Option.some.inj hz).symm
              simpa [CComplex.ofRat, CReal.ofRat_zero] using h
            have hnum0 : evalMpolyC num0
              ((CaFieldEntry.mpoly es ideal iv sc vp).toRef cs.exts).env = (0, 0) := rfl
            rw [hnum0, hz0]
            refine ⟨?_, rfl⟩
            congr 1; unfold caComplexDiv CComplex.cMul
            apply CComplex.ext
            · change (0 : CReal) * _ - 0 * _ = 0; grind
            · change (0 : CReal) * _ + 0 * _ = 0; grind,
            fun h => by simp [CaIsPole] at h⟩)
          (by framecalc using hm7')
      · -- fmpz_mpoly_one returned 0
        have hm7C := hReA ar2 (FmpzMpolySlot (resPtr + 104#64) ⋆
          cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
          BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
          cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
          cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
          cell64 (resPtr + 96#64) (BitVec.ofNat 64 es.length) ⋆ R1) m7 (by framecalc using hm7)
        have hR16 :=
          sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := region (resPtr + 16#64) 16)
          (fun _ => bigRatAtRat_to_region16)
            (by framecalc using hm7C : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m7)
        have hR32 :=
          sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64)) (P' := region (resPtr + 32#64) 32)
          (fun _ => fmpqPolyEmptySlot_to_region32)
            (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m7)
        have hR40 :=
          mpolyCells5_to_region40 (p := resPtr + 64#64) (m := m7) (by framecalc using hR32)
        obtain ⟨mS, mRS, hEqS, hdS, hSlS, hRS⟩ := sep_iff.mp
          (by framecalc using hR40 : (FmpzMpolySlot (resPtr + 104#64) ⋆ _) m7)
        obtain ⟨DS, hDS⟩ := fmpzMpolySlot_to_reg_dom hSlS
        have hm7s := sep_iff.mpr ⟨mS, mRS, hEqS, hdS, hDS, hRS⟩
        have hSl := caFullSlot_of_cells_144 (m := m7) (by framecalc using hm7s)
        obtain ⟨mC, mRC, hEqC, hdC, ⟨DC, hC⟩, hRC⟩ := sep_iff.mp hSl
        have hm7c := sep_iff.mpr ⟨mC, mRC, hEqC, hdC, hC, hRC⟩
        have hDm := sep_mono (P := MemDom DS ⋆ MemDom DC) (P' := MemDom (fun k => DS k ∨ DC k))
          (fun _ h => memDom_sep_merge h)
            (by framecalc using hm7c : ((MemDom DS ⋆ MemDom DC) ⋆ _) m7)
        have hSlF : (CaFullSlot resPtr ⋆ (CaCtxFullAt L ctx st ar2 cs ⋆ R1)) m7 := by
          have hsp : ((CaHdrSlot resPtr ⋆ MemDom (fun k => DS k ∨ DC k)) ⋆
              (CaCtxFullAt L ctx st ar2 cs ⋆ R1)) m7 := by framecalc using hDm
          obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
          exact sep_iff.mpr ⟨ma, mb, hEq, hd, ⟨_, ha⟩, hb⟩
        obtain ⟨ar3, har3, hE23, hm7'⟩ :=
          ca_lift_retire_hdr (m := m7) har2 hRet (by framecalc using hSlF)
        exact (hQ 0#64 st ar3 (.rat 0) m7 (Or.inl rfl)
          ⟨hst, PoolState.Extends.refl st, har3,
           ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12 hE23)⟩).2 rfl
          (by framecalc using hm7')
    · exfalso; subst hq0; exact hQnNz (bi_denotes_zero_eq_one hDenXn5)
  · exact ca_lift_exec_alias_wp (x := .rat q) hCopy hAlloc hInit hst har trivial hm
      (fun ar' m' har' hE hm' => (hQ 0#64 st ar' (.rat 0) m' (Or.inl rfl)
        ⟨hst, PoolState.Extends.refl st, har', hE⟩).2 rfl hm') hJoin


private theorem ca_lift_to_field_wp_qq_mpoly_nz (Γ : Env)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr dstFi : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {q : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool} {sc : Int}
      {vp : FmpzPoly}
    (hdf : cs.fields[dstFi.toNat]? = some (.mpoly es ideal iv sc vp)) (hqNe : q ≠ 0)
      (hdstNz : dstFi ≠ 0#64)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.rat q) R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (x' : CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → CaElemWf cs x' →
        ((∀ tag, CaElemRef.rat q ≠ .special tag) →
          (∀ tag, x' ≠ .special tag) ∧ caElemFieldIdx x' = dstFi.toNat) →
        (caFieldScale cs (caElemFieldIdx (.rat q)) = 1 →
          (CaFieldEntry.mpoly es ideal iv sc vp).scale = 1 →
          caFieldScale cs (caElemFieldIdx x') = 1) →
        (CaFieldCompatible cs (caElemFieldIdx (.rat q)) dstFi.toNat →
          (∀ z : CComplex, caDen cs.toRef (.rat q) = some z →
            caDen cs.toRef x' = some z ∧ caElemFieldIdx x' = dstFi.toNat) ∧
          (CaIsPole cs (.rat q) → CaIsPole cs x')) →
        (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullAt st' resPtr x' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_lift_to_field.body (ctx, resPtr, xPtr, dstFi, ()) m Q X := by
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hdstLt : dstFi.toNat < cs.fields.length := by
    cases h : decide (dstFi.toNat < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hdf; cases hdf
    · simpa using h
  have hdstElem : cs.fields[dstFi.toNat]'hdstLt = (.mpoly es ideal iv sc vp) :=
    Option.some.inj ((List.getElem?_eq_getElem hdstLt).symm.trans hdf)
  have hdstLt24 : dstFi.toNat < 2 ^ 24 := by
    have := hctxWf.2.2.1; have := hctxWf.1.2.2.2.2.2.2.1; omega
  have hdstBv : BitVec.ofNat 64 dstFi.toNat = dstFi := by apply BitVec.eq_of_toNat_eq; simp
  have h0Lt : 0 < cs.fields.length := by omega
  have h0Elem : cs.fields[0]'h0Lt = .qq := by
    have h0 := hctxWf.2.2.2.2.1
    exact Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans h0)
  have hRd0 := caUnaryPre_caReads hm
  have hldSp0 : loadVal m i64 (xPtr + 8#64) = some 0#64 := caLift_reads_load_special hRd0
  have hldFi0 : loadVal m i64 xPtr = some 0#64 :=
    caReads_load_field_idx (fun _ h => by cases h) hRd0
  have hldPoly0 := caCtxFullAt_load_poly (m := m) (by framecalc using hm)
  have hldArena0 := caCtxFullAt_load_arena (m := m) (by framecalc using hm)
  dsimp only [Func.wp, ca_lift_to_field, ca_lift_to_field_body]
  wp_unfold
  refine ⟨0#64, hldSp0, ?_⟩
  fbranch hbadSp _hSp; · exact absurd hbadSp (by decide)
  refine ⟨0#64, hldFi0, ?_⟩
  fbranch hbadFi _hFi; · exact absurd hbadFi.symm hdstNz
  refine ⟨L.polyPtr, hldPoly0, L.arenaPtr, hldArena0, ?_⟩
  -- Join after `if (res == x)`
  refine wp_join_group
    (fun (xPtr', ()) m1 =>
      ∃ (ar1 : ArenaState) (R1 : Mem 64 → Prop),
        ar1.Wf ∧ ar.Extends ar1 ∧
        (CaCtxFullAt L ctx st ar1 cs ⋆ CaHdrSlot resPtr ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m1 ∧
        (∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
          ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
          ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m'))
    (fun _ (xPtr', ()) m1 ⟨ar1, R1, har1, hE1, hm1, hRet⟩ => ?_)
    (fun _ hJoin => ?_)
  -- After `if (res == x)`: load sf, (.mpoly es ideal iv sc vp), call `ca_init(res)`, store
  -- `res->field_idx = dstFi`
  ·
    have hldFields1 := caCtxFullAt_load_fields (m := m1) (by framecalc using hm1)
    have hRd1 : CaReads st m1 xPtr' (.rat q) := caReadable_in_sep hm1
    have hldFi1 : loadVal m1 i64 xPtr' = some 0#64 :=
      caReads_load_field_idx (fun _ h => by cases h) hRd1
    wp_unfold
    refine ⟨L.fieldsPtr, hldFields1, 0#64, hldFi1, L.fieldsPtr, hldFields1, ?_⟩
    -- Call `ca_init(res)`
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine
      ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR),
      hst, by framecalc using hm1, fun m2 hm2 => ?_⟩
    unfold CaInitAt at hm2
    obtain ⟨okFi, hm3⟩ := store_cell64 (m := m2) dstFi
      (by framecalc using hm2 : (cell64 resPtr 0#64 ⋆ _) m2)
    have hldSfKind : loadVal (storeMem m2 i64 resPtr dstFi) i64 (L.fieldsPtr + 0#64 * 96#64) =
      some 0#64 := by
      have h :=
        caCtxFullAt_load_field_kind (m := storeMem m2 i64 resPtr dstFi) h0Lt
          (by framecalc using hm3)
      rw [h0Elem] at h; simpa [caFieldKindBv] using h
    have hDfAddr : L.fieldsPtr + dstFi * 96#64 = L.fieldsPtr + BitVec.ofNat 64 (96 * dstFi.toNat) :=
      by
      congr 1
      rw [← hdstBv, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_mul,
        Nat.mul_comm]
      simp [hdstBv]
    have hldDfKind : loadVal (storeMem m2 i64 resPtr dstFi) i64 (L.fieldsPtr + dstFi * 96#64) =
        some (caFieldKindBv (.mpoly es ideal iv sc vp)) := by
      have h :=
        caCtxFullAt_load_field_kind (m := storeMem m2 i64 resPtr dstFi) hdstLt
          (by framecalc using hm3)
      rw [hdstElem] at h; simpa [hDfAddr] using h
    have hRd3 : CaReads st (storeMem m2 i64 resPtr dstFi) xPtr' (.rat q) :=
      caReadable_in_sep (by framecalc using hm3 :
        (CaCtxFullAt L ctx st ar1 cs ⋆
          (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
            BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
            cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
            cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
            cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
            cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
            cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64) ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) _)
    obtain ⟨hnX, hdX, hldXn, hldXd, hDenXn, hDenXd⟩ := caLift_reads_rat_unpack hRd3
    have hDropR1 : ∀ (A : Mem 64 → Prop) (m' : Mem 64),
        (A ⋆ (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m' → (A ⋆ R1) m' := by
      intro A m' h
      have h' := sep_mono (P := fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR) (P' := R1)
        (fun _ hx => hx.2)
          (by framecalc using h : ((fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR) ⋆ A) m')
      framecalc using h'
    wp_unfold
    refine ⟨okFi, 0#64, hldSfKind, fun _ => ?_, fun h => absurd rfl h⟩
    refine ⟨caFieldKindBv (.mpoly es ideal iv sc vp), hldDfKind, ?_⟩
    -- QQ -> MPOLY!
    dsimp only [caFieldKindBv]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hfw := hctxWf.2.2.2.2.2.2.1 _ (List.getElem_mem hdstLt)
    rw [hdstElem] at hfw
    obtain ⟨_, _, hEsLt24, _, _, _, _, _⟩ := hfw
    have hldNv : loadVal (storeMem m2 i64 resPtr dstFi) i64 (L.fieldsPtr + dstFi * 96#64 + 8#64) =
        some (BitVec.ofNat 64 es.length) := by
      obtain ⟨_, hu⟩ := caCtxFullAt_unpack (by framecalc using hm3 :
        (CaCtxFullAt L ctx st ar1 cs ⋆ _) (storeMem m2 i64 resPtr dstFi))
      obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hdstLt
        (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _)
          (storeMem m2 i64 resPtr dstFi))
      rw [hdstElem] at hsp
      rw [hDfAddr]
      exact caFieldFullAt_load_len (m := storeMem m2 i64 resPtr dstFi) (by framecalc using hsp)
    obtain ⟨okNv1, hm4⟩ :=
      store_cell64 (m := storeMem m2 i64 resPtr dstFi) (BitVec.ofNat 64 es.length)
      (by framecalc using hm3 : (cell64 (resPtr + 96#64) 0#64 ⋆ _) (storeMem m2 i64 resPtr dstFi))
    obtain ⟨okNv2, hm5⟩ :=
      store_cell64 (m := storeMem (storeMem m2 i64 resPtr dstFi) i64 (resPtr + 96#64)
        (BitVec.ofNat 64 es.length)) (BitVec.ofNat 64 es.length)
      (by framecalc using hm4 : (cell64 (resPtr + 136#64) 0#64 ⋆ _) _)
    have hRd5 : CaReads st (storeMem (storeMem (storeMem m2 i64 resPtr dstFi) i64 (resPtr + 96#64)
        (BitVec.ofNat 64 es.length)) i64 (resPtr + 136#64) (BitVec.ofNat 64 es.length)) xPtr'
          (.rat q) :=
      caReadable_in_sep (by framecalc using hm5 :
        (CaCtxFullAt L ctx st ar1 cs ⋆ _ ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR))
          (storeMem (storeMem (storeMem m2 i64 resPtr dstFi) i64 (resPtr + 96#64)
            (BitVec.ofNat 64 es.length)) i64 (resPtr + 136#64) (BitVec.ofNat 64 es.length)))
    obtain ⟨hnX5, _, hldXn5, _, hDenXn5, _⟩ := caLift_reads_rat_unpack hRd5
    refine ⟨BitVec.ofNat 64 es.length, hldNv, okNv1, okNv2, hnX5, hldXn5, ?_⟩
    fbranch hQnZ hQnNz
    · exfalso
      rw [hQnZ] at hDenXn5
      have h0 : q.num = 0 := bi_denotes_one_eq_zero hDenXn5
      exact hqNe (by cases q with | mk' num den hnz hred =>
        dsimp only at h0; subst h0
        have hd1 : den = 1 := by have : (0 : Int).natAbs.gcd den = 1 := hred; simpa using this
        subst hd1; rfl)
    -- q.num != 0 -> fit_length num 1, fit_length den 1, write coeffs[0], zero exps[0..nv-1], length
    -- = 1!
    ·
      have hqNz : q ≠ 0 := by intro h0; subst h0; exact hQnNz (bi_denotes_zero_eq_one hDenXn5)
      have hqNumNz : q.num ≠ 0 := fun h0 => hqNz (by
        cases q with | mk' num den hnz hred =>
          simp only at h0; subst h0
          have hd1 : den = 1 := by have : (0 : Int).natAbs.gcd den = 1 := hred; simpa using this
          subst hd1; rfl)
      obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena
        (by framecalc using hm5 : (CaCtxFullAt L ctx st ar1 cs ⋆ _)
          (storeMem (storeMem (storeMem m2 i64 resPtr dstFi)
            i64 (resPtr + 96#64) (BitVec.ofNat 64 es.length)) i64 (resPtr + 136#64)
              (BitVec.ofNat 64 es.length)))
      obtain ⟨dN0, hNumInit⟩ := ca_lift_mpoly_init_withDom (p := resPtr + 64#64) (nv := es.length)
        (m := storeMem (storeMem (storeMem m2 i64 resPtr dstFi)
          i64 (resPtr + 96#64) (BitVec.ofNat 64 es.length)) i64 (resPtr + 136#64)
            (BitVec.ofNat 64 es.length)) (by framecalc using hSpA)
      refine wp_call_spec hMFit ?_; dsimp only [vals, Arg.val]
      refine ⟨ar1, es.length, dN0,
        FA ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
        BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
        cell64 (resPtr + 104#64) 0#64 ⋆ cell64 (resPtr + 112#64) 0#64 ⋆
        cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) 0#64 ⋆
        cell64 (resPtr + 136#64) (BitVec.ofNat 64 es.length) ⋆
        (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR),
        har1, hEsLt24, by framecalc using hNumInit,
        fun rc1 ar2 dN' cNP eNP alN csN esN m6 _ har2 hE12 _ =>
          ⟨fun _ hAlN1 hAlNLt hCsN hEsN hm6 => ?_, fun _ hm6 => ?_⟩⟩
      · -- num fit_length succeeded! Now call den fit_length!
        wp_unfold; fbranch hbad0 _hNz; · exact absurd hbad0 (by decide)
        obtain ⟨mN, mRN, hEqN, hdN, ⟨hNCells, _⟩, hRN⟩ := sep_iff.mp
          (by framecalc using hm6 : (WithDom _ dN' ⋆ _) m6)
        have hm6u := sep_iff.mpr ⟨mN, mRN, hEqN, hdN, hNCells, hRN⟩
        obtain ⟨dD0, hDenInit⟩ :=
          ca_lift_mpoly_init_withDom (p := resPtr + 104#64) (nv := es.length) (m := m6)
          (by framecalc using hm6u)
        refine wp_call_spec hMFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar2, es.length, dD0,
          FA ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
          BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
          cell64 (resPtr + 64#64) cNP ⋆ cell64 (resPtr + 72#64) eNP ⋆
          cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) (BitVec.ofNat 64 alN) ⋆
          cell64 (resPtr + 96#64) (BitVec.ofNat 64 es.length) ⋆
          array64 cNP csN ⋆ array (t := i32) eNP esN ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR),
          har2, hEsLt24, by framecalc using hDenInit,
          fun rc2 ar3 dD' cDP eDP alD csD esD m7 _ har3 hE23 _ =>
            ⟨fun _ hAlD1 hAlDLt hCsD hEsD hm7 => ?_, fun _ hm7 => ?_⟩⟩
        · -- Both fit_lengths succeeded!
          obtain ⟨mD, mRD, hEqD, hdD, ⟨hDCells, _⟩, hRD⟩ := sep_iff.mp
            (by framecalc using hm7 : (WithDom _ dD' ⋆ _) m7)
          have hm7u := sep_iff.mpr ⟨mD, mRD, hEqD, hdD, hDCells, hRD⟩
          have hm7C := hReA ar3 (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
            BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
            cell64 (resPtr + 64#64) cNP ⋆ cell64 (resPtr + 72#64) eNP ⋆
            cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) (BitVec.ofNat 64 alN) ⋆
            cell64 (resPtr + 96#64) (BitVec.ofNat 64 es.length) ⋆
            array64 cNP csN ⋆ array (t := i32) eNP esN ⋆
            cell64 (resPtr + 104#64) cDP ⋆ cell64 (resPtr + 112#64) eDP ⋆
            cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) (BitVec.ofNat 64 alD) ⋆
            cell64 (resPtr + 136#64) (BitVec.ofNat 64 es.length) ⋆
            array64 cDP csD ⋆ array (t := i32) eDP esD ⋆
            (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m7 (by framecalc using hm7u)
          wp_unfold; fbranch hbad0 _hNz; · exact absurd hbad0 (by decide)
          have hAlN1' : 1 ≤ alN := by simpa using hAlN1
          have hAlD1' : 1 ≤ alD := by simpa using hAlD1
          rcases csN with _ | ⟨wN0, cTN⟩; · simp at hCsN; omega
          rcases csD with _ | ⟨wD0, cTD⟩; · simp at hCsD; omega
          simp only [array64] at hm7C
          have hRd7a : CaReads st m7 xPtr' (.rat q) :=
            caReadable_in_sep (by framecalc using hm7C :
              (CaCtxFullAt L ctx st ar3 cs ⋆ _ ⋆
                (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m7)
          obtain ⟨hnX6, hdX6, hldXn6, hldXd6, hDenXn6, hDenXd6⟩ := caLift_reads_rat_unpack hRd7a
          have hldCNP : loadVal m7 i64 (resPtr + 64#64) = some cNP :=
            loadVal_cell64 (by framecalc using hm7C)
          obtain ⟨okCN, hm8a⟩ :=
            store_cell64 (m := m7) hnX6 (by framecalc using hm7C : (cell64 cNP wN0 ⋆ _) m7)
          have hRd7b : CaReads st (storeMem m7 i64 cNP hnX6) xPtr' (.rat q) :=
            caReadable_in_sep (by framecalc using hm8a :
              (CaCtxFullAt L ctx st ar3 cs ⋆ _ ⋆
                (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR))
                  (storeMem m7 i64 cNP hnX6))
          obtain ⟨_, hdX7, _, hldXd7, _, hDenXd7⟩ := caLift_reads_rat_unpack hRd7b
          have hldCDP : loadVal (storeMem m7 i64 cNP hnX6) i64 (resPtr + 104#64) = some cDP :=
            loadVal_cell64 (by framecalc using hm8a)
          obtain ⟨okCD, hm8⟩ := store_cell64 (m := storeMem m7 i64 cNP hnX6) hdX7
            (by framecalc using hm8a : (cell64 cDP wD0 ⋆ _) (storeMem m7 i64 cNP hnX6))
          have hm8d :=
            hDropR1 _ (storeMem (storeMem m7 i64 cNP hnX6) i64 cDP hdX7) (by framecalc using hm8)
          have hC0N : cNP + (0 : BitVec 64) * 8 = cNP := by simp
          have hC0D : cDP + (0 : BitVec 64) * 8 = cDP := by simp
          refine ⟨cNP, hldCNP, hnX6, hldXn6, by simpa [hC0N] using okCN,
            cDP, by simpa [hC0N] using hldCDP, hdX7, by simpa [hC0N] using hldXd7,
            by simpa [hC0N, hC0D] using okCD, ?_⟩
          have hNvNat : (BitVec.ofNat 64 es.length).toNat = es.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hC0N, hC0D]
          refine wp_loop_vars1 (t1 := i64) (μ := fun (vv : BitVec 64) => es.length - vv.toNat)
            (Inv := fun (vv : BitVec 64) mv =>
              ∃ (hvLe : vv.toNat ≤ es.length) (esN' esD' : List (BitVec 32))
                (hLN : esN'.length = alN * es.length) (hLD : esD'.length = alD * es.length),
                (∀ k (hk : k < vv.toNat), esN'[k]'(by
                  have : es.length ≤ alN * es.length :=
                    Nat.le_mul_of_pos_left _ (by omega); omega) = 0#32) ∧
                (∀ k (hk : k < vv.toNat), esD'[k]'(by
                  have : es.length ≤ alD * es.length :=
                    Nat.le_mul_of_pos_left _ (by omega); omega) = 0#32) ∧
                (CaCtxFullAt L ctx st ar3 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
                 BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
                 cell64 (resPtr + 64#64) cNP ⋆ cell64 (resPtr + 72#64) eNP ⋆
                 cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) (BitVec.ofNat 64 alN) ⋆
                 cell64 (resPtr + 96#64) (BitVec.ofNat 64 es.length) ⋆
                 cell64 cNP hnX6 ⋆ array64 (cNP + 8#64) cTN ⋆ array (t := i32) eNP esN' ⋆
                 cell64 (resPtr + 104#64) cDP ⋆ cell64 (resPtr + 112#64) eDP ⋆
                 cell64 (resPtr + 120#64) 0#64 ⋆ cell64 (resPtr + 128#64) (BitVec.ofNat 64 alD) ⋆
                 cell64 (resPtr + 136#64) (BitVec.ofNat 64 es.length) ⋆
                 cell64 cDP hdX7 ⋆ array64 (cDP + 8#64) cTD ⋆ array (t := i32) eDP esD' ⋆ R1) mv)
            (fun J vv mv hBack ⟨hvLe, esN', esD', hLN, hLD, hZN, hZD, hmv⟩ => by
              wp_unfold; fbranch hvlt hvge
              · rw [hNvNat] at hvlt
                have hv1 : (vv + 1#64).toNat = vv.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                have hvvBv : BitVec.ofNat 64 vv.toNat = vv := by apply BitVec.eq_of_toNat_eq; simp
                have hENLt : vv.toNat < esN'.length := by
                  have : es.length ≤ alN * es.length := Nat.le_mul_of_pos_left _ (by omega); omega
                have hEDLt : vv.toNat < esD'.length := by
                  have : es.length ≤ alD * es.length := Nat.le_mul_of_pos_left _ (by omega); omega
                have hldEN : loadVal mv i64 (resPtr + 72#64) = some eNP :=
                  loadVal_cell64 (by framecalc using hmv)
                obtain ⟨okEN, hmv1⟩ := ca_lift_zero_u32_loop_step hENLt
                  (by framecalc using hmv : (array (t := i32) eNP esN' ⋆ _) mv)
                rw [hvvBv] at okEN hmv1
                have hldED : loadVal (storeMem mv i32 (eNP + vv * 4#64) 0#32) i64
                  (resPtr + 112#64) = some eDP :=
                  loadVal_cell64 (by framecalc using hmv1)
                obtain ⟨okED, hmv2⟩ :=
                  ca_lift_zero_u32_loop_step (m := storeMem mv i32 (eNP + vv * 4#64) 0#32) hEDLt
                  (by framecalc using hmv1 : (array (t := i32) eDP esD' ⋆ _)
                    (storeMem mv i32 (eNP + vv * 4#64) 0#32))
                rw [hvvBv] at okED hmv2
                refine ⟨eNP, hldEN, okEN, eDP, hldED, okED, ?_⟩
                exact hBack (vv + 1#64) _
                  (by rw [hv1]; exact Nat.sub_lt_sub_left hvlt (Nat.lt_succ_self _))
                  ⟨by rw [hv1]; exact hvlt, esN'.set vv.toNat 0#32, esD'.set vv.toNat 0#32,
                   by simp [hLN], by simp [hLD],
                   fun k hk => by
                     by_cases hkv : k = vv.toNat
                     · subst hkv; simp [List.getElem_set_self]
                     · rw [List.getElem_set_ne (Ne.symm hkv)]
                       exact hZN k
                         (by rw [hv1] at hk; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkv),
                   fun k hk => by
                     by_cases hkv : k = vv.toNat
                     · subst hkv; simp [List.getElem_set_self]
                     · rw [List.getElem_set_ne (Ne.symm hkv)]
                       exact hZD k
                         (by rw [hv1] at hk; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkv),
                   by framecalc using hmv2⟩
              · rw [hNvNat] at hvge
                obtain ⟨okLN, hmv1⟩ := store_cell64 (m := mv) 1#64
                  (by framecalc using hmv : (cell64 (resPtr + 80#64) 0#64 ⋆ _) mv)
                obtain ⟨okLD, hmv2⟩ :=
                  store_cell64 (m := storeMem mv i64 (resPtr + 80#64) 1#64) 1#64
                  (by framecalc using hmv1 : (cell64 (resPtr + 120#64) 0#64 ⋆ _) _)
                refine ⟨okLN, okLD, ?_⟩
                let numQ : FmpzMpoly := ⟨es.length, [⟨q.num, List.replicate es.length 0⟩]⟩
                let denQ : FmpzMpoly := ⟨es.length, [⟨(q.den : Int), List.replicate es.length 0⟩]⟩
                have hNumAt : (FmpzMpolyAt st (resPtr + 64#64) numQ ⋆
                    (CaCtxFullAt L ctx st ar3 cs ⋆ cell64 resPtr dstFi ⋆
                      cell64 (resPtr + 8#64) 0#64 ⋆
                     BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
                     cell64 (resPtr + 104#64) cDP ⋆ cell64 (resPtr + 112#64) eDP ⋆
                     cell64 (resPtr + 120#64) 1#64 ⋆
                       cell64 (resPtr + 128#64) (BitVec.ofNat 64 alD) ⋆
                     cell64 (resPtr + 136#64) (BitVec.ofNat 64 es.length) ⋆
                     cell64 cDP hdX7 ⋆ array64 (cDP + 8#64) cTD ⋆ array (t := i32) eDP esD' ⋆ R1))
                    (storeMem (storeMem mv i64 (resPtr + 80#64) 1#64) i64 (resPtr + 120#64) 1#64) :=
                  ca_lift_const_mpoly_pack (cT := cTN) hqNumNz hAlN1' (by omega)
                    (by simp at hCsN; omega) hLN (fun k hk => hZN k (by omega)) hDenXn6
                    (by framecalc using hmv2)
                have hDenAt : (FmpzMpolyAt st (resPtr + 104#64) denQ ⋆
                    (CaCtxFullAt L ctx st ar3 cs ⋆ cell64 resPtr dstFi ⋆
                      cell64 (resPtr + 8#64) 0#64 ⋆
                     BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
                     FmpzMpolyAt st (resPtr + 64#64) numQ ⋆ R1))
                    (storeMem (storeMem mv i64 (resPtr + 80#64) 1#64) i64 (resPtr + 120#64) 1#64) :=
                  ca_lift_const_mpoly_pack (cT := cTD) (by have := q.den_nz; omega) hAlD1'
                    (by omega) (by simp at hCsD; omega) hLD (fun k hk => hZD k (by omega)) hDenXd7
                    (by framecalc using hNumAt)
                obtain ⟨hCanQ, hFull, hDenQ⟩ := ca_lift_qq_mpoly_nz_pack_full hqNumNz hdstBv hdf
                  hDenAt
                obtain ⟨ar4, har4, hE34, hmv'⟩ := hRet st ar3
                  (CaFullAt st resPtr (.mpolyQ dstFi.toNat numQ denQ))
                  (storeMem (storeMem mv i64 (resPtr + 80#64) 1#64) i64 (resPtr + 120#64) 1#64)
                  har3 hFull
                exact (hQ 1#64 st ar4 (.mpolyQ dstFi.toNat numQ denQ) _ (Or.inr rfl)
                  ⟨hst, PoolState.Extends.refl st, har4,
                   ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12
                     (ArenaState.Extends.trans hE23 hE34))⟩).1 rfl
                  ⟨es, ideal, iv, sc, vp, hdf, rfl, rfl, hCanQ,
                   mpoly_const_u32 es.length q.num, mpoly_const_u32 es.length (q.den : Int)⟩
                  (fun _ => ⟨(fun _ h => by cases h), rfl⟩)
                  (fun _ hSc => by simp [caFieldScale, caElemFieldIdx, hdf, hSc])
                  (fun _ => ⟨hDenQ, fun h => by simp [CaIsPole] at h⟩)
                  (by framecalc using hmv'))
            (fun J hJ => by wp_unfold; exact hJ 0#64 _ ⟨Nat.zero_le _, esN, esD, hEsN, hEsD,
              fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
              by framecalc using hm8d⟩)
        · -- den fit_length failed! Return 0 directly!
          obtain ⟨ar4, har4, hE34, hm7'⟩ := ca_lift_qq_mpoly_nz_fail_den (m7 := m7) (FA := FA)
            (resPtr := resPtr) (xPtr' := xPtr') (q := q) har3 hEsLt24 (by omega) hCsN hEsN hReA
            hRet (by framecalc using hm7)
          wp_unfold; fbranch _h0 hbad0
          · exact (hQ 0#64 st ar4 (.rat 0) m7 (Or.inl rfl)
              ⟨hst, PoolState.Extends.refl st, har4,
               ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12
                 (ArenaState.Extends.trans hE23 hE34))⟩).2 rfl (by framecalc using hm7')
          · exact absurd rfl hbad0
      · -- num fit_length failed! Return 0 directly!
        obtain ⟨mN, mRN, hEqN, hdN, ⟨hNSl, _⟩, hRN⟩ := sep_iff.mp
          (by framecalc using hm6 : (WithDom (FmpzMpolySlot (resPtr + 64#64)) dN' ⋆ _) m6)
        have hm6u := sep_iff.mpr ⟨mN, mRN, hEqN, hdN, hNSl, hRN⟩
        have hm6C := hReA ar2 (cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
          BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
          FmpzMpolySlot (resPtr + 64#64) ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
          cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
          cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) (BitVec.ofNat 64 es.length) ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.rat q) ∧ R1 mR)) m6 (by framecalc using hm6u)
        have hm6d := hDropR1 _ m6 (by framecalc using hm6C)
        have hR40 :=
          mpolyCells5_to_region40 (p := resPtr + 104#64) (m := m6) (by framecalc using hm6d)
        obtain ⟨ar3, har3, hE23, hm6'⟩ := ca_lift_mpoly_slot_reg_retire (m := m6) har2 hRet
          (by framecalc using hR40)
        wp_unfold; fbranch _h0 hbad0
        · exact (hQ 0#64 st ar3 (.rat 0) m6 (Or.inl rfl)
            ⟨hst, PoolState.Extends.refl st, har3,
             ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE12 hE23)⟩).2 rfl
            (by framecalc using hm6')
        · exact absurd rfl hbad0
  · exact ca_lift_exec_alias_wp (x := .rat q) hCopy hAlloc hInit hst har trivial hm
      (fun ar' m' har' hE hm' => (hQ 0#64 st ar' (.rat 0) m' (Or.inl rfl)
        ⟨hst, PoolState.Extends.refl st, har', hE⟩).2 rfl hm') hJoin


theorem ca_lift_to_field_wp_qq (Γ : Env)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hQZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hQOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hMOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hMFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr dstFi : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {q : Rat} {df : CaFieldEntry} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) (hdf : cs.fields[dstFi.toNat]? = some df) (hdstNz : dstFi ≠ 0#64)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.rat q) R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (x' : CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → CaElemWf cs x' →
        ((∀ tag, CaElemRef.rat q ≠ .special tag) →
          (∀ tag, x' ≠ .special tag) ∧ caElemFieldIdx x' = dstFi.toNat) →
        (caFieldScale cs (caElemFieldIdx (.rat q)) = 1 → df.scale = 1 →
          caFieldScale cs (caElemFieldIdx x') = 1) →
        (CaFieldCompatible cs (caElemFieldIdx (.rat q)) dstFi.toNat →
          (∀ z : CComplex, caDen cs.toRef (.rat q) = some z →
            caDen cs.toRef x' = some z ∧ caElemFieldIdx x' = dstFi.toNat) ∧
          (CaIsPole cs (.rat q) → CaIsPole cs x')) →
        (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullAt st' resPtr x' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_lift_to_field.body (ctx, resPtr, xPtr, dstFi, ()) m Q X := by
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hdstBv : BitVec.ofNat 64 dstFi.toNat = dstFi := by apply BitVec.eq_of_toNat_eq; simp
  cases df with
  | qq =>
    exfalso; have hqq := hctxWf.2.2.2.2.2.2.2.2 dstFi.toNat hdf
    exact hdstNz (by rw [← hdstBv, hqq])
  | nf eIdx minp =>
    exact ca_lift_to_field_wp_qq_nf Γ hCopy hAlloc hInit hQZero hQOne hst har hdf hdstNz hm hQ
  | mpoly es ideal iv sc vp =>
    by_cases hq0 : q = 0
    · exact ca_lift_to_field_wp_qq_mpoly_z Γ hCopy hAlloc hInit hMOne hst har hdf hq0 hdstNz hm hQ
    · exact ca_lift_to_field_wp_qq_mpoly_nz Γ hCopy hAlloc hInit hMFit hst har hdf hq0 hdstNz hm hQ


end

end LeanQbe.T.Examples.Flint.Proofs
