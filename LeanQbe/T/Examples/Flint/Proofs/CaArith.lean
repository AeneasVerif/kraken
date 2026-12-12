/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
public import LeanQbe.T.Examples.Flint.Proofs.CaCore
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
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
import Init.Grind.Ordered.Rat

/-!
# FrameCalc WP Proofs for Calcium `ca` Layer 2 Exact Field Arithmetic (`14`–`28`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `14`–`28` of `Flint/Src/Ca.lean`:
* `ca_neg`, `ca_addsub`, `ca_add`, `ca_sub`, `ca_mul`, `ca_sqr`
* `ca_inv_quad_monomial_fast`, `ca_inv`, `ca_div`
* `ca_add_si`, `ca_sub_si`, `ca_mul_si`, `ca_div_si`, `ca_pow_ui`, `ca_pow_si`.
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
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

private theorem mem_inter_empty_of_disj {m1 m2 : Mem 64} (h : ∀ k, k ∈ m1 → k ∉ m2) :
    m1.inter m2 = ∅ := by
  rw [inter_eq]; ext k; simp only [getElem?_inter]
  by_cases h1 : k ∈ m1
  · have h2 := h k h1; simp [h2]
  · simp [Std.ExtHashMap.getElem?_eq_none h1]

private theorem mem_union_comm_of_disj {m1 m2 : Mem 64} (hd : m1.inter m2 = ∅) :
    m1.union m2 = m2.union m1 := by
  ext k; simp only [union_eq, getElem?_union]
  have h0 := eq_empty_iff_forall_not_mem.mp hd k
  simp only [inter_eq, mem_inter_iff, not_and] at h0
  cases h1 : m1[k]? <;> cases h2 : m2[k]? <;> simp
  exfalso; exact h0 (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h1]; rfl))
    (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h2]; rfl))

private theorem mem_union_assoc (m1 m2 m3 : Mem 64) :
    (m1.union m2).union m3 = m1.union (m2.union m3) := by
  ext k; simp only [union_eq, getElem?_union]
  cases m1[k]? <;> cases m2[k]? <;> cases m3[k]? <;> rfl

theorem caUnaryPre_frame_right {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {res x : BitVec 64} {xv : CaElemRef} {P R : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ CaUnaryPre L st cs res x xv R) m) :
    CaUnaryPre L st cs res x xv (P ⋆ R) m := by
  obtain ⟨mP, mU, rfl, hdPU, hP, hU⟩ := sep_iff.mp hm
  unfold CaUnaryPre at hU ⊢
  obtain ⟨mRes, mR, rfl, hdRR, hRes, hRx, hR⟩ := sep_iff.mp hU
  have hdPRes : ∀ k, k ∈ mP → k ∉ mRes := fun k hk hr =>
    (eq_empty_iff_forall_not_mem.mp hdPU k)
      (by rw [inter_eq, mem_inter_iff]
          exact ⟨hk, by rw [union_eq, mem_union_iff]; exact Or.inl hr⟩)
  have hdPR : ∀ k, k ∈ mP → k ∉ mR := fun k hk hr =>
    (eq_empty_iff_forall_not_mem.mp hdPU k)
      (by rw [inter_eq, mem_inter_iff]
          exact ⟨hk, by rw [union_eq, mem_union_iff]; exact Or.inr hr⟩)
  have hdResR : ∀ k, k ∈ mRes → k ∉ mR := fun k hk hr =>
    (eq_empty_iff_forall_not_mem.mp hdRR k) (by rw [inter_eq, mem_inter_iff]; exact ⟨hk, hr⟩)
  refine sep_iff.mpr ⟨mRes, mP.union mR, ?_, ?_, hRes,
    fun hne => CaReadable.mono_mem memSub_union_right (hRx hne),
    sep_iff.mpr ⟨mP, mR, rfl, mem_inter_empty_of_disj hdPR, hP, hR⟩⟩
  · rw [← mem_union_assoc, mem_union_comm_of_disj
      (mem_inter_empty_of_disj fun k hk hp => hdPRes k hp hk), mem_union_assoc]
  · exact mem_inter_empty_of_disj fun k hk h2 => by
      rw [union_eq, mem_union_iff] at h2
      rcases h2 with hp | hr
      · exact hdPRes k hp hk
      · exact hdResR k hk hr

/-! ## Shared `CaUnaryPre` / `CaBinPre` Aliasing & Temp-Slot Combinators -/

theorem caFieldScale_zeroA {L : CaCtxLayout} {cs : CaCtxState} (hwf : cs.Wf L) :
    caFieldScale cs 0 = 1 := by
  simp only [caFieldScale, hwf.2.2.2.2.1, Option.map_some, CaFieldEntry.scale, Option.getD_some]

theorem caFieldScale_mono {L : CaCtxLayout} {cs cs' : CaCtxState} {x : CaElemRef}
    (hwf : cs.Wf L) (hExt : cs.Extends cs') (hxwf : CaElemWf cs x) :
    caFieldScale cs' (caElemFieldIdx x) = caFieldScale cs (caElemFieldIdx x) := by
  have hlt := (caElemWf_field_lt hwf hxwf).1
  simp only [caFieldScale, hExt.2.2.2.2.1 _ hlt]

theorem caIsPole_den_none {cs : CaCtxState} {x : CaElemRef} (hp : CaIsPole cs x) :
    caDen cs.toRef x = none := by
  cases x with
  | rat _ => cases hp
  | nf _ _ => cases hp
  | special _ => rfl
  | mpolyQ fi num den =>
    obtain ⟨f, hf, _, hd0⟩ := hp
    simp only [caDen, CaCtxState.toRef, List.getElem?_map, hf, Option.map_some, hd0, ↓reduceIte]

theorem caFullAt_head_mem {st : PoolState} {p : BitVec 64} {x : CaElemRef} {m : Mem 64}
    (hm : CaFullAt st p x m) : p ∈ m := by
  have h0 : (CaFullAt st p x ⋆ emp) m := by framecalc using hm
  have hr := caFullAt_to_caReads h0
  have hld : ∃ w : BitVec 64, loadVal m i64 p = some w := by
    cases x with
    | rat _ => exact ⟨0#64, hr.1⟩
    | nf fi _ => exact ⟨BitVec.ofNat 64 fi, hr.1⟩
    | mpolyQ fi _ _ => exact ⟨BitVec.ofNat 64 fi, hr.1⟩
    | special _ => exact hr.1
  obtain ⟨w, hw⟩ := hld
  rw [loadVal, Option.bind_eq_some_iff] at hw
  obtain ⟨i, hi, _⟩ := hw
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, _⟩ := hi
  simpa using Mem.mem_of_loadBytes hbs (show 0 < 8 by decide)

theorem caFullSlot_head_mem {p : BitVec 64} {m : Mem 64} (hm : CaFullSlot p m) : p ∈ m := by
  obtain ⟨D, hD⟩ := hm
  obtain ⟨mH, mD, rfl, _, hH, _⟩ := sep_iff.mp hD
  unfold CaHdrSlot at hH
  obtain ⟨bs, hlen, hbs⟩ := hH
  have hp : p ∈ mH := by
    rw [hbs, mem_At_iff]; exact ⟨0, by omega, by simp⟩
  rw [union_eq, mem_union_iff]; exact Or.inl hp

theorem caFullAt_ne_caFullSlot {st : PoolState} {p q : BitVec 64} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st p x ⋆ CaFullSlot q ⋆ R) m) : q ≠ p := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp
    (by framecalc using hm : (CaFullAt st q x ⋆ (CaFullSlot q ⋆ R)) m)
  obtain ⟨mS, mR, hu, _, hS, _⟩ := sep_iff.mp h2
  have hp1 : q ∈ m1 := caFullAt_head_mem h1
  have hp2 : q ∈ m2 := by rw [← hu, union_eq, mem_union_iff]; exact Or.inl (caFullSlot_head_mem hS)
  exact (eq_empty_iff_forall_not_mem.mp hd q) (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

theorem caFullAt_ne_caFullAt {st : PoolState} {p q : BitVec 64} {x y : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st p x ⋆ CaFullAt st q y ⋆ R) m) : q ≠ p := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp
    (by framecalc using hm : (CaFullAt st q x ⋆ (CaFullAt st q y ⋆ R)) m)
  obtain ⟨mS, mR, hu, _, hS, _⟩ := sep_iff.mp h2
  have hp1 : q ∈ m1 := caFullAt_head_mem h1
  have hp2 : q ∈ m2 := by rw [← hu, union_eq, mem_union_iff]; exact Or.inl (caFullAt_head_mem hS)
  exact (eq_empty_iff_forall_not_mem.mp hd q) (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

theorem caFullSlot_ne_caFullSlot {p q : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullSlot p ⋆ CaFullSlot q ⋆ R) m) : q ≠ p := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp
    (by framecalc using hm : (CaFullSlot q ⋆ (CaFullSlot q ⋆ R)) m)
  obtain ⟨mS, mR, hu, _, hS, _⟩ := sep_iff.mp h2
  have hp1 : q ∈ m1 := caFullSlot_head_mem h1
  have hp2 : q ∈ m2 := by rw [← hu, union_eq, mem_union_iff]; exact Or.inl (caFullSlot_head_mem hS)
  exact (eq_empty_iff_forall_not_mem.mp hd q) (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

theorem caUnaryPre_monoA {L : CaCtxLayout} {st st' : PoolState} {cs cs' : CaCtxState}
    {res x : BitVec 64} {xv : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hSt : st.Extends st') (hCs : cs.Extends cs')
    (hm : CaUnaryPre L st cs res x xv R m) : CaUnaryPre L st' cs' res x xv R m := by
  unfold CaUnaryPre at hm ⊢
  obtain ⟨m1, m2, rfl, hd, h1, hRd, hR⟩ := sep_iff.mp hm
  refine sep_iff.mpr ⟨m1, m2, rfl, hd, ?_, fun hne => CaReadable.mono hSt hCs (hRd hne), hR⟩
  by_cases heq : res = x
  · simp only [heq, ↓reduceIte] at h1 ⊢; exact CaFullAt.mono hSt h1
  · simp only [heq, ↓reduceIte] at h1 ⊢; exact h1

theorem caBinPre_mono {L : CaCtxLayout} {st st' : PoolState} {cs cs' : CaCtxState}
    {res x y : BitVec 64} {xv yv : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hSt : st.Extends st') (hCs : cs.Extends cs')
    (hm : CaBinPre L st cs res x y xv yv R m) : CaBinPre L st' cs' res x y xv yv R m := by
  unfold CaBinPre at hm ⊢
  obtain ⟨m1, m2, rfl, hd, h1, hRx, hRy, hR⟩ := sep_iff.mp hm
  refine sep_iff.mpr ⟨m1, m2, rfl, hd, ?_,
    fun hne => CaReadable.mono hSt hCs (hRx hne),
    fun hne => CaReadable.mono hSt hCs (hRy hne), hR⟩
  by_cases hx : res = x
  · simp only [hx, ↓reduceIte] at h1 ⊢
    by_cases hy : x = y
    · simp only [hy, ↓reduceIte] at h1 ⊢; exact ⟨h1.1, CaFullAt.mono hSt h1.2⟩
    · simp only [hy, ↓reduceIte] at h1 ⊢; exact CaFullAt.mono hSt h1
  · simp only [hx, ↓reduceIte] at h1 ⊢
    by_cases hy : res = y
    · simp only [hy, ↓reduceIte] at h1 ⊢; exact CaFullAt.mono hSt h1
    · simp only [hy, ↓reduceIte] at h1 ⊢; exact h1

theorem caUnaryPre_to_slot {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {res x : BitVec 64} {xv : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CaUnaryPre L st cs res x xv R m) : (CaFullSlot res ⋆ R) m := by
  unfold CaUnaryPre at hm
  obtain ⟨m1, m2, rfl, hd, h1, _, hR⟩ := sep_iff.mp hm
  refine sep_iff.mpr ⟨m1, m2, rfl, hd, ?_, hR⟩
  by_cases heq : res = x
  · subst heq; simp only [↓reduceIte] at h1; exact caFullAt_to_caFullSlot h1
  · simp only [heq, ↓reduceIte] at h1; exact h1

theorem caBinPre_to_slot {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {res x y : BitVec 64} {xv yv : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CaBinPre L st cs res x y xv yv R m) : (CaFullSlot res ⋆ R) m := by
  unfold CaBinPre at hm
  obtain ⟨m1, m2, rfl, hd, h1, _, _, hR⟩ := sep_iff.mp hm
  refine sep_iff.mpr ⟨m1, m2, rfl, hd, ?_, hR⟩
  by_cases hx : res = x
  · subst hx; simp only [↓reduceIte] at h1
    by_cases hy : res = y
    · subst hy; simp only [↓reduceIte] at h1; exact caFullAt_to_caFullSlot h1.2
    · simp only [hy, ↓reduceIte] at h1; exact caFullAt_to_caFullSlot h1
  · simp only [hx, ↓reduceIte] at h1
    by_cases hy : res = y
    · subst hy; simp only [↓reduceIte] at h1; exact caFullAt_to_caFullSlot h1
    · simp only [hy, ↓reduceIte] at h1; exact h1

theorem caUnaryPre_with_temp_to_binPre {L : CaCtxLayout} {st : PoolState}
    {cs : CaCtxState} {res x yv : BitVec 64} {xv yVal : CaElemRef} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (CaFullAt st yv yVal ⋆ CaUnaryPre L st cs res x xv R) m) :
    CaBinPre L st cs res x yv xv yVal (CaFullAt st yv yVal ⋆ R) m := by
  obtain ⟨mY, mU, rfl, hdYU, hY, hU⟩ := sep_iff.mp hm
  unfold CaUnaryPre at hU
  obtain ⟨mRes, mR, rfl, hdRR, hRes, hRx, hR⟩ := sep_iff.mp hU
  have hdYRes : ∀ k, k ∈ mY → k ∉ mRes := fun k hk hres =>
    (eq_empty_iff_forall_not_mem.mp hdYU k)
      (by rw [inter_eq, mem_inter_iff]
          exact ⟨hk, by rw [union_eq, mem_union_iff]; exact Or.inl hres⟩)
  have hdYR : ∀ k, k ∈ mY → k ∉ mR := fun k hk hr =>
    (eq_empty_iff_forall_not_mem.mp hdYU k)
      (by rw [inter_eq, mem_inter_iff]
          exact ⟨hk, by rw [union_eq, mem_union_iff]; exact Or.inr hr⟩)
  have hdResR : ∀ k, k ∈ mRes → k ∉ mR := fun k hk hr =>
    (eq_empty_iff_forall_not_mem.mp hdRR k) (by rw [inter_eq, mem_inter_iff]; exact ⟨hk, hr⟩)
  have hDisjYR : mY.inter mR = ∅ := mem_inter_empty_of_disj hdYR
  have hne : res ≠ yv := by
    by_cases hx : res = x
    · subst hx; simp only [↓reduceIte] at hRes
      have h0 : (CaFullAt st yv yVal ⋆ CaFullAt st res xv ⋆ R) (mY.union (mRes.union mR)) := by
        have ha := sep_iff.mpr ⟨mY, mRes.union mR, rfl, hdYU, hY,
          sep_iff.mpr ⟨mRes, mR, rfl, hdRR, hRes, hR⟩⟩
        framecalc using ha
      exact caFullAt_ne_caFullAt h0
    · simp only [hx, ↓reduceIte] at hRes
      have h0 : (CaFullAt st yv yVal ⋆ CaFullSlot res ⋆ R) (mY.union (mRes.union mR)) := by
        have ha := sep_iff.mpr ⟨mY, mRes.union mR, rfl, hdYU, hY,
          sep_iff.mpr ⟨mRes, mR, rfl, hdRR, hRes, hR⟩⟩
        framecalc using ha
      exact caFullAt_ne_caFullSlot h0
  have hYR : (CaFullAt st yv yVal ⋆ R) (mY.union mR) := sep_iff.mpr ⟨mY, mR, rfl, hDisjYR, hY, hR⟩
  have hRy : CaReadable L st cs (mY.union mR) yv yVal := Or.inl (caFullAt_to_caReads hYR)
  have hDisjResYR : mRes.inter (mY.union mR) = ∅ :=
    mem_inter_empty_of_disj fun k hk h2 => by
      rw [union_eq, mem_union_iff] at h2
      rcases h2 with hy | hr
      · exact hdYRes k hy hk
      · exact hdResR k hk hr
  have hUnionEq : mRes.union (mY.union mR) = mY.union (mRes.union mR) := by
    rw [← mem_union_assoc,
      mem_union_comm_of_disj (mem_inter_empty_of_disj fun k hk hy => hdYRes k hy hk),
      mem_union_assoc]
  unfold CaBinPre
  refine sep_iff.mpr ⟨mRes, mY.union mR, hUnionEq, hDisjResYR, ?_,
    fun hnx => CaReadable.mono_mem memSub_union_right (hRx hnx), fun _ => hRy, hYR⟩
  by_cases hx : res = x
  · subst hx; simp only [↓reduceIte, hne] at hRes ⊢; exact hRes
  · simp only [hx, hne, ↓reduceIte] at hRes ⊢; exact hRes

theorem caReads_head_mem {st : PoolState} {m : Mem 64} {p : BitVec 64} {x : CaElemRef}
    (hr : CaReads st m p x) : p ∈ m := by
  have hld : ∃ w : BitVec 64, loadVal m i64 p = some w := by
    cases x with
    | rat _ => exact ⟨0#64, hr.1⟩
    | nf fi _ => exact ⟨BitVec.ofNat 64 fi, hr.1⟩
    | mpolyQ fi _ _ => exact ⟨BitVec.ofNat 64 fi, hr.1⟩
    | special _ => exact hr.1
  obtain ⟨w, hw⟩ := hld
  rw [loadVal, Option.bind_eq_some_iff] at hw
  obtain ⟨i, hi, _⟩ := hw
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, _⟩ := hi
  simpa using Mem.mem_of_loadBytes hbs (show 0 < 8 by decide)

theorem caBinPre_with_slot_to_unary_y {L : CaCtxLayout} {ctx tmp res x y : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xv yv : CaElemRef} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot tmp ⋆ CaBinPre L st cs res x y xv yv R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaUnaryPre L st cs tmp y yv (CaBinPre L st cs res x y xv yv R)) m := by
  obtain ⟨mT, mCB, rfl, hdTCB, hT, hCB⟩ := sep_iff.mp
    (by framecalc using hm :
      (CaFullSlot tmp ⋆ (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs res x y xv yv R)) m)
  obtain ⟨mC, mB, rfl, hdCB, hC, hB⟩ := sep_iff.mp hCB
  unfold CaBinPre at hB
  obtain ⟨mRes, mR, huB, hdBR, hRes, hRx, hRy, hR⟩ := sep_iff.mp hB
  have hB' : CaBinPre L st cs res x y xv yv R mB :=
    sep_iff.mpr ⟨mRes, mR, huB, hdBR, hRes, hRx, hRy, hR⟩
  have hne : tmp ≠ y := by
    intro hty; subst hty
    have hpT : tmp ∈ mT := caFullSlot_head_mem hT
    have hpCB : tmp ∈ mC.union mB := by
      by_cases hxy : res = tmp
      · subst hxy
        have hSl : CaFullSlot res mRes := by
          by_cases hx : res = x
          · subst hx; simp only [↓reduceIte] at hRes; exact caFullAt_to_caFullSlot hRes.2
          · simp only [hx, ↓reduceIte] at hRes; exact caFullAt_to_caFullSlot hRes
        rw [union_eq, mem_union_iff]; refine Or.inr ?_
        rw [← huB, union_eq, mem_union_iff]; exact Or.inl (caFullSlot_head_mem hSl)
      · rcases hRy hxy with hr | ⟨aidx, hlt, hp, ha⟩ |
          ⟨_, _, _, _, _, _, _, _, _, hld0, hld8, hq, _⟩
        · rw [union_eq, mem_union_iff]; refine Or.inr ?_
          rw [← huB, union_eq, mem_union_iff]; exact Or.inr (caReads_head_mem hr)
        · rw [union_eq, mem_union_iff]; refine Or.inl ?_
          have hmC : (CaCtxFullAt L ctx st ar cs ⋆ emp) mC := by framecalc using hC
          obtain ⟨_, hu⟩ := caCtxFullAt_unpack hmC
          have harg := caArgArrayAt_getElem_reads (i := aidx) hlt
            (by framecalc using hu : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mC)
          rw [← hp] at harg; exact caReads_head_mem harg
        · rw [union_eq, mem_union_iff]; refine Or.inr ?_
          rw [← huB, union_eq, mem_union_iff]
          exact Or.inr (caReads_head_mem (st := st) (x := .special 0) ⟨⟨_, hld0⟩, hld8, hq⟩)
    exact (eq_empty_iff_forall_not_mem.mp hdTCB tmp)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨hpT, hpCB⟩)
  have hRyB : CaReadable L st cs mB y yv := by
    by_cases hxy : res = y
    · subst hxy
      have hAt : CaFullAt st res yv mRes := by
        by_cases hx : res = x
        · subst hx; simp only [↓reduceIte] at hRes; rw [← hRes.1]; exact hRes.2
        · simp only [hx, ↓reduceIte] at hRes; exact hRes
      exact Or.inl (caFullAt_to_caReads (sep_iff.mpr ⟨mRes, mR, huB, hdBR, hAt, hR⟩))
    · exact CaReadable.mono_mem (by rw [← huB]; exact memSub_union_right) (hRy hxy)
  have hdTC : ∀ k, k ∈ mT → k ∉ mC := fun k hk hc =>
    (eq_empty_iff_forall_not_mem.mp hdTCB k)
      (by rw [inter_eq, mem_inter_iff]
          exact ⟨hk, by rw [union_eq, mem_union_iff]; exact Or.inl hc⟩)
  have hdTB : ∀ k, k ∈ mT → k ∉ mB := fun k hk hb =>
    (eq_empty_iff_forall_not_mem.mp hdTCB k)
      (by rw [inter_eq, mem_inter_iff]
          exact ⟨hk, by rw [union_eq, mem_union_iff]; exact Or.inr hb⟩)
  have hdCB' : ∀ k, k ∈ mC → k ∉ mB := fun k hk hb =>
    (eq_empty_iff_forall_not_mem.mp hdCB k) (by rw [inter_eq, mem_inter_iff]; exact ⟨hk, hb⟩)
  have hU : CaUnaryPre L st cs tmp y yv (CaBinPre L st cs res x y xv yv R) (mT.union mB) := by
    unfold CaUnaryPre; simp only [hne, ↓reduceIte]
    exact sep_iff.mpr ⟨mT, mB, rfl, mem_inter_empty_of_disj hdTB, hT, fun _ => hRyB, hB'⟩
  refine sep_iff.mpr ⟨mC, mT.union mB, ?_, ?_, hC, hU⟩
  · rw [← mem_union_assoc,
      mem_union_comm_of_disj (mem_inter_empty_of_disj fun k hc ht => hdTC k ht hc),
      mem_union_assoc]
  · exact mem_inter_empty_of_disj fun k hc htb => by
      rw [union_eq, mem_union_iff] at htb
      rcases htb with ht | hb
      · exact hdTC k ht hc
      · exact hdCB' k hc hb

theorem caBinPre_drop_y_to_unary_x {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {res x y : BitVec 64} {xv yv : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CaBinPre L st cs res x y xv yv R m) : CaUnaryPre L st cs res x xv R m := by
  unfold CaBinPre at hm
  obtain ⟨mRes, mR, rfl, hd, hRes, hRx, _, hR⟩ := sep_iff.mp hm
  unfold CaUnaryPre
  refine sep_iff.mpr ⟨mRes, mR, rfl, hd, ?_, hRx, hR⟩
  by_cases hx : res = x
  · subst hx; simp only [↓reduceIte] at hRes ⊢
    by_cases hy : res = y
    · subst hy; simp only [↓reduceIte] at hRes; exact hRes.2
    · simp only [hy, ↓reduceIte] at hRes; exact hRes
  · simp only [hx, ↓reduceIte] at hRes ⊢
    by_cases hy : res = y
    · subst hy; simp only [↓reduceIte] at hRes; exact caFullAt_to_caFullSlot hRes
    · simp only [hy, ↓reduceIte] at hRes; exact hRes

theorem caUnaryPre_with_slot_to_unary_temp {L : CaCtxLayout} {ctx tmp res x : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xv : CaElemRef} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot tmp ⋆ CaUnaryPre L st cs res x xv R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaUnaryPre L st cs tmp x xv (CaUnaryPre L st cs res x xv R)) m := by
  have hmB : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot tmp ⋆
      CaBinPre L st cs res x x xv xv R) m := by
    obtain ⟨mC, mRest, rfl, hd, hC, hRest⟩ := sep_iff.mp
      (by framecalc using hm :
        (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot tmp ⋆ CaUnaryPre L st cs res x xv R)) m)
    obtain ⟨mT, mU, rfl, hd2, hT, hU⟩ := sep_iff.mp hRest
    unfold CaUnaryPre at hU
    obtain ⟨mRes, mR, rfl, hd3, hRes, hRx, hR⟩ := sep_iff.mp hU
    have hB : CaBinPre L st cs res x x xv xv R (mRes.union mR) := by
      unfold CaBinPre
      refine sep_iff.mpr ⟨mRes, mR, rfl, hd3, ?_, hRx, hRx, hR⟩
      by_cases hx : res = x
      · subst hx; simp only [↓reduceIte] at hRes ⊢; exact ⟨trivial, hRes⟩
      · simp only [hx, ↓reduceIte] at hRes ⊢; exact hRes
    have h0 : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot tmp ⋆ CaBinPre L st cs res x x xv xv R))
        (mC.union (mT.union (mRes.union mR))) :=
      sep_iff.mpr ⟨mC, mT.union (mRes.union mR), rfl, hd, hC,
        sep_iff.mpr ⟨mT, mRes.union mR, rfl, hd2, hT, hB⟩⟩
    rw [sep_assoc]; exact h0
  have h1 := caBinPre_with_slot_to_unary_y hmB
  obtain ⟨mC, mU, rfl, hd, hC, hU⟩ := sep_iff.mp h1
  unfold CaUnaryPre at hU
  obtain ⟨mRes, mB, rfl, hd2, hRes, hRx, hB⟩ := sep_iff.mp hU
  exact sep_iff.mpr ⟨mC, mRes.union mB, rfl, hd, hC,
    sep_iff.mpr ⟨mRes, mB, rfl, hd2, hRes, hRx, caBinPre_drop_y_to_unary_x hB⟩⟩

theorem caUnaryPre_replace_x_with_temp {L : CaCtxLayout} {st : PoolState}
    {cs : CaCtxState} {res x tmp : BitVec 64} {xv tv : CaElemRef} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (CaFullAt st tmp tv ⋆ CaUnaryPre L st cs res x xv R) m) :
    CaUnaryPre L st cs res tmp tv (CaFullAt st tmp tv ⋆ R) m := by
  have hB := caUnaryPre_with_temp_to_binPre hm
  unfold CaBinPre at hB
  obtain ⟨mRes, mR, rfl, hd, hRes, _, hRt, hR⟩ := sep_iff.mp hB
  unfold CaUnaryPre
  refine sep_iff.mpr ⟨mRes, mR, rfl, hd, ?_, hRt, hR⟩
  by_cases hrt : res = tmp
  · subst hrt; simp only [↓reduceIte]
    by_cases hrx : res = x
    · subst hrx; simp only [↓reduceIte] at hRes; rw [← hRes.1]; exact hRes.2
    · simp only [hrx, ↓reduceIte] at hRes; exact hRes
  · simp only [hrt, ↓reduceIte]
    by_cases hrx : res = x
    · subst hrx; simp only [↓reduceIte, hrt] at hRes; exact caFullAt_to_caFullSlot hRes
    · simp only [hrx, hrt, ↓reduceIte] at hRes; exact hRes

theorem caCtxFullAt_retire_fullAtA {L : CaCtxLayout} {ctxPtr p : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullAt st p x ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  have hSl := sep_mono (P' := CaFullSlot p) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hm : (CaFullAt st p x ⋆ (CaCtxFullAt L ctxPtr st ar cs ⋆ R)) m)
  obtain ⟨ar1, har1, hExt1, hHdr⟩ := caCtxFullAt_retire_slot (m := m) har (by framecalc using hSl)
  unfold CaHdrSlot at hHdr
  obtain ⟨ar2, har2, hExt2, hRet⟩ := caCtxFullAt_retire_region (n := 144) har1 (by decide) hHdr
  exact ⟨ar2, har2, ArenaState.Extends.trans hExt1 hExt2, hRet⟩

theorem caCtxFullAt_retire_fullSlotA {L : CaCtxLayout} {ctxPtr p : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot p ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  obtain ⟨ar1, har1, hExt1, hHdr⟩ := caCtxFullAt_retire_slot har hm
  unfold CaHdrSlot at hHdr
  obtain ⟨ar2, har2, hExt2, hRet⟩ := caCtxFullAt_retire_region (n := 144) har1 (by decide) hHdr
  exact ⟨ar2, har2, ArenaState.Extends.trans hExt1 hExt2, hRet⟩

theorem caFieldCompatible_zero_right (cs : CaCtxState) (fi : Nat) :
    CaFieldCompatible cs fi 0 := Or.inr (Or.inr (Or.inl rfl))

theorem caFieldCompatible_refl (cs : CaCtxState) (fi : Nat) :
    CaFieldCompatible cs fi fi := Or.inl rfl

/-! ## 16–17 & 19. `ca_add_wp`, `ca_sub_wp`, `ca_sqr_wp` -/

theorem ca_add_wp (Γ : Env)
    (hAddsub : Γ.Has "ca_addsub" caAddsubFullSpec) :
    ∀ xs m Q X, caAddFullSpec xs m Q X → Func.wp Γ ca_add.body xs m Q X := by
  rintro ⟨ctx, res, x, y, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, yv, R, hst, har, hxwf, hywf, hm, hQ⟩
  dsimp only [Func.wp, ca_add, ca_add_body]
  refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, xv, yv, R, hst, har, hxwf, hywf, hm,
    fun rc st' ar' cs' xr m' hrc hStep => ?_⟩
  dsimp only; simp only [show ¬((0 : BitVec 64) ≠ 0#64) by decide, ↓reduceIte]
  refine ⟨fun h1 hxrwf hsc hden hsp hm' =>
    (hQ 1#64 st' ar' cs' xr m' (Or.inr rfl) hStep).1 rfl hxrwf hsc
      (fun hcomp zx zy hzx hzy _ => hden hcomp zx zy hzx hzy) hsp hm',
    fun h0 hm' => (hQ 0#64 st' ar' cs' xr m' (Or.inl rfl) hStep).2 rfl hm'⟩

theorem ca_sub_wp (Γ : Env)
    (hAddsub : Γ.Has "ca_addsub" caAddsubFullSpec) :
    ∀ xs m Q X, caSubFullSpec xs m Q X → Func.wp Γ ca_sub.body xs m Q X := by
  rintro ⟨ctx, res, x, y, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, yv, R, hst, har, hxwf, hywf, hm, hQ⟩
  dsimp only [Func.wp, ca_sub, ca_sub_body]
  refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, xv, yv, R, hst, har, hxwf, hywf, hm,
    fun rc st' ar' cs' xr m' hrc hStep => ?_⟩
  dsimp only; simp only [eq_true (show ((1 : BitVec 64) ≠ 0#64) by decide), ↓reduceIte]
  refine ⟨fun h1 hxrwf hsc hden hsp hm' =>
    (hQ 1#64 st' ar' cs' xr m' (Or.inr rfl) hStep).1 rfl hxrwf hsc
      (fun hcomp zx zy hzx hzy _ => hden hcomp zx zy hzx hzy) hsp hm',
    fun h0 hm' => (hQ 0#64 st' ar' cs' xr m' (Or.inl rfl) hStep).2 rfl hm'⟩

theorem ca_sqr_wp (Γ : Env)
    (hMul : Γ.Has "ca_mul" caMulFullSpec) :
    ∀ xs m Q X, caSqrFullSpec xs m Q X → Func.wp Γ ca_sqr.body xs m Q X := by
  rintro ⟨ctx, res, x, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, R, hst, har, hxwf, hm, hQ⟩
  dsimp only [Func.wp, ca_sqr, ca_sqr_body]
  have hmB : (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs res x x xv xv R) m := by
    obtain ⟨mC, mU, rfl, hd, hC, hU⟩ := sep_iff.mp hm
    unfold CaUnaryPre at hU
    obtain ⟨mRes, mR, rfl, hd2, hRes, hRx, hR⟩ := sep_iff.mp hU
    refine sep_iff.mpr ⟨mC, mRes.union mR, rfl, hd, hC,
      sep_iff.mpr ⟨mRes, mR, rfl, hd2, ?_, hRx, hRx, hR⟩⟩
    by_cases heq : res = x
    · subst heq; simp only [↓reduceIte] at hRes ⊢; exact ⟨trivial, hRes⟩
    · simp only [heq, ↓reduceIte] at hRes ⊢; exact hRes
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, xv, xv, R, hst, har, hxwf, hxwf, hmB,
    fun rc st' ar' cs' xr m' hrc hStep => ?_⟩
  dsimp only
  refine ⟨fun h1 hxrwf hsc hden hsp hm' =>
    (hQ 1#64 st' ar' cs' xr m' (Or.inr rfl) hStep).1 rfl hxrwf (fun hs => hsc hs hs)
      (fun z hz _ => (hden (caFieldCompatible_refl cs _)).1 z z hz hz) (fun h => hsp (Or.inl h))
      hm',
    fun h0 hm' => (hQ 0#64 st' ar' cs' xr m' (Or.inl rfl) hStep).2 rfl hm'⟩

/-! ## 23–26. `ca_add_si_wp`, `ca_sub_si_wp`, `ca_mul_si_wp`, `ca_div_si_wp` -/

theorem ca_add_si_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec) :
    ∀ xs m Q X, caAddSiFullSpec xs m Q X → Func.wp Γ ca_add_si.body xs m Q X := by
  rintro ⟨ctx, res, x, v, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, R, hst, har, hxwf, _, hm, hQ⟩
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m) (R := CaUnaryPre L st cs res x xv R)
    (by framecalc using hm)
  dsimp only [Func.wp, ca_add_si, ca_add_si_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, FA ⋆ CaUnaryPre L st cs res x xv R, har, by framecalc using hSpA, fun yv m1 hA => ?_⟩
  dsimp only
  rcases hA with ⟨rfl, hm1⟩ | ⟨_, hne0, _, har1, hExt1, hm1⟩
  · fbranch _h hbad
    · have hCtx1 := hReA ar (CaUnaryPre L st cs res x xv R) m1 (by framecalc using hm1)
      have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
        (by framecalc using hCtx1 : (CaUnaryPre L st cs res x xv R ⋆ _) m1)
      exact (hQ 0#64 st ar cs (.rat 0) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
        (by framecalc using hSl)
    · exact absurd rfl hbad
  · fbranch hbad _h; · exact absurd hbad hne0
    have hCtx1 := hReA _ (region yv 144 ⋆ CaUnaryPre L st cs res x xv R) m1 (by framecalc using hm1)
    have hYSl := sep_mono (P' := CaFullSlot yv)
      (fun _ h => caHdrSlot_to_caFullSlot (by unfold CaHdrSlot; exact h))
      (by framecalc using hCtx1 : (region yv 144 ⋆ _) m1)
    refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, _, cs, CaUnaryPre L st cs res x xv R, hst, har1, by framecalc using hYSl,
      fun rc1 st1 ar1 m2 hrc1 hPoly1 => ?_⟩
    dsimp only; refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h1; fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
      have hU1 := sep_mono (P' := CaUnaryPre L st1 cs res x xv R)
        (fun _ h => caUnaryPre_monoA hPoly1.2.1 (CaCtxState.Extends.refl cs) h)
        (by framecalc using hm2 : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
      have hBin := sep_mono
        (P' := CaBinPre L st1 cs res x yv xv (.rat (v.toInt : Rat))
          (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ R))
        (fun _ h => caUnaryPre_with_temp_to_binPre h)
        (by framecalc using hU1 :
          ((CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ CaUnaryPre L st1 cs res x xv R) ⋆ _) m2)
      have hwf1 : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm2 :
        (CaCtxFullAt L ctx st1 ar1 cs ⋆ _) m2)).1
      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st1, ar1, cs, xv, .rat (v.toInt : Rat),
        CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ R, hPoly1.1, hPoly1.2.2.1, hxwf, trivial,
        by framecalc using hBin, fun rc2 st2 ar2 cs2 xr m3 hrc2 hStep2 => ?_⟩
      dsimp only; refine ⟨fun h1' hxrwf hsc hden hsp hm3 => ?_, fun h0' hm3 => ?_⟩
      · subst h1'; wp_unfold
        have hY2 := sep_mono (P' := CaFullAt st2 yv (.rat (v.toInt : Rat)))
          (fun _ h => CaFullAt.mono hStep2.2.1 h)
          (by framecalc using hm3 : (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ _) m3)
        obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
          (by framecalc using hY2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaFullAt st2 yv (.rat (v.toInt : Rat)) ⋆ (CaFullAt st2 res xr ⋆ R)) m3)
        have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
          ⟨hStep2.1, PoolState.Extends.trans hPoly1.2.1 hStep2.2.1, har3,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2
              (ArenaState.Extends.trans hStep2.2.2.2.1 hExt3)),
            hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
        have hsc' : caFieldScale cs (caElemFieldIdx xv) = 1 →
            caFieldScale cs2 (caElemFieldIdx xr) = 1 := fun hs =>
          hsc hs (caFieldScale_zeroA hwf1)
        exact (hQ 1#64 st2 ar3 cs2 xr m3 (Or.inr rfl) hStepAll).1 rfl hxrwf hsc'
          (fun z hz _ => hden (caFieldCompatible_zero_right cs _) z _ hz rfl trivial)
          (fun h => hsp (Or.inl h)) (by framecalc using hm3')
      · subst h0'; wp_unfold
        have hY2 := sep_mono (P' := CaFullAt st2 yv (.rat (v.toInt : Rat)))
          (fun _ h => CaFullAt.mono hStep2.2.1 h)
          (by framecalc using hm3 : (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ _) m3)
        obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
          (by framecalc using hY2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaFullAt st2 yv (.rat (v.toInt : Rat)) ⋆ (CaFullSlot res ⋆ R)) m3)
        have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
          ⟨hStep2.1, PoolState.Extends.trans hPoly1.2.1 hStep2.2.1, har3,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2
              (ArenaState.Extends.trans hStep2.2.2.2.1 hExt3)),
            hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
        exact (hQ 0#64 st2 ar3 cs2 (.rat 0) m3 (Or.inl rfl) hStepAll).2 rfl
          (by framecalc using hm3')
    · subst h0; fbranch _h0 hbad0
      · obtain ⟨ar2, har2, hExt2, hm2'⟩ := caCtxFullAt_retire_fullSlotA hPoly1.2.2.1
          (by framecalc using hm2 : (CaCtxFullAt L ctx st1 ar1 cs ⋆ CaFullSlot yv ⋆ _) m2)
        have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
          (by framecalc using hm2' : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
        have hStep0 : CaStep st st1 ar ar2 cs cs :=
          ⟨hPoly1.1, hPoly1.2.1, har2,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2 hExt2),
            CaCtxState.Extends.refl cs, id, id⟩
        exact (hQ 0#64 st1 ar2 cs (.rat 0) m2 (Or.inl rfl) hStep0).2 rfl (by framecalc using hSl)
      · exact absurd rfl hbad0

theorem ca_sub_si_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec) :
    ∀ xs m Q X, caSubSiFullSpec xs m Q X → Func.wp Γ ca_sub_si.body xs m Q X := by
  rintro ⟨ctx, res, x, v, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, R, hst, har, hxwf, _, hm, hQ⟩
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m) (R := CaUnaryPre L st cs res x xv R)
    (by framecalc using hm)
  dsimp only [Func.wp, ca_sub_si, ca_sub_si_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, FA ⋆ CaUnaryPre L st cs res x xv R, har, by framecalc using hSpA, fun yv m1 hA => ?_⟩
  dsimp only
  rcases hA with ⟨rfl, hm1⟩ | ⟨_, hne0, _, har1, hExt1, hm1⟩
  · fbranch _h hbad
    · have hCtx1 := hReA ar (CaUnaryPre L st cs res x xv R) m1 (by framecalc using hm1)
      have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
        (by framecalc using hCtx1 : (CaUnaryPre L st cs res x xv R ⋆ _) m1)
      exact (hQ 0#64 st ar cs (.rat 0) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
        (by framecalc using hSl)
    · exact absurd rfl hbad
  · fbranch hbad _h; · exact absurd hbad hne0
    have hCtx1 := hReA _ (region yv 144 ⋆ CaUnaryPre L st cs res x xv R) m1 (by framecalc using hm1)
    have hYSl := sep_mono (P' := CaFullSlot yv)
      (fun _ h => caHdrSlot_to_caFullSlot (by unfold CaHdrSlot; exact h))
      (by framecalc using hCtx1 : (region yv 144 ⋆ _) m1)
    refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, _, cs, CaUnaryPre L st cs res x xv R, hst, har1, by framecalc using hYSl,
      fun rc1 st1 ar1 m2 hrc1 hPoly1 => ?_⟩
    dsimp only; refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h1; fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
      have hU1 := sep_mono (P' := CaUnaryPre L st1 cs res x xv R)
        (fun _ h => caUnaryPre_monoA hPoly1.2.1 (CaCtxState.Extends.refl cs) h)
        (by framecalc using hm2 : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
      have hBin := sep_mono
        (P' := CaBinPre L st1 cs res x yv xv (.rat (v.toInt : Rat))
          (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ R))
        (fun _ h => caUnaryPre_with_temp_to_binPre h)
        (by framecalc using hU1 :
          ((CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ CaUnaryPre L st1 cs res x xv R) ⋆ _) m2)
      have hwf1 : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm2 :
        (CaCtxFullAt L ctx st1 ar1 cs ⋆ _) m2)).1
      refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st1, ar1, cs, xv, .rat (v.toInt : Rat),
        CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ R, hPoly1.1, hPoly1.2.2.1, hxwf, trivial,
        by framecalc using hBin, fun rc2 st2 ar2 cs2 xr m3 hrc2 hStep2 => ?_⟩
      dsimp only; refine ⟨fun h1' hxrwf hsc hden hsp hm3 => ?_, fun h0' hm3 => ?_⟩
      · subst h1'; wp_unfold
        have hY2 := sep_mono (P' := CaFullAt st2 yv (.rat (v.toInt : Rat)))
          (fun _ h => CaFullAt.mono hStep2.2.1 h)
          (by framecalc using hm3 : (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ _) m3)
        obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
          (by framecalc using hY2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaFullAt st2 yv (.rat (v.toInt : Rat)) ⋆ (CaFullAt st2 res xr ⋆ R)) m3)
        have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
          ⟨hStep2.1, PoolState.Extends.trans hPoly1.2.1 hStep2.2.1, har3,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2
              (ArenaState.Extends.trans hStep2.2.2.2.1 hExt3)),
            hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
        exact (hQ 1#64 st2 ar3 cs2 xr m3 (Or.inr rfl) hStepAll).1 rfl hxrwf
          (fun hs => hsc hs (caFieldScale_zeroA hwf1))
          (fun z hz _ => hden (caFieldCompatible_zero_right cs _) z _ hz rfl trivial)
          (fun h => hsp (Or.inl h)) (by framecalc using hm3')
      · subst h0'; wp_unfold
        have hY2 := sep_mono (P' := CaFullAt st2 yv (.rat (v.toInt : Rat)))
          (fun _ h => CaFullAt.mono hStep2.2.1 h)
          (by framecalc using hm3 : (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ _) m3)
        obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
          (by framecalc using hY2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaFullAt st2 yv (.rat (v.toInt : Rat)) ⋆ (CaFullSlot res ⋆ R)) m3)
        have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
          ⟨hStep2.1, PoolState.Extends.trans hPoly1.2.1 hStep2.2.1, har3,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2
              (ArenaState.Extends.trans hStep2.2.2.2.1 hExt3)),
            hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
        exact (hQ 0#64 st2 ar3 cs2 (.rat 0) m3 (Or.inl rfl) hStepAll).2 rfl
          (by framecalc using hm3')
    · subst h0; fbranch _h0 hbad0
      · obtain ⟨ar2, har2, hExt2, hm2'⟩ := caCtxFullAt_retire_fullSlotA hPoly1.2.2.1
          (by framecalc using hm2 : (CaCtxFullAt L ctx st1 ar1 cs ⋆ CaFullSlot yv ⋆ _) m2)
        have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
          (by framecalc using hm2' : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
        have hStep0 : CaStep st st1 ar ar2 cs cs :=
          ⟨hPoly1.1, hPoly1.2.1, har2,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2 hExt2),
            CaCtxState.Extends.refl cs, id, id⟩
        exact (hQ 0#64 st1 ar2 cs (.rat 0) m2 (Or.inl rfl) hStep0).2 rfl (by framecalc using hSl)
      · exact absurd rfl hbad0

theorem ca_mul_si_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec) :
    ∀ xs m Q X, caMulSiFullSpec xs m Q X → Func.wp Γ ca_mul_si.body xs m Q X := by
  rintro ⟨ctx, res, x, v, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, R, hst, har, hxwf, _, hm, hQ⟩
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m) (R := CaUnaryPre L st cs res x xv R)
    (by framecalc using hm)
  dsimp only [Func.wp, ca_mul_si, ca_mul_si_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, FA ⋆ CaUnaryPre L st cs res x xv R, har, by framecalc using hSpA, fun yv m1 hA => ?_⟩
  dsimp only
  rcases hA with ⟨rfl, hm1⟩ | ⟨_, hne0, _, har1, hExt1, hm1⟩
  · fbranch _h hbad
    · have hCtx1 := hReA ar (CaUnaryPre L st cs res x xv R) m1 (by framecalc using hm1)
      have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
        (by framecalc using hCtx1 : (CaUnaryPre L st cs res x xv R ⋆ _) m1)
      exact (hQ 0#64 st ar cs (.rat 0) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
        (by framecalc using hSl)
    · exact absurd rfl hbad
  · fbranch hbad _h; · exact absurd hbad hne0
    have hCtx1 := hReA _ (region yv 144 ⋆ CaUnaryPre L st cs res x xv R) m1 (by framecalc using hm1)
    have hYSl := sep_mono (P' := CaFullSlot yv)
      (fun _ h => caHdrSlot_to_caFullSlot (by unfold CaHdrSlot; exact h))
      (by framecalc using hCtx1 : (region yv 144 ⋆ _) m1)
    refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, _, cs, CaUnaryPre L st cs res x xv R, hst, har1, by framecalc using hYSl,
      fun rc1 st1 ar1 m2 hrc1 hPoly1 => ?_⟩
    dsimp only; refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h1; fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
      have hU1 := sep_mono (P' := CaUnaryPre L st1 cs res x xv R)
        (fun _ h => caUnaryPre_monoA hPoly1.2.1 (CaCtxState.Extends.refl cs) h)
        (by framecalc using hm2 : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
      have hBin := sep_mono
        (P' := CaBinPre L st1 cs res x yv xv (.rat (v.toInt : Rat))
          (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ R))
        (fun _ h => caUnaryPre_with_temp_to_binPre h)
        (by framecalc using hU1 :
          ((CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ CaUnaryPre L st1 cs res x xv R) ⋆ _) m2)
      have hwf1 : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm2 :
        (CaCtxFullAt L ctx st1 ar1 cs ⋆ _) m2)).1
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st1, ar1, cs, xv, .rat (v.toInt : Rat),
        CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ R, hPoly1.1, hPoly1.2.2.1, hxwf, trivial,
        by framecalc using hBin, fun rc2 st2 ar2 cs2 xr m3 hrc2 hStep2 => ?_⟩
      dsimp only; refine ⟨fun h1' hxrwf hsc hden hsp hm3 => ?_, fun h0' hm3 => ?_⟩
      · subst h1'; wp_unfold
        have hY2 := sep_mono (P' := CaFullAt st2 yv (.rat (v.toInt : Rat)))
          (fun _ h => CaFullAt.mono hStep2.2.1 h)
          (by framecalc using hm3 : (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ _) m3)
        obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
          (by framecalc using hY2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaFullAt st2 yv (.rat (v.toInt : Rat)) ⋆ (CaFullAt st2 res xr ⋆ R)) m3)
        have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
          ⟨hStep2.1, PoolState.Extends.trans hPoly1.2.1 hStep2.2.1, har3,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2
              (ArenaState.Extends.trans hStep2.2.2.2.1 hExt3)),
            hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
        exact (hQ 1#64 st2 ar3 cs2 xr m3 (Or.inr rfl) hStepAll).1 rfl hxrwf
          (fun hs => hsc hs (caFieldScale_zeroA hwf1))
          (fun z hz _ => (hden (caFieldCompatible_zero_right cs _)).1 z _ hz rfl)
          (fun h => hsp (Or.inl h)) (by framecalc using hm3')
      · subst h0'; wp_unfold
        have hY2 := sep_mono (P' := CaFullAt st2 yv (.rat (v.toInt : Rat)))
          (fun _ h => CaFullAt.mono hStep2.2.1 h)
          (by framecalc using hm3 : (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ _) m3)
        obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
          (by framecalc using hY2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaFullAt st2 yv (.rat (v.toInt : Rat)) ⋆ (CaFullSlot res ⋆ R)) m3)
        have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
          ⟨hStep2.1, PoolState.Extends.trans hPoly1.2.1 hStep2.2.1, har3,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2
              (ArenaState.Extends.trans hStep2.2.2.2.1 hExt3)),
            hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
        exact (hQ 0#64 st2 ar3 cs2 (.rat 0) m3 (Or.inl rfl) hStepAll).2 rfl
          (by framecalc using hm3')
    · subst h0; fbranch _h0 hbad0
      · obtain ⟨ar2, har2, hExt2, hm2'⟩ := caCtxFullAt_retire_fullSlotA hPoly1.2.2.1
          (by framecalc using hm2 : (CaCtxFullAt L ctx st1 ar1 cs ⋆ CaFullSlot yv ⋆ _) m2)
        have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
          (by framecalc using hm2' : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
        have hStep0 : CaStep st st1 ar ar2 cs cs :=
          ⟨hPoly1.1, hPoly1.2.1, har2,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2 hExt2),
            CaCtxState.Extends.refl cs, id, id⟩
        exact (hQ 0#64 st1 ar2 cs (.rat 0) m2 (Or.inl rfl) hStep0).2 rfl (by framecalc using hSl)
      · exact absurd rfl hbad0

theorem ca_div_si_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec) :
    ∀ xs m Q X, caDivSiFullSpec xs m Q X → Func.wp Γ ca_div_si.body xs m Q X := by
  rintro ⟨ctx, res, x, v, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, R, hst, har, hxwf, hvNe, hm, hQ⟩
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m) (R := CaUnaryPre L st cs res x xv R)
    (by framecalc using hm)
  dsimp only [Func.wp, ca_div_si, ca_div_si_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, FA ⋆ CaUnaryPre L st cs res x xv R, har, by framecalc using hSpA, fun yv m1 hA => ?_⟩
  dsimp only
  rcases hA with ⟨rfl, hm1⟩ | ⟨_, hne0, _, har1, hExt1, hm1⟩
  · fbranch _h hbad
    · have hCtx1 := hReA ar (CaUnaryPre L st cs res x xv R) m1 (by framecalc using hm1)
      have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
        (by framecalc using hCtx1 : (CaUnaryPre L st cs res x xv R ⋆ _) m1)
      exact (hQ 0#64 st ar cs (.rat 0) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
        (by framecalc using hSl)
    · exact absurd rfl hbad
  · fbranch hbad _h; · exact absurd hbad hne0
    have hCtx1 := hReA _ (region yv 144 ⋆ CaUnaryPre L st cs res x xv R) m1 (by framecalc using hm1)
    have hYSl := sep_mono (P' := CaFullSlot yv)
      (fun _ h => caHdrSlot_to_caFullSlot (by unfold CaHdrSlot; exact h))
      (by framecalc using hCtx1 : (region yv 144 ⋆ _) m1)
    refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, _, cs, CaUnaryPre L st cs res x xv R, hst, har1, by framecalc using hYSl,
      fun rc1 st1 ar1 m2 hrc1 hPoly1 => ?_⟩
    dsimp only; refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h1; fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
      have hU1 := sep_mono (P' := CaUnaryPre L st1 cs res x xv R)
        (fun _ h => caUnaryPre_monoA hPoly1.2.1 (CaCtxState.Extends.refl cs) h)
        (by framecalc using hm2 : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
      have hBin := sep_mono
        (P' := CaBinPre L st1 cs res x yv xv (.rat (v.toInt : Rat))
          (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ R))
        (fun _ h => caUnaryPre_with_temp_to_binPre h)
        (by framecalc using hU1 :
          ((CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ CaUnaryPre L st1 cs res x xv R) ⋆ _) m2)
      have hwf1 : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm2 :
        (CaCtxFullAt L ctx st1 ar1 cs ⋆ _) m2)).1
      refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st1, ar1, cs, xv, .rat (v.toInt : Rat),
        CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ R, hPoly1.1, hPoly1.2.2.1, hxwf, trivial,
        by framecalc using hBin, fun rc2 st2 ar2 cs2 xr m3 hrc2 hStep2 => ?_⟩
      dsimp only; refine ⟨fun h1' hxrwf hsc hden hsp hm3 => ?_, fun h0' hm3 => ?_⟩
      · subst h1'; wp_unfold
        have hY2 := sep_mono (P' := CaFullAt st2 yv (.rat (v.toInt : Rat)))
          (fun _ h => CaFullAt.mono hStep2.2.1 h)
          (by framecalc using hm3 : (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ _) m3)
        obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
          (by framecalc using hY2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaFullAt st2 yv (.rat (v.toInt : Rat)) ⋆ (CaFullAt st2 res xr ⋆ R)) m3)
        have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
          ⟨hStep2.1, PoolState.Extends.trans hPoly1.2.1 hStep2.2.1, har3,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2
              (ArenaState.Extends.trans hStep2.2.2.2.1 hExt3)),
            hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
        have hvQne : (v.toInt : Rat) ≠ 0 := fun h0 => hvNe (by exact_mod_cast h0)
        exact (hQ 1#64 st2 ar3 cs2 xr m3 (Or.inr rfl) hStepAll).1 rfl hxrwf
          (fun hs => hsc hs (caFieldScale_zeroA hwf1))
          (fun z hz _ =>
            (hden (caFieldCompatible_zero_right cs _) (caFieldScale_zeroA hwf1)).1 z _ hz rfl hvQne)
          (fun h => hsp (Or.inl h)) (by framecalc using hm3')
      · subst h0'; wp_unfold
        have hY2 := sep_mono (P' := CaFullAt st2 yv (.rat (v.toInt : Rat)))
          (fun _ h => CaFullAt.mono hStep2.2.1 h)
          (by framecalc using hm3 : (CaFullAt st1 yv (.rat (v.toInt : Rat)) ⋆ _) m3)
        obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
          (by framecalc using hY2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaFullAt st2 yv (.rat (v.toInt : Rat)) ⋆ (CaFullSlot res ⋆ R)) m3)
        have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
          ⟨hStep2.1, PoolState.Extends.trans hPoly1.2.1 hStep2.2.1, har3,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2
              (ArenaState.Extends.trans hStep2.2.2.2.1 hExt3)),
            hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
        exact (hQ 0#64 st2 ar3 cs2 (.rat 0) m3 (Or.inl rfl) hStepAll).2 rfl
          (by framecalc using hm3')
    · subst h0; fbranch _h0 hbad0
      · obtain ⟨ar2, har2, hExt2, hm2'⟩ := caCtxFullAt_retire_fullSlotA hPoly1.2.2.1
          (by framecalc using hm2 : (CaCtxFullAt L ctx st1 ar1 cs ⋆ CaFullSlot yv ⋆ _) m2)
        have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
          (by framecalc using hm2' : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
        have hStep0 : CaStep st st1 ar ar2 cs cs :=
          ⟨hPoly1.1, hPoly1.2.1, har2,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hPoly1.2.2.2 hExt2),
            CaCtxState.Extends.refl cs, id, id⟩
        exact (hQ 0#64 st1 ar2 cs (.rat 0) m2 (Or.inl rfl) hStep0).2 rfl (by framecalc using hSl)
      · exact absurd rfl hbad0

/-! ## 22 & 28. `ca_div_wp` & `ca_pow_si_wp` -/

theorem ca_div_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInv : Γ.Has "ca_inv" caInvFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec) :
    ∀ xs m Q X, caDivFullSpec xs m Q X → Func.wp Γ ca_div.body xs m Q X := by
  rintro ⟨ctx, res, x, y, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, yv, R, hst, har, hxwf, hywf, hm, hQ⟩
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m)
    (R := CaBinPre L st cs res x y xv yv R) (by framecalc using hm)
  dsimp only [Func.wp, ca_div, ca_div_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, FA ⋆ CaBinPre L st cs res x y xv yv R, har, by framecalc using hSpA,
    fun yinv m1 hA => ?_⟩
  dsimp only
  rcases hA with ⟨rfl, hm1⟩ | ⟨_, hne0, _, har1, hExt1, hm1⟩
  · fbranch _h hbad
    · have hCtx1 := hReA ar (CaBinPre L st cs res x y xv yv R) m1 (by framecalc using hm1)
      have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caBinPre_to_slot h)
        (by framecalc using hCtx1 : (CaBinPre L st cs res x y xv yv R ⋆ _) m1)
      exact (hQ 0#64 st ar cs (.rat 0) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
        (by framecalc using hSl)
    · exact absurd rfl hbad
  · fbranch hbad _h; · exact absurd hbad hne0
    have hCtx1 := hReA (ar.bump 144) (region yinv 144 ⋆ CaBinPre L st cs res x y xv yv R) m1
      (by framecalc using hm1)
    have hYSl := sep_mono (P' := CaFullSlot yinv)
      (fun _ h => caHdrSlot_to_caFullSlot (by unfold CaHdrSlot; exact h))
      (by framecalc using hCtx1 : (region yinv 144 ⋆ _) m1)
    have hPreInv := caBinPre_with_slot_to_unary_y (m := m1) (by framecalc using hYSl)
    refine wp_call_spec hInv ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar.bump 144, cs, yv, CaBinPre L st cs res x y xv yv R, hst, har1, hywf,
      hPreInv, fun rc1 st1 ar1 cs1 yi m2 hrc1 hStep1 => ?_⟩
    dsimp only; refine ⟨fun h1 hyiwf hyisc hyi0f hyirat hyisem hyisp hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h1; fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
      have hB1 := sep_mono (P' := CaBinPre L st1 cs1 res x y xv yv R)
        (fun _ h => caBinPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
        (by framecalc using hm2 : (CaBinPre L st cs res x y xv yv R ⋆ _) m2)
      have hUx1 := sep_mono (P' := CaUnaryPre L st1 cs1 res x xv R)
        (fun _ h => caBinPre_drop_y_to_unary_x h) hB1
      have hPreMul := sep_mono
        (P' := CaBinPre L st1 cs1 res x yinv xv yi (CaFullAt st1 yinv yi ⋆ R))
        (fun _ h => caUnaryPre_with_temp_to_binPre h)
        (by framecalc using hUx1 :
          ((CaFullAt st1 yinv yi ⋆ CaUnaryPre L st1 cs1 res x xv R) ⋆ _) m2)
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st1, ar1, cs1, xv, yi, CaFullAt st1 yinv yi ⋆ R, hStep1.1, hStep1.2.2.1,
        caElemWf_mono_ctx hStep1.2.2.2.2.1 hxwf, hyiwf, by framecalc using hPreMul,
        fun rc2 st2 ar2 cs2 xr m3 hrc2 hStep2 => ?_⟩
      dsimp only; refine ⟨fun h1' hxrwf hsc hden hspM hm3 => ?_, fun h0' hm3 => ?_⟩
      · subst h1'; wp_unfold
        have hYi2 := sep_mono (P' := CaFullAt st2 yinv yi) (fun _ h => CaFullAt.mono hStep2.2.1 h)
          (by framecalc using hm3 : (CaFullAt st1 yinv yi ⋆ _) m3)
        obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
          (by framecalc using hYi2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaFullAt st2 yinv yi ⋆ (CaFullAt st2 res xr ⋆ R)) m3)
        have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
          CaStep.trans ⟨hStep1.1, hStep1.2.1, hStep1.2.2.1,
            ArenaState.Extends.trans hExt1 hStep1.2.2.2.1,
            hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩
            ⟨hStep2.1, hStep2.2.1, har3, ArenaState.Extends.trans hStep2.2.2.2.1 hExt3,
              hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
        have hwf0 := (caCtxFullAt_unpack (by framecalc using hm :
          (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
        have hsc' : caFieldScale cs (caElemFieldIdx xv) = 1 →
            caFieldScale cs (caElemFieldIdx yv) = 1 → caFieldScale cs2 (caElemFieldIdx xr) = 1 :=
          fun hsx hsy =>
            hsc (by rw [caFieldScale_mono hwf0 hStep1.2.2.2.2.1 hxwf]; exact hsx) (hyisc hsy)
        have hden' : CaFieldCompatible cs (caElemFieldIdx xv) (caElemFieldIdx yv) →
            caFieldScale cs (caElemFieldIdx yv) = 1 →
            (∀ zx : CComplex, ∀ q : Rat, caDen cs.toRef xv = some zx → yv = .rat q → q ≠ 0 →
              caDen cs2.toRef xr = some (caComplexDiv zx (CReal.ofRat q, 0))) ∧
            (∀ zx zy, caDen cs.toRef xv = some zx → caDen cs.toRef yv = some zy → zy ≠ (0, 0) →
              caDen cs2.toRef xr = some (caComplexDiv zx zy) ∨ ∃ tag, xr = .special tag) ∧
            (∀ zx, caDen cs.toRef xv = some zx → zx ≠ (0, 0) →
              caDen cs.toRef yv = some (0, 0) → caDen cs2.toRef xr = none) := by
          intro hcomp hsy1
          have hcomp1 : CaFieldCompatible cs1 (caElemFieldIdx xv) (caElemFieldIdx yi) := by
            rcases hcomp with hEq | hx0 | hy0 | ⟨hsx, hsy⟩
            · have hsx1 : caFieldScale cs1 (caElemFieldIdx xv) = 1 := by
                rw [caFieldScale_mono hwf0 hStep1.2.2.2.2.1 hxwf, hEq]; exact hsy1
              exact Or.inr (Or.inr (Or.inr ⟨hsx1, hyisc hsy1⟩))
            · exact Or.inr (Or.inl hx0)
            · exact Or.inr (Or.inr (Or.inl (hyi0f hy0)))
            · have hsx1 : caFieldScale cs1 (caElemFieldIdx xv) = 1 := by
                rw [caFieldScale_mono hwf0 hStep1.2.2.2.2.1 hxwf]; exact hsx
              exact Or.inr (Or.inr (Or.inr ⟨hsx1, hyisc hsy⟩))
          refine ⟨fun zx q hzx hyq hqne => ?_, fun zx zy hzx hzy hzyNe => ?_,
            fun zx hzx hzxNe hyz0 => ?_⟩
          · have hyieq : yi = .rat (1 / q) := hyirat q hyq hqne
            have hyiden : caDen cs1.toRef yi = some (caComplexInv (CReal.ofRat q, 0)) := by
              rw [hyieq]; simp only [caDen, caComplexInv]
              have hqR : CReal.ofRat q ≠ 0 := fun h0 =>
                hqne (CReal.ofRat_inj.mp (by simpa only [CReal.ofRat_zero] using h0))
              have h1 : CReal.ofRat q * CReal.ofRat q + 0 * 0 = CReal.ofRat q * CReal.ofRat q := by
                grind
              rw [h1]
              apply congrArg some; apply Prod.ext
              · rw [Rat.div_def, CReal.ofRat_mul, CReal.ofRat_one, CReal.ofRat_inv]
                have h2 : (CReal.ofRat q * CReal.ofRat q)⁻¹ =
                    (CReal.ofRat q)⁻¹ * (CReal.ofRat q)⁻¹ := by
                  have hne2 : CReal.ofRat q * CReal.ofRat q ≠ 0 := fun h0 =>
                    (CReal.mul_eq_zero_iff.mp h0).elim hqR hqR
                  have hmul := CReal.mul_inv_cancel hne2
                  have hmul2 : (CReal.ofRat q * CReal.ofRat q) *
                      ((CReal.ofRat q)⁻¹ * (CReal.ofRat q)⁻¹) = 1 := by
                    calc (CReal.ofRat q * CReal.ofRat q) *
                            ((CReal.ofRat q)⁻¹ * (CReal.ofRat q)⁻¹)
                        = (CReal.ofRat q * (CReal.ofRat q)⁻¹) *
                            (CReal.ofRat q * (CReal.ofRat q)⁻¹) := by grind
                      _ = 1 * 1 := by rw [CReal.mul_inv_cancel hqR]
                      _ = 1 := by grind
                  have := congrArg (fun a => ((CReal.ofRat q * CReal.ofRat q)⁻¹) * a) hmul2
                  rw [← CReal.mul_assoc, CReal.mul_comm _ (CReal.ofRat q * CReal.ofRat q),
                    CReal.mul_inv_cancel hne2, CReal.one_mul, CReal.mul_one] at this
                  exact this.symm
                rw [h2, ← CReal.mul_assoc, CReal.mul_inv_cancel hqR]
              · grind
            exact (hden hcomp1).1 zx (caComplexInv (CReal.ofRat q, 0))
              (caDen_mono_ctx hwf0 hStep1.2.2.2.2.1 hzx) hyiden
          · rcases (hyisem hsy1).1 zy hzy hzyNe with hok | hsp
            · exact Or.inl ((hden hcomp1).1 zx (caComplexInv zy)
                (caDen_mono_ctx hwf0 hStep1.2.2.2.2.1 hzx) hok)
            · exact Or.inr (hspM (Or.inr ⟨3, hsp⟩))
          · exact (hden hcomp1).2 zx (caDen_mono_ctx hwf0 hStep1.2.2.2.2.1 hzx)
              (Or.inl ⟨hzxNe, (hyisem hsy1).2 hyz0⟩)
        exact (hQ 1#64 st2 ar3 cs2 xr m3 (Or.inr rfl) hStepAll).1 rfl hxrwf hsc' hden'
          (fun h => hspM (h.elim Or.inl fun hy => Or.inr (hyisp hy)))
          (by framecalc using hm3')
      · subst h0'; wp_unfold
        have hYi2 := sep_mono (P' := CaFullAt st2 yinv yi) (fun _ h => CaFullAt.mono hStep2.2.1 h)
          (by framecalc using hm3 : (CaFullAt st1 yinv yi ⋆ _) m3)
        obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
          (by framecalc using hYi2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaFullAt st2 yinv yi ⋆ (CaFullSlot res ⋆ R)) m3)
        have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
          CaStep.trans ⟨hStep1.1, hStep1.2.1, hStep1.2.2.1,
            ArenaState.Extends.trans hExt1 hStep1.2.2.2.1,
            hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩
            ⟨hStep2.1, hStep2.2.1, har3, ArenaState.Extends.trans hStep2.2.2.2.1 hExt3,
              hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
        exact (hQ 0#64 st2 ar3 cs2 (.rat 0) m3 (Or.inl rfl) hStepAll).2 rfl
          (by framecalc using hm3')
    · subst h0; fbranch _h0 hbad0
      · obtain ⟨ar2, har2, hExt2, hm2'⟩ := caCtxFullAt_retire_fullSlotA hStep1.2.2.1
          (by framecalc using hm2 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullSlot yinv ⋆ _) m2)
        have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caBinPre_to_slot h)
          (by framecalc using hm2' : (CaBinPre L st cs res x y xv yv R ⋆ _) m2)
        have hStep0 : CaStep st st1 ar ar2 cs cs1 :=
          ⟨hStep1.1, hStep1.2.1, har2,
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hStep1.2.2.2.1 hExt2),
            hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩
        exact (hQ 0#64 st1 ar2 cs1 (.rat 0) m2 (Or.inl rfl) hStep0).2 rfl (by framecalc using hSl)
      · exact absurd rfl hbad0

end

/-! ## Private Math & Heap Helpers for `ca_neg`, `ca_pow_ui`, `ca_pow_si` -/

private theorem bigRat_ofRat_neg_num_den (q : Rat) :
    (BigRat.ofRat (-q)).num = -(BigRat.ofRat q).num ∧
    (BigRat.ofRat (-q)).den = (BigRat.ofRat q).den := by
  cases q; exact ⟨rfl, rfl⟩

private theorem rat_intCast_inj {a b : Int} (h : (a : Rat) = (b : Rat)) : a = b := by
  have := congrArg Rat.num h; simpa using this

private theorem qPolyNormalise_idem (p : FmpqPoly) :
    qPolyNormalise (qPolyNormalise p) = qPolyNormalise p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    simp only [qPolyNormalise]
    cases h : qPolyNormalise rest with
    | nil =>
      by_cases ha : a = 0
      · simp [ha, qPolyNormalise]
      · simp [ha, qPolyNormalise]
    | cons b bs =>
      rw [h] at ih
      unfold qPolyNormalise; rw [ih]

private theorem qPolyIsNormal_qPolyNeg (p : FmpqPoly) : qPolyIsNormal (qPolyNeg p) := by
  unfold qPolyIsNormal qPolyNeg; exact (qPolyNormalise_idem _).symm

private theorem evalQPolyC_normalise (p : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyNormalise p) z = evalQPolyC p z := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    simp only [qPolyNormalise]
    cases h : qPolyNormalise rest with
    | nil =>
      rw [h] at ih
      by_cases ha : a = 0
      · subst ha; simp only [↓reduceIte, evalQPolyC, CReal.ofRat_zero, ← ih]
        rcases z with ⟨zx, zy⟩; simp only [CComplex.cAdd, CComplex.cMul]; apply Prod.ext <;> grind
      · simp only [ha, ↓reduceIte, evalQPolyC, ← ih]
    | cons b bs =>
      rw [h] at ih; simp only [evalQPolyC, ← ih]

private theorem evalQPolyC_neg (p : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyNeg p) z = caCNeg (evalQPolyC p z) := by
  unfold qPolyNeg; rw [evalQPolyC_normalise]
  induction p with
  | nil => simp only [List.map_nil, evalQPolyC, caCNeg]; apply Prod.ext <;> grind
  | cons a rest ih =>
    simp only [List.map_cons, evalQPolyC, ih, caCNeg, CReal.ofRat_neg, CComplex.cAdd, CComplex.cMul]
    rcases z with ⟨zx, zy⟩; rcases evalQPolyC rest (zx, zy) with ⟨rx, ry⟩
    apply Prod.ext <;> grind

private theorem caComplexDiv_cNeg_left (a b : CComplex) :
    caComplexDiv (caCNeg a) b = caCNeg (caComplexDiv a b) := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩
  simp only [caComplexDiv, caComplexInv, caCNeg, CComplex.cMul]
  apply Prod.ext <;> grind

theorem ca_mpolyAt_to_slot {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {m : Mem 64} (hnv : P.nvars < 2 ^ 64) (hm : FmpzMpolyAt st p P m) : FmpzMpolySlot p m := by
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, hCan, _, hlen, halloc, het, _, hmem⟩ := hm
  have hencLen : (mpolyEncodeExps P.terms).length = P.terms.length * P.nvars := by
    have hgo : ∀ ts : List MpolyTerm, (∀ t ∈ ts, t.exp.length = P.nvars) →
        (mpolyEncodeExps ts).length = ts.length * P.nvars := by
      intro ts hts; induction ts with
      | nil => simp [mpolyEncodeExps]
      | cons t rest ih =>
        have hstep : mpolyEncodeExps (t :: rest) =
            t.exp.map (BitVec.ofNat 32) ++ mpolyEncodeExps rest := rfl
        rw [hstep, List.length_append, List.length_map,
          hts t (List.mem_cons_self ..), ih (fun x hx => hts x (List.mem_cons_of_mem _ hx)),
          List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact hgo P.terms (fun t ht => (hCan.1 t ht).2)
  have hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv]
  refine ⟨hs.length + cTail.length, cPtr, ePtr, BitVec.ofNat 64 P.nvars, P.terms.length,
    hs ++ cTail, mpolyEncodeExps P.terms ++ eTail, by simp [hlen], by simp, halloc, ?_, hmem⟩
  rw [List.length_append, hencLen, het, hnvNat, ← hlen, Nat.add_mul]

private def kronMaxExp (ts : List MpolyTerm) : Nat :=
  ts.foldl (fun m t => t.exp.foldl Nat.max m) 0

private def kronWeight (d : Nat) : List Nat → Nat
  | [] => 0
  | e :: es => e + d * kronWeight d es

private theorem kronMaxExp_le_foldl (acc : Nat) (ts : List MpolyTerm) :
    acc ≤ ts.foldl (fun m t => t.exp.foldl Nat.max m) acc ∧
    ∀ t ∈ ts, ∀ e ∈ t.exp, e ≤ ts.foldl (fun m t => t.exp.foldl Nat.max m) acc := by
  have hL : ∀ (a : Nat) (es : List Nat), a ≤ es.foldl Nat.max a ∧
      ∀ e ∈ es, e ≤ es.foldl Nat.max a := by
    intro a es; induction es generalizing a with
    | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
    | cons x xs ih =>
      obtain ⟨h1, h2⟩ := ih (Nat.max a x)
      refine ⟨Nat.le_trans (Nat.le_max_left a x) h1, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right a e) h1
      · exact h2 e hmem
  induction ts generalizing acc with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons t rest ih =>
    obtain ⟨h1, h2⟩ := ih (t.exp.foldl Nat.max acc)
    obtain ⟨ha, hb⟩ := hL acc t.exp
    refine ⟨Nat.le_trans ha h1, fun t' ht' e he => ?_⟩
    rcases List.mem_cons.mp ht' with rfl | hmem
    · exact Nat.le_trans (hb e he) h1
    · exact h2 t' hmem e he

private theorem kronWeight_inj {d : Nat} {l1 l2 : List Nat}
    (hlen : l1.length = l2.length) (h1 : ∀ e ∈ l1, e < d) (h2 : ∀ e ∈ l2, e < d)
    (heq : kronWeight d l1 = kronWeight d l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [kronWeight] at heq
      have ha : a < d := h1 a (List.mem_cons_self ..)
      have hb : b < d := h2 b (List.mem_cons_self ..)
      have hab : a = b := by
        have hmod := congrArg (· % d) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
        exact hmod
      subst hab
      have hw : kronWeight d as = kronWeight d bs := by
        have hmul : d * kronWeight d as = d * kronWeight d bs := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      have hrest := ih (by simp at hlen; omega)
        (fun e he => h1 e (List.mem_cons_of_mem _ he))
        (fun e he => h2 e (List.mem_cons_of_mem _ he)) hw
      rw [hrest]

private theorem rat_natCast_mul (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  grind

private theorem rat_intCast_add (a b : Int) : ((a + b : Int) : Rat) = (a : Rat) + (b : Rat) := by
  grind

private theorem rat_intCast_mul (a b : Int) : ((a * b : Int) : Rat) = (a : Rat) * (b : Rat) := by
  grind

private theorem caComplexPow_ofNat (a n : Nat) :
    caComplexPow (CReal.ofRat (a : Rat), 0) n = (CReal.ofRat ((a ^ n : Nat) : Rat), 0) := by
  induction n with
  | zero => simp [caComplexPow, CReal.ofRat_one]
  | succ k ih =>
    simp only [caComplexPow, ih, CComplex.cMul, Nat.pow_succ, rat_natCast_mul, CReal.ofRat_mul]
    apply Prod.ext <;> grind

private theorem evalMonomialCAux_kron (M d k : Nat) (es : List Nat) :
    evalMonomialCAux (fun j => (CReal.ofRat ((M ^ (d ^ j) : Nat) : Rat), 0)) k es =
      (CReal.ofRat ((M ^ (d ^ k * kronWeight d es) : Nat) : Rat), 0) := by
  induction es generalizing k with
  | nil => simp [evalMonomialCAux, kronWeight, CReal.ofRat_one]
  | cons e rest ih =>
    simp only [evalMonomialCAux, ih (k + 1), caComplexPow_ofNat, CComplex.cMul, kronWeight]
    have hpow : (M ^ (d ^ k)) ^ e * M ^ (d ^ (k + 1) * kronWeight d rest) =
        M ^ (d ^ k * (e + d * kronWeight d rest)) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc]
    rw [← CReal.ofRat_mul, ← rat_natCast_mul, hpow]
    apply Prod.ext <;> grind

private theorem mpoly_foldl_kron_eq (M d : Nat) (acc : Int) (ts : List MpolyTerm) :
    ts.foldl (fun s t => CComplex.cAdd s (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
      (evalMonomialCAux (fun j => (CReal.ofRat ((M ^ (d ^ j) : Nat) : Rat), 0)) 0 t.exp)))
      (CReal.ofRat (acc : Rat), 0) =
    (CReal.ofRat ((ts.foldl (fun s t => s + t.coeff * ((M ^ kronWeight d t.exp : Nat) : Int))
      acc : Int) : Rat), 0) := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t rest ih =>
    rw [List.foldl_cons, List.foldl_cons]
    have hstep : CComplex.cAdd (CReal.ofRat (acc : Rat), 0)
        (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux (fun j => (CReal.ofRat ((M ^ (d ^ j) : Nat) : Rat), 0)) 0 t.exp)) =
        (CReal.ofRat ((acc + t.coeff * ((M ^ kronWeight d t.exp : Nat) : Int) : Int) : Rat),
          0) := by
      rw [evalMonomialCAux_kron, Nat.pow_zero, Nat.one_mul]
      simp only [CComplex.cMul, CComplex.cAdd, rat_intCast_add, rat_intCast_mul,
        show (((M ^ kronWeight d t.exp : Nat) : Int) : Rat) =
          ((M ^ kronWeight d t.exp : Nat) : Rat) from rfl,
        CReal.ofRat_add, CReal.ofRat_mul]
      apply Prod.ext <;> grind
    rw [hstep]; exact ih _

private theorem mpolyExpCmp_irrefl (e : List Nat) : mpolyExpCmp e e = .eq := by
  induction e with
  | nil => rfl
  | cons x xs ih => simp [mpolyExpCmp, ih]

private theorem mpolyExpCmp_gt_trans {a b c : List Nat}
    (h1 : mpolyExpCmp a b = .gt) (h2 : mpolyExpCmp b c = .gt) : mpolyExpCmp a c = .gt := by
  induction a generalizing b c with
  | nil => cases b <;> simp [mpolyExpCmp] at h1
  | cons x xs ih =>
    cases b with
    | nil => cases c <;> simp [mpolyExpCmp] at h2
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs =>
        simp only [mpolyExpCmp] at h1 h2 ⊢
        by_cases hxy : x < y
        · simp [hxy] at h1
        · simp only [hxy, ↓reduceIte] at h1
          by_cases hyx : y < x
          · by_cases hyz : y < z
            · simp [hyz] at h2
            · have hzx : z < x := by omega
              simp [show ¬(x < z) by omega, hzx]
          · simp only [hyx, ↓reduceIte] at h1
            have hxyEq : x = y := by omega
            subst hxyEq
            by_cases hxz : x < z
            · simp [hxz] at h2
            · simp only [hxz, ↓reduceIte] at h2 ⊢
              by_cases hzx : z < x
              · simp [hzx]
              · simp only [hzx, ↓reduceIte] at h2 ⊢; exact ih h1 h2

private theorem mpolyTermsSorted_head_ne {t0 : MpolyTerm} {rest : List MpolyTerm}
    (hord : mpolyTermsSorted (t0 :: rest)) : ∀ t ∈ rest, t0.exp ≠ t.exp := by
  have hgt : ∀ t ∈ rest, mpolyExpCmp t0.exp t.exp = .gt := by
    induction rest generalizing t0 with
    | nil => intro _ h; cases h
    | cons t1 ts ih =>
      obtain ⟨h01, h1s⟩ := hord
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact h01
      · exact mpolyExpCmp_gt_trans h01 (ih h1s t hmem)
  intro t ht heq
  have := hgt t ht
  rw [heq, mpolyExpCmp_irrefl] at this; cases this

private theorem kron_sum_bound (M d W : Nat) (hM : 1 ≤ M) (ts : List MpolyTerm)
    (hlt : ∀ t ∈ ts, kronWeight d t.exp < W) :
    (ts.foldl (fun s t => s + t.coeff * ((M ^ kronWeight d t.exp : Nat) : Int)) 0).natAbs ≤
      (ts.foldl (fun s t => s + t.coeff.natAbs) 0) * M ^ (W - 1) := by
  have hgen : ∀ (acc : Int) (ab : Nat), acc.natAbs ≤ ab * M ^ (W - 1) →
      (ts.foldl (fun s t => s + t.coeff * ((M ^ kronWeight d t.exp : Nat) : Int)) acc).natAbs ≤
        (ts.foldl (fun s t => s + t.coeff.natAbs) ab) * M ^ (W - 1) := by
    induction ts with
    | nil => intro _ _ h; exact h
    | cons t rest ih =>
      intro acc ab hacc
      simp only [List.foldl_cons]
      apply ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      have hwt : kronWeight d t.exp ≤ W - 1 := by
        have := hlt t (List.mem_cons_self ..); omega
      have hpow : M ^ kronWeight d t.exp ≤ M ^ (W - 1) := Nat.pow_le_pow_right hM hwt
      have htri : (acc + t.coeff * ((M ^ kronWeight d t.exp : Nat) : Int)).natAbs ≤
          acc.natAbs + t.coeff.natAbs * M ^ kronWeight d t.exp := by
        have h1 := Int.natAbs_add_le acc (t.coeff * ((M ^ kronWeight d t.exp : Nat) : Int))
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1; exact h1
      have hmul : t.coeff.natAbs * M ^ kronWeight d t.exp ≤ t.coeff.natAbs * M ^ (W - 1) :=
        Nat.mul_le_mul_left _ hpow
      rw [Nat.add_mul]; omega
  exact hgen 0 0 (by simp)

private theorem evalMpolyC_eq_zero_forall_implies_nil {A : FmpzMpoly}
    (hCan : mpolyIsCanonical A) (hZ : ∀ v, evalMpolyC A v = (0, 0)) : A.terms = [] := by
  by_cases hnil : A.terms = []
  · exact hnil
  · exfalso
    let d := kronMaxExp A.terms + 1
    let M := A.terms.foldl (fun s t => s + t.coeff.natAbs) 0 + 1
    have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
    have hSum0 : A.terms.foldl
        (fun s t => s + t.coeff * ((M ^ kronWeight d t.exp : Nat) : Int)) 0 = 0 := by
      have h0 := hZ (fun j => (CReal.ofRat ((M ^ (d ^ j) : Nat) : Rat), 0))
      unfold evalMpolyC at h0
      rw [show ((0 : CReal), (0 : CReal)) = (CReal.ofRat ((0 : Int) : Rat), 0) by
        simp [CReal.ofRat_zero]] at h0
      rw [mpoly_foldl_kron_eq M d 0 A.terms] at h0
      have hre := CReal.ofRat_inj.mp (congrArg Prod.fst h0)
      exact rat_intCast_inj hre
    have hMax : ∃ tMax ∈ A.terms, ∀ t ∈ A.terms, kronWeight d t.exp ≤ kronWeight d tMax.exp := by
      have hgo : ∀ ts : List MpolyTerm, ts ≠ [] →
          ∃ tMax ∈ ts, ∀ t ∈ ts, kronWeight d t.exp ≤ kronWeight d tMax.exp := by
        intro ts hts; induction ts with
        | nil => exact absurd rfl hts
        | cons a as ih =>
          cases as with
          | nil => exact ⟨a, List.mem_cons_self .., fun t ht => by
              simp at ht; subst ht; exact Nat.le_refl _⟩
          | cons b bs =>
            obtain ⟨m, hm, hle⟩ := ih (by simp)
            by_cases hcmp : kronWeight d a.exp ≤ kronWeight d m.exp
            · refine ⟨m, List.mem_cons_of_mem _ hm, fun t ht => ?_⟩
              rcases List.mem_cons.mp ht with rfl | hrest
              · exact hcmp
              · exact hle t hrest
            · refine ⟨a, List.mem_cons_self .., fun t ht => ?_⟩
              rcases List.mem_cons.mp ht with rfl | hrest
              · exact Nat.le_refl _
              · exact Nat.le_trans (hle t hrest) (by omega)
      exact hgo A.terms hnil
    obtain ⟨tMax, htMem, htMax⟩ := hMax
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem htMem
    have hDistinct : ∀ t ∈ pre ++ suf, t.exp ≠ tMax.exp := by
      have hord : mpolyTermsSorted (pre ++ tMax :: suf) := by rw [← hsplit]; exact hCan.2
      have hrec : ∀ (p s : List MpolyTerm), mpolyTermsSorted (p ++ tMax :: s) →
          ∀ t ∈ p ++ s, t.exp ≠ tMax.exp := by
        intro p s hp
        induction p with
        | nil =>
          simp only [List.nil_append] at hp ⊢
          intro t ht heq; exact mpolyTermsSorted_head_ne hp t ht heq.symm
        | cons x xs ih =>
          simp only [List.cons_append] at hp ⊢
          have hordRest : mpolyTermsSorted (xs ++ tMax :: s) := by
            cases hxs : xs ++ tMax :: s with
            | nil => exact absurd hxs (by simp)
            | cons _ _ => rw [hxs] at hp; exact hp.2
          intro t ht
          rcases List.mem_cons.mp ht with rfl | hrest
          · exact mpolyTermsSorted_head_ne hp tMax (by simp)
          · exact ih hordRest t hrest
      exact hrec pre suf hord
    have hWlt : ∀ t ∈ pre ++ suf, kronWeight d t.exp < kronWeight d tMax.exp := by
      intro t ht
      have htIn : t ∈ A.terms := by
        rw [hsplit]; simp only [List.mem_append, List.mem_cons] at ht ⊢
        rcases ht with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have hle := htMax t htIn
      have hne : kronWeight d t.exp ≠ kronWeight d tMax.exp := fun heq => by
        have hlt1 : ∀ e ∈ t.exp, e < d := fun e he =>
          Nat.lt_succ_of_le ((kronMaxExp_le_foldl 0 A.terms).2 t htIn e he)
        have hlt2 : ∀ e ∈ tMax.exp, e < d := fun e he =>
          Nat.lt_succ_of_le ((kronMaxExp_le_foldl 0 A.terms).2 tMax htMem e he)
        have hlenEq : t.exp.length = tMax.exp.length := by
          rw [(hCan.1 t htIn).2, (hCan.1 tMax htMem).2]
        exact hDistinct t ht (kronWeight_inj hlenEq hlt1 hlt2 heq)
      omega
    have hfoldSplit : ∀ (f : MpolyTerm → Int) (p s : List MpolyTerm),
        (p ++ tMax :: s).foldl (fun acc t => acc + f t) 0 =
        f tMax + (p ++ s).foldl (fun acc t => acc + f t) 0 := by
      intro f p s
      have hadd : ∀ (a : Int) (l : List MpolyTerm),
          l.foldl (fun acc t => acc + f t) a = a + l.foldl (fun acc t => acc + f t) 0 := by
        intro a l; induction l generalizing a with
        | nil => simp
        | cons x xs ih =>
          simp only [List.foldl_cons, Int.zero_add]
          rw [ih (a + f x), ih (f x)]; omega
      simp only [List.foldl_append, List.foldl_cons]
      rw [hadd (p.foldl (fun acc t => acc + f t) 0 + f tMax) s,
        hadd (p.foldl (fun acc t => acc + f t) 0) s]
      omega
    have hfoldNatSplit : ∀ (f : MpolyTerm → Nat) (p s : List MpolyTerm),
        (p ++ tMax :: s).foldl (fun acc t => acc + f t) 0 =
        f tMax + (p ++ s).foldl (fun acc t => acc + f t) 0 := by
      intro f p s
      have hadd : ∀ (a : Nat) (l : List MpolyTerm),
          l.foldl (fun acc t => acc + f t) a = a + l.foldl (fun acc t => acc + f t) 0 := by
        intro a l; induction l generalizing a with
        | nil => simp
        | cons x xs ih =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ih (a + f x), ih (f x)]; omega
      simp only [List.foldl_append, List.foldl_cons]
      rw [hadd (p.foldl (fun acc t => acc + f t) 0 + f tMax) s,
        hadd (p.foldl (fun acc t => acc + f t) 0) s]
      omega
    rw [hsplit, hfoldSplit] at hSum0
    have hRestAbs :
        ((pre ++ suf).foldl (fun s t => s + t.coeff * ((M ^ kronWeight d t.exp : Nat) : Int))
          0).natAbs = (tMax.coeff * ((M ^ kronWeight d tMax.exp : Nat) : Int)).natAbs := by
      have heq : (pre ++ suf).foldl
          (fun s t => s + t.coeff * ((M ^ kronWeight d t.exp : Nat) : Int)) 0 =
          -(tMax.coeff * ((M ^ kronWeight d tMax.exp : Nat) : Int)) := by omega
      rw [heq, Int.natAbs_neg]
    have hMainGe : M ^ kronWeight d tMax.exp ≤
        (tMax.coeff * ((M ^ kronWeight d tMax.exp : Nat) : Int)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hcPos : 1 ≤ tMax.coeff.natAbs := by
        have hne := (hCan.1 tMax htMem).1; omega
      have := Nat.mul_le_mul_right (M ^ kronWeight d tMax.exp) hcPos
      simpa using this
    have hRestLe := kron_sum_bound M d (kronWeight d tMax.exp) hM1 (pre ++ suf) hWlt
    have hSumAbsLt : (pre ++ suf).foldl (fun s t => s + t.coeff.natAbs) 0 < M := by
      dsimp only [M]; rw [hsplit, hfoldNatSplit]; omega
    by_cases hW0 : kronWeight d tMax.exp = 0
    · have hEmpty : pre ++ suf = [] := by
        cases hps : pre ++ suf with
        | nil => rfl
        | cons t _ => have := hWlt t (by rw [hps]; exact List.mem_cons_self ..); omega
      rw [hEmpty] at hRestAbs
      simp only [List.foldl_nil, Int.natAbs_zero, hW0, Nat.pow_zero] at hRestAbs hMainGe
      omega
    · have hLtPow : ((pre ++ suf).foldl (fun s t => s + t.coeff.natAbs) 0) *
          M ^ (kronWeight d tMax.exp - 1) < M ^ kronWeight d tMax.exp := by
        have hpowPos : 0 < M ^ (kronWeight d tMax.exp - 1) := Nat.pow_pos (by omega)
        have hmul : ((pre ++ suf).foldl (fun s t => s + t.coeff.natAbs) 0) *
            M ^ (kronWeight d tMax.exp - 1) < M * M ^ (kronWeight d tMax.exp - 1) :=
          Nat.mul_lt_mul_of_pos_right hSumAbsLt hpowPos
        have hpowEq : M * M ^ (kronWeight d tMax.exp - 1) = M ^ kronWeight d tMax.exp := by
          rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      omega

private theorem ca_mpoly_neg_canon {num resP den : FmpzMpoly}
    (hCanQ : mpolyQIsCanonical ⟨num, den⟩) (hCanR : mpolyIsCanonical resP)
    (hnv : resP.nvars = num.nvars)
    (hev : ∀ v, evalMpolyC resP v = caCNeg (evalMpolyC num v)) :
    mpolyQIsCanonical ⟨resP, den⟩ := by
  refine ⟨hnv.trans hCanQ.1, hCanR, hCanQ.2.2.1, hCanQ.2.2.2.1, ?_, hCanQ.2.2.2.2.2⟩
  intro hrNil
  have hNumZ : ∀ v, evalMpolyC num v = (0, 0) := by
    intro v
    have h0 := hev v
    rw [show evalMpolyC resP v = (0, 0) by unfold evalMpolyC; rw [hrNil]; rfl] at h0
    cases h : evalMpolyC num v with
    | mk rx ry =>
      rw [h] at h0; simp only [caCNeg] at h0
      have h1 : (0 : CReal) = -rx := congrArg Prod.fst h0
      have h2 : (0 : CReal) = -ry := congrArg Prod.snd h0
      have hrx : rx = 0 := by rw [← CReal.neg_neg rx, ← h1, CReal.neg_zero]
      have hry : ry = 0 := by rw [← CReal.neg_neg ry, ← h2, CReal.neg_zero]
      exact Prod.ext hrx hry
  have hNumNil := evalMpolyC_eq_zero_forall_implies_nil hCanQ.2.1 hNumZ
  rw [hnv]; exact hCanQ.2.2.2.2.1 hNumNil

public section

/-! ## 14. `ca_neg_wp` -/

theorem ca_neg_wp (Γ : Env)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hQpNeg : Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec)
    (hMpNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec) :
    ∀ xs m Q X, caNegFullSpec xs m Q X → Func.wp Γ ca_neg.body xs m Q X := by
  rintro ⟨ctx, res, x, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, R, hst, har, hxwf, hm, hQ⟩
  dsimp only [Func.wp, ca_neg, ca_neg_body]
  refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
  refine Or.inl ⟨L, st, ar, cs, xv, R, hst, har, hxwf, hm, fun rc ar1 m1 hrc har1 hExt1 => ?_⟩
  dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    have hwf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm1 :
      (CaCtxFullAt L ctx st ar1 cs ⋆ _) m1)).1
    have hStep1 : CaStep st st ar ar1 cs cs :=
      ⟨hst, PoolState.Extends.refl st, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
    cases xv with
    | special tag =>
      obtain ⟨fIdx, hSp⟩ := sep_iff.mp (by framecalc using hm1 : (CaFullAt st res (.special tag) ⋆
        (CaCtxFullAt L ctx st ar1 cs ⋆ R)) m1)
      rcases hSp with ⟨mRest, rfl, hd, ⟨fI, hCells⟩, hRest⟩
      have hm1' := sep_iff.mpr ⟨fIdx, mRest, rfl, hd, hCells, hRest⟩
      have hldSp : loadVal (fIdx.union mRest) i64 (res + 8#64) = some (BitVec.ofNat 64 tag) :=
        loadVal_cell64 (by framecalc using hm1')
      have htagNe : BitVec.ofNat 64 tag ≠ 0#64 := fun h0 => by
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxwf.2,
          show (0#64 : BitVec 64).toNat = 0 from rfl] at this
        have := hxwf.1; omega
      wp_unfold; refine ⟨BitVec.ofNat 64 tag, hldSp, ?_⟩
      fbranch _hne hbad0
      · exact (hQ 1#64 st ar1 cs (.special tag) _ (Or.inr rfl) hStep1).1 rfl hxwf id
          (fun _ hz _ => by cases hz) (fun _ => ⟨tag, rfl⟩) hm1
      · exact absurd hbad0 htagNe
    | rat q =>
      dsimp only [CaFullAt] at hm1
      have hldSp : loadVal m1 i64 (res + 8#64) = some 0#64 :=
        loadVal_cell64 (by framecalc using hm1)
      have hldFi : loadVal m1 i64 res = some 0#64 := loadVal_cell64 (by framecalc using hm1)
      have hldFs : loadVal m1 i64 (ctx + 48#64) = some L.fieldsPtr :=
        caCtxFullAt_load_fields (by framecalc using hm1)
      have hldFk : loadVal m1 i64 (L.fieldsPtr + 0#64 * 96#64) = some 0#64 := by
        have h0 := caCtxFullAt_load_field_kind (m := m1) (fi := 0) (by
          cases hfl : cs.fields with
          | nil => have := hwf.2.2.2.2.1; rw [hfl] at this; cases this
          | cons _ _ => exact Nat.zero_lt_succ _) (by framecalc using hm1)
        have hf0 : cs.fields[0]? = some .qq := hwf.2.2.2.2.1
        have h0eq : cs.fields[0]'(by
          cases hfl : cs.fields with
          | nil => rw [hfl] at hf0; cases hf0
          | cons _ _ => exact Nat.zero_lt_succ _) = .qq :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hf0)
        simpa [h0eq, caFieldKindBv] using h0
      obtain ⟨mQ, mRest, huQ, hdQ, ⟨qn, qd, hqCells, hqn, hqd⟩, hRest⟩ := sep_iff.mp
        (by framecalc using hm1 : (BigRat.AtRat st (res + 16#64) q ⋆
          (CaCtxFullAt L ctx st ar1 cs ⋆ cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆
           region (res + 32#64) 112 ⋆ R)) m1)
      have hm1' := sep_iff.mpr ⟨mQ, mRest, huQ, hdQ, hqCells, hRest⟩
      rw [show res + 16#64 + 8#64 = res + 24#64 by rw [BitVec.add_assoc]; rfl] at hm1'
      have hldP : loadVal m1 i64 ctx = some L.polyPtr :=
        caCtxFullAt_load_poly (by framecalc using hm1')
      have hldPool : loadVal m1 i64 L.polyPtr = some L.poolPtr :=
        caCtxFullAt_load_pool (by framecalc using hm1')
      have hldQn : loadVal m1 i64 (res + 16#64) = some qn :=
        loadVal_cell64 (by framecalc using hm1')
      obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_pool (m := m1)
        (R := cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ cell64 (res + 16#64) qn ⋆
          cell64 (res + 24#64) qd ⋆ region (res + 32#64) 112 ⋆ R) (by framecalc using hm1')
      wp_unfold; refine ⟨0#64, hldSp, ?_⟩
      fbranch hbad0 _hz; · exact absurd rfl hbad0
      refine ⟨L.fieldsPtr, hldFs, 0#64, hldFi, 0#64, hldFk, ?_⟩
      fbranch _hqq hbadqq
      · refine ⟨L.polyPtr, hldP, L.poolPtr, hldPool, qn, hldQn, ?_⟩
        refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st, (BigRat.ofRat q).num, FP st ⋆ cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆
          cell64 (res + 16#64) qn ⋆ cell64 (res + 24#64) qd ⋆ region (res + 32#64) 112 ⋆ R,
          hst, hqn, by framecalc using hSpP, fun nn st1 m2 hst1 hExtSt hRes hm2 => ?_⟩
        dsimp only
        have hm2' := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hExtSt h)
          (by framecalc using hm2 : (FP st ⋆ _) m2)
        rcases hRes with rfl | hnn
        · fbranch _h0 hbadn
          · have hCtx2 := hReP st1 _ m2 (by framecalc using hm2')
            have hFull2 : (CaFullAt st1 res (.rat q) ⋆ (CaCtxFullAt L ctx st1 ar1 cs ⋆ R)) m2 := by
              have hbr : (BigRat.AtRat st1 (res + 16#64) q ⋆ (CaCtxFullAt L ctx st1 ar1 cs ⋆
                  cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ region (res + 32#64) 112 ⋆ R)) m2 :=
                sep_mono (P' := BigRat.AtRat st1 (res + 16#64) q)
                  (fun _ h => ⟨qn, qd, by rw [show res + 16#64 + 8#64 = res + 24#64 by
                    rw [BitVec.add_assoc]; rfl]; exact h,
                    BigInt.Denotes.mono hExtSt hqn, BigInt.Denotes.mono hExtSt hqd⟩)
                  (by framecalc using hCtx2)
              dsimp only [CaFullAt]; framecalc using hbr
            have hSl2 := sep_mono (P' := CaFullSlot res)
              (fun _ h => caFullAt_to_caFullSlot h) hFull2
            have hStep2 : CaStep st st1 ar ar1 cs cs :=
              ⟨hst1, hExtSt, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
            exact (hQ 0#64 st1 ar1 cs (.rat 0) m2 (Or.inl rfl) hStep2).2 rfl
              (by framecalc using hSl2)
          · exact absurd rfl hbadn
        · have hnnNe : nn ≠ 0#64 := BigInt.Denotes.ne_zero hnn
          fbranch hbadn _hn; · exact absurd hbadn hnnNe
          obtain ⟨hokN, hstN⟩ := store_cell64 nn
            (by framecalc using hm2' : (cell64 (res + 16#64) qn ⋆ _) m2)
          wp_unfold; refine ⟨hokN, ?_⟩
          have hCtx2 := hReP st1 _ (storeMem m2 i64 (res + 16#64) nn) (by framecalc using hstN)
          obtain ⟨hNumNeg, hDenNeg⟩ := bigRat_ofRat_neg_num_den q
          have hFull2 : (CaFullAt st1 res (.rat (-q)) ⋆ (CaCtxFullAt L ctx st1 ar1 cs ⋆ R))
              (storeMem m2 i64 (res + 16#64) nn) := by
            have hbr : (BigRat.AtRat st1 (res + 16#64) (-q) ⋆ (CaCtxFullAt L ctx st1 ar1 cs ⋆
                cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ region (res + 32#64) 112 ⋆ R))
                (storeMem m2 i64 (res + 16#64) nn) :=
              sep_mono (P' := BigRat.AtRat st1 (res + 16#64) (-q))
                (fun _ h => ⟨nn, qd, by rw [show res + 16#64 + 8#64 = res + 24#64 by
                  rw [BitVec.add_assoc]; rfl]; exact h,
                  by rw [hNumNeg]; exact hnn,
                  by rw [hDenNeg]; exact BigInt.Denotes.mono hExtSt hqd⟩)
                (by framecalc using hCtx2)
            dsimp only [CaFullAt]; framecalc using hbr
          have hStep2 : CaStep st st1 ar ar1 cs cs :=
            ⟨hst1, hExtSt, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
          exact (hQ 1#64 st1 ar1 cs (.rat (-q)) _ (Or.inr rfl) hStep2).1 rfl trivial
            (fun _ => caFieldScale_zeroA hwf)
            (fun z hz _ => by
              simp only [caDen] at hz ⊢; cases hz
              simp only [caCNeg, CReal.ofRat_neg]; congr 1; apply Prod.ext <;> grind)
            (fun ⟨_, h⟩ => by cases h) (by framecalc using hFull2)
      · exact absurd rfl hbadqq
    | nf fi P =>
      obtain ⟨hfiLt, ⟨e0, nfMod, hfiGet⟩, hPnorm⟩ := hxwf
      dsimp only [CaFullAt] at hm1
      have hldSp : loadVal m1 i64 (res + 8#64) = some 0#64 :=
        loadVal_cell64 (by framecalc using hm1)
      have hldFi : loadVal m1 i64 res = some (BitVec.ofNat 64 fi) :=
        loadVal_cell64 (by framecalc using hm1)
      have hldFs : loadVal m1 i64 (ctx + 48#64) = some L.fieldsPtr :=
        caCtxFullAt_load_fields (by framecalc using hm1)
      have hldFk : loadVal m1 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 1#64 := by
        have h0 := caCtxFullAt_load_field_kind (m := m1) (fi := fi) hfiLt (by framecalc using hm1)
        have hfeq : cs.fields[fi]'hfiLt = .nf e0 nfMod :=
          Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hfiGet)
        rw [bv64_mul_nat_ofNat 96 fi]; simpa [hfeq, caFieldKindBv] using h0
      have hldPoly : loadVal m1 i64 ctx = some L.polyPtr :=
        caCtxFullAt_load_poly (by framecalc using hm1)
      obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly (m := m1)
        (R := cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
          BigRat.Slot (res + 16#64) ⋆ FmpqPolyAt st (res + 32#64) P ⋆ region (res + 64#64) 80 ⋆ R)
        (by framecalc using hm1)
      wp_unfold; refine ⟨0#64, hldSp, ?_⟩
      fbranch hbad0 _hz; · exact absurd rfl hbad0
      refine ⟨L.fieldsPtr, hldFs, BitVec.ofNat 64 fi, hldFi, 1#64, hldFk, ?_⟩
      fbranch hbadqq _hnqq; · exact absurd hbadqq (by decide)
      fbranch _hnf hbadnf
      · refine ⟨L.polyPtr, hldPoly, ?_⟩
        refine wp_call_spec hQpNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨L.poolPtr, L.arenaPtr, st, ar1, P, FP st ⋆ cell64 res (BitVec.ofNat 64 fi) ⋆
          cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆ region (res + 64#64) 80 ⋆ R,
          hst, har1, ?_, fun rc2 st1 ar2 m2 hrc2 hPoly2 => ?_⟩
        · simp only [↓reduceIte]
          have h0 : ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar1 ⋆
              FmpqPolyAt st (res + 32#64) P) ⋆
              (FP st ⋆ cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
               BigRat.Slot (res + 16#64) ⋆ region (res + 64#64) 80 ⋆ R)) m1 := by
            framecalc using hSpP
          obtain ⟨mAP, mR, rfl, hd, hAP, hR⟩ := sep_iff.mp h0
          exact sep_iff.mpr ⟨mAP, mR, rfl, hd, hAP, ⟨fun hne => absurd rfl hne, hR⟩⟩
        · dsimp only; refine ⟨fun h1' hm2 => ?_, fun h0' hm2 => ?_⟩
          · subst h1'; wp_unfold
            have hm2' := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hPoly2.2.1 h)
              (by framecalc using hm2 : (FP st ⋆ _) m2)
            have hCtx2 := hReP st1 ar2 _ m2 (by framecalc using hm2')
            have hStep2 : CaStep st st1 ar ar2 cs cs :=
              ⟨hPoly2.1, hPoly2.2.1, hPoly2.2.2.1, ArenaState.Extends.trans hExt1 hPoly2.2.2.2,
                CaCtxState.Extends.refl cs, id, id⟩
            have hxrwf : CaElemWf cs (.nf fi (qPolyNeg P)) :=
              ⟨hfiLt, ⟨e0, nfMod, hfiGet⟩, qPolyIsNormal_qPolyNeg P⟩
            exact (hQ 1#64 st1 ar2 cs (.nf fi (qPolyNeg P)) m2 (Or.inr rfl) hStep2).1 rfl hxrwf id
              (fun z hz _ => by
                simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfiGet, Option.map_some]
                  at hz ⊢
                cases hz; rw [evalQPolyC_neg])
              (fun ⟨_, h⟩ => by cases h) (by dsimp only [CaFullAt]; framecalc using hCtx2)
          · subst h0'; wp_unfold
            have hm2' := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hPoly2.2.1 h)
              (by framecalc using hm2 : (FP st ⋆ _) m2)
            have hCtx2 := hReP st1 ar2 _ m2 (by framecalc using hm2')
            have hSl2 := sep_mono (P' := CaFullSlot res) (fun _ h => ca_nf_slot_to_fullSlot h)
              (by framecalc using hCtx2 :
                ((cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
                  BigRat.Slot (res + 16#64) ⋆ FmpqPolySlot (res + 32#64) ⋆
                  region (res + 64#64) 80) ⋆ (CaCtxFullAt L ctx st1 ar2 cs ⋆ R)) m2)
            have hStep2 : CaStep st st1 ar ar2 cs cs :=
              ⟨hPoly2.1, hPoly2.2.1, hPoly2.2.2.1, ArenaState.Extends.trans hExt1 hPoly2.2.2.2,
                CaCtxState.Extends.refl cs, id, id⟩
            exact (hQ 0#64 st1 ar2 cs (.rat 0) m2 (Or.inl rfl) hStep2).2 rfl
              (by framecalc using hSl2)
      · exact absurd rfl hbadnf
    | mpolyQ fi num den =>
      obtain ⟨es, ideal, iv, sc, vp, hfiGet, hnvN, hnvD, hCanQ, hU32N, hU32D⟩ := hxwf
      have hfiLt : fi < cs.fields.length := by
        apply Classical.byContradiction; intro h
        rw [List.getElem?_eq_none (by omega)] at hfiGet; cases hfiGet
      dsimp only [CaFullAt] at hm1
      have hldSp : loadVal m1 i64 (res + 8#64) = some 0#64 :=
        loadVal_cell64 (by framecalc using hm1)
      have hldFi : loadVal m1 i64 res = some (BitVec.ofNat 64 fi) :=
        loadVal_cell64 (by framecalc using hm1)
      have hldFs : loadVal m1 i64 (ctx + 48#64) = some L.fieldsPtr :=
        caCtxFullAt_load_fields (by framecalc using hm1)
      have hldFk : loadVal m1 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 2#64 := by
        have h0 := caCtxFullAt_load_field_kind (m := m1) (fi := fi) hfiLt (by framecalc using hm1)
        have hfeq : cs.fields[fi]'hfiLt = .mpoly es ideal iv sc vp :=
          Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hfiGet)
        rw [bv64_mul_nat_ofNat 96 fi]; simpa [hfeq, caFieldKindBv] using h0
      have hldPoly : loadVal m1 i64 ctx = some L.polyPtr :=
        caCtxFullAt_load_poly (by framecalc using hm1)
      obtain ⟨mQ, mRest, huQ, hdQ, ⟨_, hQpair⟩, hRest⟩ := sep_iff.mp
        (by framecalc using hm1 : (FmpzMpolyQAt st (res + 64#64) ⟨num, den⟩ ⋆
          (CaCtxFullAt L ctx st ar1 cs ⋆ cell64 res (BitVec.ofNat 64 fi) ⋆
           cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆ R)) m1)
      have hm1' := sep_iff.mpr ⟨mQ, mRest, huQ, hdQ, hQpair, hRest⟩
      rw [show res + 64#64 + 40#64 = res + 104#64 by rw [BitVec.add_assoc]; rfl] at hm1'
      obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly (m := m1)
        (R := cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
          BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆
          FmpzMpolyAt st (res + 64#64) num ⋆ FmpzMpolyAt st (res + 104#64) den ⋆ R)
        (by framecalc using hm1')
      wp_unfold; refine ⟨0#64, hldSp, ?_⟩
      fbranch hbad0 _hz; · exact absurd rfl hbad0
      refine ⟨L.fieldsPtr, hldFs, BitVec.ofNat 64 fi, hldFi, 2#64, hldFk, ?_⟩
      fbranch hbadqq _hnqq; · exact absurd hbadqq (by decide)
      fbranch hbadnf _hnnf; · exact absurd hbadnf (by decide)
      refine ⟨L.polyPtr, hldPoly, ?_⟩
      refine wp_call_spec hMpNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨L.poolPtr, L.arenaPtr, st, ar1, num, FP st ⋆ cell64 res (BitVec.ofNat 64 fi) ⋆
        cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆
        FmpzMpolyAt st (res + 104#64) den ⋆ R, hst, har1, ?_,
        fun rc2 st1 ar2 resP m2 hrc2 hPoly2 => ?_⟩
      · simp only [↓reduceIte]
        have h0 : ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar1 ⋆
            FmpzMpolyAt st (res + 64#64) num) ⋆
            (FP st ⋆ cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
             BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆
             FmpzMpolyAt st (res + 104#64) den ⋆ R)) m1 := by framecalc using hSpP
        obtain ⟨mAP, mR, rfl, hd, hAP, hR⟩ := sep_iff.mp h0
        exact sep_iff.mpr ⟨mAP, mR, rfl, hd, hAP, ⟨fun hne => absurd rfl hne, hR⟩⟩
      · dsimp only; refine ⟨fun h1' hnvR hevR hm2 => ?_, fun h0' hm2 => ?_⟩
        · subst h1'; wp_unfold
          obtain ⟨mR0, _, _, _, ⟨_, _, _, _, _, hCanR, hU32R, _⟩, _⟩ := sep_iff.mp
            (by framecalc using hm2 : (FmpzMpolyAt st1 (res + 64#64) resP ⋆ _) m2)
          have hDen1 := sep_mono (P' := FmpzMpolyAt st1 (res + 104#64) den)
            (fun _ h => FmpzMpolyAt.mono hPoly2.2.1 h)
            (by framecalc using hm2 : (FmpzMpolyAt st (res + 104#64) den ⋆ _) m2)
          have hFp1 := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hPoly2.2.1 h)
            (by framecalc using hDen1 : (FP st ⋆ _) m2)
          have hCanQ' := ca_mpoly_neg_canon hCanQ hCanR hnvR hevR
          have hMqAt : (FmpzMpolyQAt st1 (res + 64#64) ⟨resP, den⟩ ⋆
              (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st1 ar2 ⋆ FP st1 ⋆
               cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
               BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆ R)) m2 := by
            have hp : ((FmpzMpolyAt st1 (res + 64#64) resP ⋆
                FmpzMpolyAt st1 (res + 64#64 + 40#64) den) ⋆
                (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st1 ar2 ⋆ FP st1 ⋆
                 cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
                 BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆ R)) m2 := by
              rw [show res + 64#64 + 40#64 = res + 104#64 by rw [BitVec.add_assoc]; rfl]
              framecalc using hFp1
            exact sep_mono (P' := FmpzMpolyQAt st1 (res + 64#64) ⟨resP, den⟩)
              (fun _ h => ⟨hCanQ', h⟩) hp
          have hCtx2 := hReP st1 ar2 _ m2 (by framecalc using hMqAt)
          have hStep2 : CaStep st st1 ar ar2 cs cs :=
            ⟨hPoly2.1, hPoly2.2.1, hPoly2.2.2.1, ArenaState.Extends.trans hExt1 hPoly2.2.2.2,
              CaCtxState.Extends.refl cs, id, id⟩
          have hxrwf : CaElemWf cs (.mpolyQ fi resP den) :=
            ⟨es, ideal, iv, sc, vp, hfiGet, hnvR.trans hnvN, hnvD, hCanQ', hU32R, hU32D⟩
          exact (hQ 1#64 st1 ar2 cs (.mpolyQ fi resP den) m2 (Or.inr rfl) hStep2).1 rfl hxrwf id
            (fun z hz _ => by
              simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfiGet, Option.map_some]
                at hz ⊢
              split at hz
              · cases hz
              · rename_i hne0
                simp only [hne0, ↓reduceIte, hevR, caComplexDiv_cNeg_left, Option.some.inj hz])
            (fun ⟨_, h⟩ => by cases h) (by dsimp only [CaFullAt]; framecalc using hCtx2)
        · subst h0'; wp_unfold
          have hdnvLt : den.nvars < 2 ^ 64 := by
            have := (hwf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hfiGet)).2.2.1; omega
          have hDenSl := sep_mono (P' := FmpzMpolySlot (res + 104#64))
            (fun _ h => ca_mpolyAt_to_slot hdnvLt h)
            (by framecalc using hm2 : (FmpzMpolyAt st (res + 104#64) den ⋆ _) m2)
          have hFp1 := sep_mono (P' := FP st1) (fun _ h => hMonoP st st1 _ hPoly2.2.1 h)
            (by framecalc using hDenSl : (FP st ⋆ _) m2)
          have hMqSl : (FmpzMpolyQSlot (res + 64#64) ⋆
              (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st1 ar2 ⋆ FP st1 ⋆
               cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
               BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆ R)) m2 := by
            unfold FmpzMpolyQSlot
            rw [show res + 64#64 + 40#64 = res + 104#64 by rw [BitVec.add_assoc]; rfl]
            framecalc using hFp1
          have hCtx2 := hReP st1 ar2 _ m2 (by framecalc using hMqSl)
          have hSl2 := sep_mono (P' := CaFullSlot res) (fun _ h => ca_mq_slot_to_fullSlot h)
            (by framecalc using hCtx2 :
              ((cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
                BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆
                FmpzMpolyQSlot (res + 64#64)) ⋆ (CaCtxFullAt L ctx st1 ar2 cs ⋆ R)) m2)
          have hStep2 : CaStep st st1 ar ar2 cs cs :=
            ⟨hPoly2.1, hPoly2.2.1, hPoly2.2.2.1, ArenaState.Extends.trans hExt1 hPoly2.2.2.2,
              CaCtxState.Extends.refl cs, id, id⟩
          exact (hQ 0#64 st1 ar2 cs (.rat 0) m2 (Or.inl rfl) hStep2).2 rfl
            (by framecalc using hSl2)
  · subst h0; fbranch _h hbad
    · have hStep0 : CaStep st st ar ar1 cs cs :=
        ⟨hst, PoolState.Extends.refl st, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
      exact (hQ 0#64 st ar1 cs (.rat 0) m1 (Or.inl rfl) hStep0).2 rfl hm1
    · exact absurd rfl hbad

end

/-! ## Private Helpers for `ca_pow_ui_wp` & `ca_pow_si_wp` -/

private theorem ca_fullAt_pair_to_binPre {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {acc base : BitVec 64} {accE baseE : CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st acc accE ⋆ CaFullAt st base baseE ⋆ F) m) :
    CaBinPre L st cs acc acc base accE baseE (CaFullAt st base baseE ⋆ F) m := by
  have hne : acc ≠ base := (caFullAt_ne_caFullAt hm).symm
  obtain ⟨mA, mBF, rfl, hd, hA, hBF⟩ := sep_iff.mp
    (by framecalc using hm : (CaFullAt st acc accE ⋆ (CaFullAt st base baseE ⋆ F)) m)
  unfold CaBinPre; simp only [hne, ↓reduceIte]
  exact sep_iff.mpr ⟨mA, mBF, rfl, hd, hA, fun h => absurd rfl h,
    fun _ => Or.inl (caFullAt_to_caReads hBF), hBF⟩

private theorem ca_fullAt_to_unaryPre_self {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st p x ⋆ F) m) : CaUnaryPre L st cs p p x F m := by
  obtain ⟨mP, mF, rfl, hd, hP, hF⟩ := sep_iff.mp hm
  unfold CaUnaryPre; simp only [↓reduceIte]
  exact sep_iff.mpr ⟨mP, mF, rfl, hd, hP, fun h => absurd rfl h, hF⟩

private theorem ca_fullSlot_fullAt_to_unaryPre {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {res acc : BitVec 64} {accE : CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullSlot res ⋆ CaFullAt st acc accE ⋆ F) m) :
    CaUnaryPre L st cs res acc accE (CaFullAt st acc accE ⋆ F) m := by
  have hne : res ≠ acc := caFullAt_ne_caFullSlot (m := m) (by framecalc using hm)
  obtain ⟨mR, mAF, rfl, hd, hR, hAF⟩ := sep_iff.mp
    (by framecalc using hm : (CaFullSlot res ⋆ (CaFullAt st acc accE ⋆ F)) m)
  unfold CaUnaryPre; simp only [hne, ↓reduceIte]
  exact sep_iff.mpr ⟨mR, mAF, rfl, hd, hR, fun _ => Or.inl (caFullAt_to_caReads hAF), hAF⟩

private theorem ca_retire_two_fullAt {L : CaCtxLayout} {ctx a b : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xa xb : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st a xa ⋆ CaFullAt st b xb ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ R) m := by
  obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_fullAtA har
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st a xa ⋆
      (CaFullAt st b xb ⋆ R)) m)
  obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_fullAtA (m := m) har1 (by framecalc using hm1)
  exact ⟨ar2, har2, ArenaState.Extends.trans h1 h2, hm2⟩

private theorem ca_retire_slot_fullAt {L : CaCtxLayout} {ctx a b : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xb : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot a ⋆ CaFullAt st b xb ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ R) m := by
  obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_fullSlotA har
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot a ⋆
      (CaFullAt st b xb ⋆ R)) m)
  obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_fullAtA (m := m) har1 (by framecalc using hm1)
  exact ⟨ar2, har2, ArenaState.Extends.trans h1 h2, hm2⟩

private def caPowLoopInv (L : CaCtxLayout) (ctx res acc base : BitVec 64)
    (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (xv : CaElemRef)
    (eNat : Nat) (R : Mem 64 → Prop) (exp : Val i64) (ml : Mem 64) : Prop :=
  ∃ (sti : PoolState) (ari : ArenaState) (csi : CaCtxState) (accE baseE : CaElemRef)
    (accExp basePow : Nat),
    CaStep st sti ar ari cs csi ∧ CaElemWf csi accE ∧ CaElemWf csi baseE ∧
    (caFieldScale cs (caElemFieldIdx xv) = 1 →
      caFieldScale csi (caElemFieldIdx accE) = 1 ∧ caFieldScale csi (caElemFieldIdx baseE) = 1) ∧
    accExp + exp.toNat * basePow = eNat ∧
    (caFieldScale cs (caElemFieldIdx xv) = 1 → ∀ z : CComplex, caDen cs.toRef xv = some z →
      caDen csi.toRef accE = some (caComplexPow z accExp) ∧
      caDen csi.toRef baseE = some (caComplexPow z basePow)) ∧
    ((∃ tag, xv = .special tag) → (∃ tag, baseE = .special tag) ∧
      (0 < accExp → ∃ tag, accE = .special tag)) ∧
    (CaCtxFullAt L ctx sti ari csi ⋆ CaFullAt sti acc accE ⋆ CaFullAt sti base baseE ⋆
      CaFullSlot res ⋆ R) ml

private def caPowMidInv (L : CaCtxLayout) (ctx res acc base : BitVec 64)
    (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (xv : CaElemRef)
    (eNat : Nat) (R : Mem 64 → Prop) (exp : Val i64) (ml : Mem 64) : Prop :=
  ∃ (sti : PoolState) (ari : ArenaState) (csi : CaCtxState) (accE baseE : CaElemRef)
    (accExp basePow : Nat),
    CaStep st sti ar ari cs csi ∧ CaElemWf csi accE ∧ CaElemWf csi baseE ∧
    (caFieldScale cs (caElemFieldIdx xv) = 1 →
      caFieldScale csi (caElemFieldIdx accE) = 1 ∧ caFieldScale csi (caElemFieldIdx baseE) = 1) ∧
    accExp + (exp.toNat / 2) * (2 * basePow) = eNat ∧
    (caFieldScale cs (caElemFieldIdx xv) = 1 → ∀ z : CComplex, caDen cs.toRef xv = some z →
      caDen csi.toRef accE = some (caComplexPow z accExp) ∧
      caDen csi.toRef baseE = some (caComplexPow z basePow)) ∧
    ((∃ tag, xv = .special tag) → (∃ tag, baseE = .special tag) ∧
      (0 < accExp → ∃ tag, accE = .special tag)) ∧
    (CaCtxFullAt L ctx sti ari csi ⋆ CaFullAt sti acc accE ⋆ CaFullAt sti base baseE ⋆
      CaFullSlot res ⋆ R) ml

private theorem bv64_and1_eq_zero_iff (x : BitVec 64) :
    (x &&& 1#64 = 0#64) ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at h1
    exact h1
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod]
    exact h

private theorem bv64_shr1_toNat (x : BitVec 64) : (x >>> 1#64).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_neg_toNat_of_neg {e : BitVec 64} (hneg : e.toInt < 0) :
    (0#64 - e).toNat = (-e.toInt).toNat := by
  have h1 : e.toInt = (e.toNat : Int) - (2 ^ 64 : Int) ∧ ¬(2 * e.toNat < 2 ^ 64) := by
    have h0 := BitVec.toInt_eq_toNat_cond e
    by_cases hlt : 2 * e.toNat < 2 ^ 64
    · simp only [hlt, ↓reduceIte] at h0; omega
    · simp only [hlt, ↓reduceIte] at h0; exact ⟨h0, hlt⟩
  have heLt : e.toNat < 2 ^ 64 := e.isLt
  have h2 : (0#64 - e).toNat = (2 ^ 64 - e.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; simp
  have hlt : 2 ^ 64 - e.toNat < 2 ^ 64 := by omega
  rw [h2, Nat.mod_eq_of_lt hlt]; omega

public section

/-! ## 27–28. `ca_pow_ui_wp` & `ca_pow_si_wp` -/

theorem ca_pow_ui_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hSqr : Γ.Has "ca_sqr" caSqrFullSpec) :
    ∀ xs m Q X, caPowUiFullSpec xs m Q X → Func.wp Γ ca_pow_ui.body xs m Q X := by
  rintro ⟨ctx, res, x, e, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, R, hst, har, hxwf, hm, hQ⟩
  have hwf0 : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  dsimp only [Func.wp, ca_pow_ui, ca_pow_ui_body]
  fbranch he0 hne0
  · subst he0
    have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
      (by framecalc using hm : (CaUnaryPre L st cs res x xv R ⋆ _) m)
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar, cs, R, hst, har, by framecalc using hSl, fun ar1 m1 har1 hExt1 hm1 => ?_⟩
    dsimp only; wp_unfold
    have hStep1 : CaStep st st ar ar1 cs cs :=
      ⟨hst, PoolState.Extends.refl st, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
    exact (hQ 1#64 st ar1 cs (.rat 1) m1 (Or.inr rfl) hStep1).1 rfl trivial
      (fun _ => caFieldScale_zeroA hwf0)
      (fun _ _ _ => by simp [caDen, caComplexPow, CReal.ofRat_one])
      (fun h _ => absurd rfl h) hm1
  · fbranch he1 hne1
    · subst he1
      refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
      refine Or.inl ⟨L, st, ar, cs, xv, R, hst, har, hxwf, hm, fun rc ar1 m1 hrc har1 hExt1 => ?_⟩
      have hStep1 : CaStep st st ar ar1 cs cs :=
        ⟨hst, PoolState.Extends.refl st, har1, hExt1, CaCtxState.Extends.refl cs, id, id⟩
      dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
      · subst h1; wp_unfold
        exact (hQ 1#64 st ar1 cs xv m1 (Or.inr rfl) hStep1).1 rfl hxwf id
          (fun _ z hz => by
            have h1p : caComplexPow z 1 = z := by
              rcases z with ⟨zx, zy⟩
              simp only [caComplexPow, CComplex.cMul]; apply Prod.ext <;> grind
            rw [show (1 : BitVec 64).toNat = 1 from rfl, h1p]; exact hz) (fun _ h => h) hm1
      · subst h0; wp_unfold
        exact (hQ 0#64 st ar1 cs (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1
    · obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m)
        (R := CaUnaryPre L st cs res x xv R) (by framecalc using hm)
      wp_unfold
      refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
        L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, FA ⋆ CaUnaryPre L st cs res x xv R, har, by framecalc using hSpA,
        fun acc m1 hA1 => ?_⟩
      dsimp only
      rcases hA1 with ⟨rfl, hm1⟩ | ⟨_, haccNe, _, har1, hExt1, hm1⟩
      · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar, FA ⋆ CaUnaryPre L st cs res x xv R, har, by framecalc using hm1,
          fun base m2 hA2 => ?_⟩
        dsimp only
        rcases hA2 with ⟨rfl, hm2⟩ | ⟨_, _, _, har2, hExt2, hm2⟩
        · fbranch _h hbad
          · have hCtx2 := hReA ar (CaUnaryPre L st cs res x xv R) m2 (by framecalc using hm2)
            have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
              (by framecalc using hCtx2 : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
            exact (hQ 0#64 st ar cs (.rat 0) m2 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
              (by framecalc using hSl)
          · exact absurd rfl hbad
        · fbranch _h hbad
          · have hCtx2 := hReA _ (region base 144 ⋆ CaUnaryPre L st cs res x xv R) m2
              (by framecalc using hm2)
            obtain ⟨ar3, har3, hExt3, hC3⟩ := caCtxFullAt_retire_region (m := m2) (n := 144) har2
              (by decide) (by framecalc using hCtx2)
            have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
              (by framecalc using hC3 : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
            have hStep0 : CaStep st st ar ar3 cs cs :=
              ⟨hst, PoolState.Extends.refl st, har3, ArenaState.Extends.trans hExt2 hExt3,
                CaCtxState.Extends.refl cs, id, id⟩
            exact (hQ 0#64 st ar3 cs (.rat 0) m2 (Or.inl rfl) hStep0).2 rfl
              (by framecalc using hSl)
          · exact absurd rfl hbad
      · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar.bump 144, region acc 144 ⋆ FA ⋆ CaUnaryPre L st cs res x xv R, har1,
          by framecalc using hm1, fun base m2 hA2 => ?_⟩
        dsimp only
        rcases hA2 with ⟨rfl, hm2⟩ | ⟨_, hbaseNe, _, har2, hExt2, hm2⟩
        · fbranch hbad _h; · exact absurd hbad haccNe
          fbranch _h1 hbad1
          · have hCtx2 := hReA _ (region acc 144 ⋆ CaUnaryPre L st cs res x xv R) m2
              (by framecalc using hm2)
            obtain ⟨ar3, har3, hExt3, hC3⟩ := caCtxFullAt_retire_region (m := m2) (n := 144) har1
              (by decide) (by framecalc using hCtx2)
            have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
              (by framecalc using hC3 : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
            have hStep0 : CaStep st st ar ar3 cs cs :=
              ⟨hst, PoolState.Extends.refl st, har3, ArenaState.Extends.trans hExt1 hExt3,
                CaCtxState.Extends.refl cs, id, id⟩
            exact (hQ 0#64 st ar3 cs (.rat 0) m2 (Or.inl rfl) hStep0).2 rfl
              (by framecalc using hSl)
          · exact absurd rfl hbad1
        · fbranch hbad1 _h1; · exact absurd hbad1 haccNe
          fbranch hbad2 _h2; · exact absurd hbad2 hbaseNe
          have hCtx2 := hReA _ (region acc 144 ⋆ region base 144 ⋆ CaUnaryPre L st cs res x xv R) m2
            (by framecalc using hm2)
          have hAccSl := sep_mono (P' := CaFullSlot acc) (fun _ h => caHdrSlot_to_caFullSlot h)
            (by framecalc using hCtx2 : (region acc 144 ⋆ _) m2)
          have hBaseSl := sep_mono (P' := CaFullSlot base) (fun _ h => caHdrSlot_to_caFullSlot h)
            (by framecalc using hAccSl : (region base 144 ⋆ _) m2)
          refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, (ar.bump 144).bump 144, cs,
            CaFullSlot base ⋆ CaUnaryPre L st cs res x xv R,
            hst, har2, by framecalc using hBaseSl, fun ar3 m3 har3 hExt3 hm3 => ?_⟩
          dsimp only
          have hExt13 : ar.Extends ar3 :=
            ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
          have hU3 := sep_mono
            (P' := CaUnaryPre L st cs res x xv (CaFullAt st acc (.rat 1) ⋆ R))
            (fun _ h => caUnaryPre_frame_right h)
            (by framecalc using hm3 :
              ((CaFullAt st acc (.rat 1) ⋆ CaUnaryPre L st cs res x xv R) ⋆
                (CaCtxFullAt L ctx st ar3 cs ⋆ CaFullSlot base)) m3)
          have hPreCopy := caUnaryPre_with_slot_to_unary_temp (m := m3)
            (R := CaFullAt st acc (.rat 1) ⋆ R) (by framecalc using hU3)
          refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
          refine Or.inl ⟨L, st, ar3, cs, xv, CaUnaryPre L st cs res x xv
            (CaFullAt st acc (.rat 1) ⋆ R), hst, har3, hxwf, hPreCopy,
            fun rc4 ar4 m4 hrc4 har4 hExt4 => ?_⟩
          have hExt14 : ar.Extends ar4 := ArenaState.Extends.trans hExt13 hExt4
          dsimp only; refine ⟨fun h1c hm4 => ?_, fun h0c hm4 => ?_⟩
          · subst h1c; fbranch hbadc _hc; · exact absurd hbadc (by decide)
            have hSl4 := sep_mono (P' := CaFullSlot res ⋆ (CaFullAt st acc (.rat 1) ⋆ R))
              (fun _ h => caUnaryPre_to_slot h)
              (by framecalc using hm4 :
                (CaUnaryPre L st cs res x xv (CaFullAt st acc (.rat 1) ⋆ R) ⋆ _) m4)
            clear hm1 hm2 hCtx2 hAccSl hBaseSl hm3 hU3 hPreCopy hm4 hSpA hReA FA
            fwhile_vars (μ := fun exp => exp.toNat)
              (inv := fun exp ml => caPowLoopInv L ctx res acc base st ar cs xv e.toNat R exp ml)
            · rintro ⟨sti, ari, csi, accE, baseE, accExp, basePow, hStepI, hwfA, hwfB, hscAB,
                hExpEq, hDenAB, hSpAB, hml⟩
              wp_unfold; fbranch hExpNz hExpZ
              · have hExpPos : 0 < exp.toNat := by
                  cases h : exp.toNat with
                  | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hExpNz
                  | succ _ => exact Nat.zero_lt_succ _
                refine wp_join_group
                  (fun _ ml' => caPowMidInv L ctx res acc base st ar cs xv e.toNat R exp ml')
                  (fun _ _ ml1 ⟨st1, ar1, cs1, acc1, base1, accExp1, basePow1, hStep1, hwfA1,
                      hwfB1, hsc1, hExp1, hDen1, hSp1, hml1⟩ => by
                    wp_unfold
                    refine wp_join_group
                      (fun _ ml' => caPowLoopInv L ctx res acc base st ar cs xv e.toNat R
                        (exp >>> 1#64) ml')
                      (fun _ _ ml2 hInv2 => by
                        wp_unfold
                        exact hBack (exp >>> 1#64) ml2 (by rw [bv64_shr1_toNat]; omega) hInv2)
                      (fun J2 hJ2 => by
                        wp_unfold; fbranch hShrNz hShrZ
                        · have hPreSqr := sep_mono
                            (P' := CaUnaryPre L st1 cs1 base base base1
                              (CaFullAt st1 acc acc1 ⋆ CaFullSlot res ⋆ R))
                            (fun _ h => ca_fullAt_to_unaryPre_self h)
                            (by framecalc using hml1 :
                              ((CaFullAt st1 base base1 ⋆
                                (CaFullAt st1 acc acc1 ⋆ CaFullSlot res ⋆ R)) ⋆
                                CaCtxFullAt L ctx st1 ar1 cs1) ml1)
                          refine wp_call_spec hSqr ?_; dsimp only [vals, Arg.val]
                          refine ⟨L, st1, ar1, cs1, base1,
                            CaFullAt st1 acc acc1 ⋆ CaFullSlot res ⋆ R,
                            hStep1.1, hStep1.2.2.1, hwfB1, by framecalc using hPreSqr,
                            fun rcS st2 ar2 cs2 base2 mS hrcS hStepS => ?_⟩
                          dsimp only
                          refine ⟨fun h1s hwfB2 hscB2 hDenB2 hSpB2 hmS => ?_, fun h0s hmS => ?_⟩
                          · subst h1s; fbranch hbads _hs; · exact absurd hbads (by decide)
                            have hAcc2 := sep_mono (P' := CaFullAt st2 acc acc1)
                              (fun _ h => CaFullAt.mono hStepS.2.1 h)
                              (by framecalc using hmS : (CaFullAt st1 acc acc1 ⋆ _) mS)
                            have hwf1 : cs1.Wf L := (caCtxFullAt_unpack (by framecalc using hml1 :
                              (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) ml1)).1
                            exact hJ2 () mS ⟨st2, ar2, cs2, acc1, base2, accExp1, 2 * basePow1,
                              CaStep.trans hStep1 hStepS,
                              caElemWf_mono_ctx hStepS.2.2.2.2.1 hwfA1, hwfB2,
                              fun hsx => ⟨by
                                rw [caFieldScale_mono hwf1 hStepS.2.2.2.2.1 hwfA1]
                                exact (hsc1 hsx).1, hscB2 (hsc1 hsx).2⟩,
                              by rw [bv64_shr1_toNat]; exact hExp1,
                              fun hsx z hz => ⟨caDen_mono_ctx hwf1 hStepS.2.2.2.2.1
                                (hDen1 hsx z hz).1, by
                                have hsq := hDenB2 _ (hDen1 hsx z hz).2 trivial
                                rw [← caComplexPow_add,
                                  show basePow1 + basePow1 = 2 * basePow1 by omega] at hsq
                                exact hsq⟩,
                              fun hsp => ⟨hSpB2 (hSp1 hsp).1, (hSp1 hsp).2⟩,
                              by framecalc using hAcc2⟩
                          · subst h0s; fbranch _hs hbads
                            · have hAcc2 := sep_mono (P' := CaFullAt st2 acc acc1)
                                (fun _ h => CaFullAt.mono hStepS.2.1 h)
                                (by framecalc using hmS : (CaFullAt st1 acc acc1 ⋆ _) mS)
                              obtain ⟨arF, harF, hExtF, hCF⟩ := ca_retire_slot_fullAt hStepS.2.2.1
                                (by framecalc using hAcc2 :
                                  (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullSlot base ⋆
                                    CaFullAt st2 acc acc1 ⋆ (CaFullSlot res ⋆ R)) mS)
                              have hStepF := CaStep.trans hStep1
                                ⟨hStepS.1, hStepS.2.1, harF,
                                  ArenaState.Extends.trans hStepS.2.2.2.1 hExtF,
                                  hStepS.2.2.2.2.1, hStepS.2.2.2.2.2.1, hStepS.2.2.2.2.2.2⟩
                              exact (hQ 0#64 st2 arF cs2 (.rat 0) mS (Or.inl rfl) hStepF).2 rfl
                                (by framecalc using hCF)
                            · exact absurd rfl hbads
                        · have h0 : exp.toNat / 2 = 0 := by
                            have h1 := congrArg BitVec.toNat hShrZ
                            simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
                            omega
                          exact hJ2 () ml1 ⟨st1, ar1, cs1, acc1, base1, accExp1, basePow1, hStep1,
                            hwfA1, hwfB1, hsc1,
                            by rw [bv64_shr1_toNat, h0]; rw [h0] at hExp1; simpa using hExp1,
                            hDen1, hSp1, hml1⟩))
                  (fun Jm hJm => by
                    wp_unfold; fbranch hOdd hEven
                    · have hMod1 : exp.toNat % 2 = 1 := by
                        have hne : exp.toNat % 2 ≠ 0 := fun h0 =>
                          hOdd ((bv64_and1_eq_zero_iff exp).mpr h0)
                        omega
                      have hPreMul := sep_mono
                        (P' := CaBinPre L sti csi acc acc base accE baseE
                          (CaFullAt sti base baseE ⋆ (CaFullSlot res ⋆ R)))
                        (fun _ h => ca_fullAt_pair_to_binPre h)
                        (by framecalc using hml :
                          ((CaFullAt sti acc accE ⋆ CaFullAt sti base baseE ⋆
                            (CaFullSlot res ⋆ R)) ⋆ CaCtxFullAt L ctx sti ari csi) ml)
                      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                      refine ⟨L, sti, ari, csi, accE, baseE,
                        CaFullAt sti base baseE ⋆ (CaFullSlot res ⋆ R),
                        hStepI.1, hStepI.2.2.1, hwfA, hwfB, by framecalc using hPreMul,
                        fun rcM st1 ar1 cs1 acc1 mM hrcM hStepM => ?_⟩
                      dsimp only
                      refine ⟨fun h1m hwfA1 hscA1 hDenM hSpM hmM => ?_, fun h0m hmM => ?_⟩
                      · subst h1m; fbranch hbadm _hm; · exact absurd hbadm (by decide)
                        have hBase1 := sep_mono (P' := CaFullAt st1 base baseE)
                          (fun _ h => CaFullAt.mono hStepM.2.1 h)
                          (by framecalc using hmM : (CaFullAt sti base baseE ⋆ _) mM)
                        have hwfi : csi.Wf L := (caCtxFullAt_unpack (by framecalc using hml :
                          (CaCtxFullAt L ctx sti ari csi ⋆ _) ml)).1
                        refine hJm () mM ⟨st1, ar1, cs1, acc1, baseE, accExp + basePow, basePow,
                          CaStep.trans hStepI hStepM, hwfA1,
                          caElemWf_mono_ctx hStepM.2.2.2.2.1 hwfB,
                          fun hsx => ⟨hscA1 (hscAB hsx).1 (hscAB hsx).2,
                            by rw [caFieldScale_mono hwfi hStepM.2.2.2.2.1 hwfB]
                               exact (hscAB hsx).2⟩,
                          by have hdiv : exp.toNat = 2 * (exp.toNat / 2) + 1 := by omega
                             rw [hdiv, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 (exp.toNat / 2),
                               Nat.mul_assoc] at hExpEq
                             omega,
                          fun hsx z hz => ⟨by
                            have hcomp : CaFieldCompatible csi (caElemFieldIdx accE)
                                (caElemFieldIdx baseE) := Or.inr (Or.inr (Or.inr (hscAB hsx)))
                            have hm := (hDenM hcomp).1 _ _ (hDenAB hsx z hz).1 (hDenAB hsx z hz).2
                            rw [← caComplexPow_add] at hm; exact hm,
                            caDen_mono_ctx hwfi hStepM.2.2.2.2.1 (hDenAB hsx z hz).2⟩,
                          fun hsp => ⟨(hSpAB hsp).1, fun _ => hSpM (Or.inr (hSpAB hsp).1)⟩,
                          by framecalc using hBase1⟩
                      · subst h0m; fbranch _hm hbadm
                        · have hBase1 := sep_mono (P' := CaFullAt st1 base baseE)
                            (fun _ h => CaFullAt.mono hStepM.2.1 h)
                            (by framecalc using hmM : (CaFullAt sti base baseE ⋆ _) mM)
                          obtain ⟨arF, harF, hExtF, hCF⟩ := ca_retire_slot_fullAt hStepM.2.2.1
                            (by framecalc using hBase1 :
                              (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullSlot acc ⋆
                                CaFullAt st1 base baseE ⋆ (CaFullSlot res ⋆ R)) mM)
                          have hStepF := CaStep.trans hStepI
                            ⟨hStepM.1, hStepM.2.1, harF,
                              ArenaState.Extends.trans hStepM.2.2.2.1 hExtF,
                              hStepM.2.2.2.2.1, hStepM.2.2.2.2.2.1, hStepM.2.2.2.2.2.2⟩
                          exact (hQ 0#64 st1 arF cs1 (.rat 0) mM (Or.inl rfl) hStepF).2 rfl
                            (by framecalc using hCF)
                        · exact absurd rfl hbadm
                    · have hMod0 : exp.toNat % 2 = 0 := (bv64_and1_eq_zero_iff exp).mp hEven
                      refine hJm () ml ⟨sti, ari, csi, accE, baseE, accExp, basePow, hStepI, hwfA,
                        hwfB, hscAB,
                        (by have hdiv : exp.toNat = 2 * (exp.toNat / 2) := by omega
                            rw [hdiv, Nat.mul_comm 2 (exp.toNat / 2), Nat.mul_assoc] at hExpEq
                            exact hExpEq),
                        hDenAB, hSpAB, hml⟩)
              · subst hExpZ
                have hAccEq : accExp = e.toNat := by
                  simp only [show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_mul,
                    Nat.add_zero] at hExpEq
                  exact hExpEq
                have hPreFin := sep_mono
                  (P' := CaUnaryPre L sti csi res acc accE
                    (CaFullAt sti acc accE ⋆ (CaFullAt sti base baseE ⋆ R)))
                  (fun _ h => ca_fullSlot_fullAt_to_unaryPre h)
                  (by framecalc using hml :
                    ((CaFullSlot res ⋆ CaFullAt sti acc accE ⋆ (CaFullAt sti base baseE ⋆ R)) ⋆
                      CaCtxFullAt L ctx sti ari csi) ml)
                refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
                refine Or.inl ⟨L, sti, ari, csi, accE,
                  CaFullAt sti acc accE ⋆ (CaFullAt sti base baseE ⋆ R),
                  hStepI.1, hStepI.2.2.1, hwfA, by framecalc using hPreFin,
                  fun rcF arF mF hrcF harF hExtF => ?_⟩
                dsimp only; refine ⟨fun h1f hmF => ?_, fun h0f hmF => ?_⟩
                · subst h1f; wp_unfold
                  obtain ⟨arF2, harF2, hExtF2, hCF2⟩ := ca_retire_two_fullAt harF
                    (by framecalc using hmF :
                      (CaCtxFullAt L ctx sti arF csi ⋆ CaFullAt sti acc accE ⋆
                        CaFullAt sti base baseE ⋆ (CaFullAt sti res accE ⋆ R)) mF)
                  have hStepF := CaStep.trans hStepI
                    ⟨hStepI.1, PoolState.Extends.refl sti, harF2,
                      ArenaState.Extends.trans hExtF hExtF2, CaCtxState.Extends.refl csi, id, id⟩
                  exact (hQ 1#64 sti arF2 csi accE mF (Or.inr rfl) hStepF).1 rfl hwfA
                    (fun hsx => (hscAB hsx).1)
                    (fun hsx z hz => by rw [← hAccEq]; exact (hDenAB hsx z hz).1)
                    (fun heNe hsp => (hSpAB hsp).2 (by
                      rw [hAccEq]; cases h : e.toNat with
                      | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) heNe
                      | succ _ => exact Nat.zero_lt_succ _))
                    (by framecalc using hCF2)
                · subst h0f; wp_unfold
                  obtain ⟨arF2, harF2, hExtF2, hCF2⟩ := ca_retire_two_fullAt harF
                    (by framecalc using hmF :
                      (CaCtxFullAt L ctx sti arF csi ⋆ CaFullAt sti acc accE ⋆
                        CaFullAt sti base baseE ⋆ (CaFullSlot res ⋆ R)) mF)
                  have hStepF := CaStep.trans hStepI
                    ⟨hStepI.1, PoolState.Extends.refl sti, harF2,
                      ArenaState.Extends.trans hExtF hExtF2, CaCtxState.Extends.refl csi, id, id⟩
                  exact (hQ 0#64 sti arF2 csi (.rat 0) mF (Or.inl rfl) hStepF).2 rfl
                    (by framecalc using hCF2)
            · wp_unfold
              refine hJ e m4 ⟨st, ar4, cs, .rat 1, xv, 0, 1,
                ⟨hst, PoolState.Extends.refl st, har4, hExt14, CaCtxState.Extends.refl cs, id, id⟩,
                trivial, hxwf, fun hsx => ⟨caFieldScale_zeroA hwf0, hsx⟩, by omega,
                fun _ z hz => ⟨by simp [caDen, caComplexPow, CReal.ofRat_one],
                  by have h1p : caComplexPow z 1 = z := by
                       rcases z with ⟨zx, zy⟩; simp only [caComplexPow, CComplex.cMul]
                       apply Prod.ext <;> grind
                     rw [h1p]; exact hz⟩,
                fun hsp => ⟨hsp, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩,
                by framecalc using hSl4⟩
          · subst h0c; fbranch _hc hbadc
            · have hSl4 := sep_mono (P' := CaFullSlot res ⋆ (CaFullAt st acc (.rat 1) ⋆ R))
                (fun _ h => caUnaryPre_to_slot h)
                (by framecalc using hm4 :
                  (CaUnaryPre L st cs res x xv (CaFullAt st acc (.rat 1) ⋆ R) ⋆ _) m4)
              obtain ⟨ar5, har5, hExt5, hC5⟩ := ca_retire_slot_fullAt har4
                (by framecalc using hSl4 :
                  (CaCtxFullAt L ctx st ar4 cs ⋆ CaFullSlot base ⋆ CaFullAt st acc (.rat 1) ⋆
                    (CaFullSlot res ⋆ R)) m4)
              have hStep0 : CaStep st st ar ar5 cs cs :=
                ⟨hst, PoolState.Extends.refl st, har5, ArenaState.Extends.trans hExt14 hExt5,
                  CaCtxState.Extends.refl cs, id, id⟩
              exact (hQ 0#64 st ar5 cs (.rat 0) m4 (Or.inl rfl) hStep0).2 rfl
                (by framecalc using hC5)
            · exact absurd rfl hbadc

theorem ca_pow_si_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hPowUi : Γ.Has "ca_pow_ui" caPowUiFullSpec)
    (hInv : Γ.Has "ca_inv" caInvFullSpec) :
    ∀ xs m Q X, caPowSiFullSpec xs m Q X → Func.wp Γ ca_pow_si.body xs m Q X := by
  rintro ⟨ctx, res, x, e, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, xv, R, hst, har, hxwf, hm, hQ⟩
  dsimp only [Func.wp, ca_pow_si, ca_pow_si_body]
  fbranch hGe0 hLt0
  · have heNatEq : e.toInt.toNat = e.toNat := by
      have h0 := BitVec.toInt_eq_toNat_cond e
      split at h0 <;> omega
    refine wp_call_spec hPowUi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar, cs, xv, R, hst, har, hxwf, hm, fun rc st1 ar1 cs1 xr m1 hrc hStep1 => ?_⟩
    dsimp only; refine ⟨fun h1 hxrwf hsc hden _ hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; wp_unfold
      exact (hQ 1#64 st1 ar1 cs1 xr m1 (Or.inr rfl) hStep1).1 rfl hxrwf hsc
        (fun hsx z hz _ => Or.inl (by
          have hzpow : caZPow z e.toInt = caComplexPow z e.toNat := by
            simp only [caZPow, hGe0, ↓reduceIte, heNatEq]
          rw [hzpow]; exact hden hsx z hz)) hm1
    · subst h0; wp_unfold
      exact (hQ 0#64 st1 ar1 cs1 (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1
  · obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m)
      (R := CaUnaryPre L st cs res x xv R) (by framecalc using hm)
    wp_unfold
    refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
      L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, FA ⋆ CaUnaryPre L st cs res x xv R, har, by framecalc using hSpA,
      fun tmp m1 hA => ?_⟩
    dsimp only
    rcases hA with ⟨rfl, hm1⟩ | ⟨_, hne0, _, har1, hExt1, hm1⟩
    · fbranch _h hbad
      · have hCtx1 := hReA ar (CaUnaryPre L st cs res x xv R) m1 (by framecalc using hm1)
        have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
          (by framecalc using hCtx1 : (CaUnaryPre L st cs res x xv R ⋆ _) m1)
        exact (hQ 0#64 st ar cs (.rat 0) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
          (by framecalc using hSl)
      · exact absurd rfl hbad
    · fbranch hbad _h; · exact absurd hbad hne0
      have hCtx1 := hReA _ (region tmp 144 ⋆ CaUnaryPre L st cs res x xv R) m1
        (by framecalc using hm1)
      have hTSl := sep_mono (P' := CaFullSlot tmp) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using hCtx1 : (region tmp 144 ⋆ _) m1)
      have hPrePow := caUnaryPre_with_slot_to_unary_temp (m := m1) (by framecalc using hTSl)
      refine wp_call_spec hPowUi ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ar.bump 144, cs, xv, CaUnaryPre L st cs res x xv R, hst, har1, hxwf,
        hPrePow, fun rc1 st1 ar1 cs1 tv m2 hrc1 hStep1 => ?_⟩
      dsimp only; refine ⟨fun h1 htvwf htvsc htvden _ hm2 => ?_, fun h0 hm2 => ?_⟩
      · subst h1; fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
        have hU1 := sep_mono (P' := CaUnaryPre L st1 cs1 res x xv R)
          (fun _ h => caUnaryPre_monoA hStep1.2.1 hStep1.2.2.2.2.1 h)
          (by framecalc using hm2 : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
        have hPreInv := sep_mono
          (P' := CaUnaryPre L st1 cs1 res tmp tv (CaFullAt st1 tmp tv ⋆ R))
          (fun _ h => caUnaryPre_replace_x_with_temp h)
          (by framecalc using hU1 :
            ((CaFullAt st1 tmp tv ⋆ CaUnaryPre L st1 cs1 res x xv R) ⋆ _) m2)
        refine wp_call_spec hInv ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st1, ar1, cs1, tv, CaFullAt st1 tmp tv ⋆ R, hStep1.1, hStep1.2.2.1, htvwf,
          by framecalc using hPreInv, fun rc2 st2 ar2 cs2 xr m3 hrc2 hStep2 => ?_⟩
        dsimp only; refine ⟨fun h1' hxrwf hsc _ _ hsem _ hm3 => ?_, fun h0' hm3 => ?_⟩
        · subst h1'; wp_unfold
          have hT2 := sep_mono (P' := CaFullAt st2 tmp tv) (fun _ h => CaFullAt.mono hStep2.2.1 h)
            (by framecalc using hm3 : (CaFullAt st1 tmp tv ⋆ _) m3)
          obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
            (by framecalc using hT2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
              CaFullAt st2 tmp tv ⋆ (CaFullAt st2 res xr ⋆ R)) m3)
          have hStepAll := CaStep.trans ⟨hStep1.1, hStep1.2.1, hStep1.2.2.1,
            ArenaState.Extends.trans hExt1 hStep1.2.2.2.1,
            hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩
            ⟨hStep2.1, hStep2.2.1, har3, ArenaState.Extends.trans hStep2.2.2.2.1 hExt3,
              hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
          exact (hQ 1#64 st2 ar3 cs2 xr m3 (Or.inr rfl) hStepAll).1 rfl hxrwf
            (fun hsx => hsc (htvsc hsx))
            (fun hsx z hz hzne => by
              have hzn := hzne hLt0
              have htvd := htvden hsx z hz
              rw [show (0 - e : BitVec 64) = 0#64 - e from rfl, bv64_neg_toNat_of_neg hLt0] at htvd
              have hneP := caComplexPow_ne_zero hzn (-e.toInt).toNat
              rcases (hsem (htvsc hsx)).1 _ htvd hneP with hok | hsp
              · left
                have hzpow : caZPow z e.toInt = caComplexInv (caComplexPow z (-e.toInt).toNat) := by
                  simp only [caZPow, show ¬(0 ≤ e.toInt) by omega, ↓reduceIte]
                rw [hzpow]; exact hok
              · exact Or.inr ⟨hLt0, hsp⟩)
            (by framecalc using hm3')
        · subst h0'; wp_unfold
          have hT2 := sep_mono (P' := CaFullAt st2 tmp tv) (fun _ h => CaFullAt.mono hStep2.2.1 h)
            (by framecalc using hm3 : (CaFullAt st1 tmp tv ⋆ _) m3)
          obtain ⟨ar3, har3, hExt3, hm3'⟩ := caCtxFullAt_retire_fullAtA hStep2.2.2.1
            (by framecalc using hT2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
              CaFullAt st2 tmp tv ⋆ (CaFullSlot res ⋆ R)) m3)
          have hStepAll := CaStep.trans ⟨hStep1.1, hStep1.2.1, hStep1.2.2.1,
            ArenaState.Extends.trans hExt1 hStep1.2.2.2.1,
            hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩
            ⟨hStep2.1, hStep2.2.1, har3, ArenaState.Extends.trans hStep2.2.2.2.1 hExt3,
              hStep2.2.2.2.2.1, hStep2.2.2.2.2.2.1, hStep2.2.2.2.2.2.2⟩
          exact (hQ 0#64 st2 ar3 cs2 (.rat 0) m3 (Or.inl rfl) hStepAll).2 rfl
            (by framecalc using hm3')
      · subst h0; fbranch _h0 hbad0
        · obtain ⟨ar2, har2, hExt2, hm2'⟩ := caCtxFullAt_retire_fullSlotA hStep1.2.2.1
            (by framecalc using hm2 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullSlot tmp ⋆ _) m2)
          have hSl := sep_mono (P' := CaFullSlot res ⋆ R) (fun _ h => caUnaryPre_to_slot h)
            (by framecalc using hm2' : (CaUnaryPre L st cs res x xv R ⋆ _) m2)
          have hStep0 : CaStep st st1 ar ar2 cs cs1 :=
            ⟨hStep1.1, hStep1.2.1, har2,
              ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hStep1.2.2.2.1 hExt2),
              hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩
          exact (hQ 0#64 st1 ar2 cs1 (.rat 0) m2 (Or.inl rfl) hStep0).2 rfl (by framecalc using hSl)
        · exact absurd rfl hbad0

end

end LeanQbe.T.Examples.Flint.Proofs
