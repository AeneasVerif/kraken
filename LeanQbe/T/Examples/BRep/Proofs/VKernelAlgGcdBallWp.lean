/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgDivWp
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# GCD & Certified Dyadic-Ball Sign Filter WPs (`BRep/Proofs/VKernelAlgGcdBallWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. Shared `Prefix12` / `Poly1Buf` framing & normalization helpers.
2. `brep_vkalg_bi_gcd_wp` (exact non-negative Euclidean GCD with 2-limb `u64` fast path).
3. `brep_vkalg_ball_eval_poly1_wp` (certified dyadic-ball Horner sign filter over `CReal`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Prefix-12, Poly1-Array-Trim, & Ball Helpers -/

private structure VkBallHide (P : Prop) : Prop where
  val : P

private theorem vk_ball_hide_intro {P : Prop} (h : P) : VkBallHide P := ⟨h⟩

private theorem vk_ball_hide_elim {P : Prop} (h : VkBallHide P) : P := h.val

public theorem vkAlg_prefix12_open4 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
     VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
     VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
     VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ R) m := by
  have h1 := vkAlgArenaPrefixAt_split (k1 := 4) (k2 := 8) hm
  have h2 := vkAlgWordSlots_split_sep (n := 32) 4 (by omega)
    (fperm% h1 : (VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 (32 * 4)) 32 ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat] at h2
  have h3 := vkAlgWordSlots_split_sep (n := 28) 4 (by omega)
    (fperm% h2 : (VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 160) 28 ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat] at h3
  have h4 := vkAlgWordSlots_split_sep (n := 24) 4 (by omega)
    (fperm% h3 : (VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 192) 24 ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat] at h4
  have h5 := vkAlgWordSlots_split_sep (n := 20) 4 (by omega)
    (fperm% h4 : (VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 224) 20 ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat] at h5
  change (VkAlgNumSlot (tmpPtr + 224#64) ⋆ VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
    (VkAlgNumSlot (tmpPtr + 192#64) ⋆ (VkAlgNumSlot (tmpPtr + 160#64) ⋆
      (VkAlgNumSlot (tmpPtr + 128#64) ⋆
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ R))))) m at h5
  exact fperm% h5

public theorem vkAlg_prefix12_close4 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
           VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
           VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
           VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m := by
  have j5 : (VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 224) 20 ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ VkAlgNumSlot (tmpPtr + 128#64) ⋆
       VkAlgNumSlot (tmpPtr + 160#64) ⋆ VkAlgNumSlot (tmpPtr + 192#64) ⋆ R)) m := by
    apply vkAlgWordSlots_join_sep (n := 20) 4 (by omega)
    rw [vkAlg_bv64_add_ofNat]; exact fperm% [VkAlgNumSlot] hm
  have j4 : (VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 192) 24 ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ VkAlgNumSlot (tmpPtr + 128#64) ⋆
       VkAlgNumSlot (tmpPtr + 160#64) ⋆ R)) m := by
    apply vkAlgWordSlots_join_sep (n := 24) 4 (by omega)
    rw [vkAlg_bv64_add_ofNat]; exact fperm% [VkAlgNumSlot] j5
  have j3 : (VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 160) 28 ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ VkAlgNumSlot (tmpPtr + 128#64) ⋆ R)) m :=
    by apply vkAlgWordSlots_join_sep (n := 28) 4 (by omega)
       rw [vkAlg_bv64_add_ofNat]; exact fperm% [VkAlgNumSlot] j4
  have j2 : (VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 128) 32 ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ R)) m := by
    apply vkAlgWordSlots_join_sep (n := 32) 4 (by omega)
    rw [vkAlg_bv64_add_ofNat]; exact fperm% [VkAlgNumSlot] j3
  exact vkAlgArenaPrefixAt_join (k1 := 4) (k2 := 8) (fperm% j2)

public theorem vkAlgNumArrayAt_split_take {p : BitVec 64} {xs : List VkAlgNumModel} {k : Nat}
    (hk : k ≤ xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumArrayAt p xs ⋆ R) m) :
    (VkAlgNumArrayAt p (xs.take k) ⋆
     VkAlgWordSlots (p + BitVec.ofNat 64 (32 * k)) (4 * (xs.length - k)) ⋆ R) m := by
  obtain ⟨mA, mR, hu, hdj, ⟨hbd, harr⟩, hR⟩ := sep_iff.mp hm
  have hEq : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  rw [hEq, List.flatMap_append, array64_append, vkAlgNumWords_flatMap_length,
    List.length_take, Nat.min_eq_left hk, show 8 * (4 * k) = 32 * k by omega] at harr
  obtain ⟨m1, m2, hu1, hdj1, h1, h2⟩ := sep_iff.mp harr
  have hbdTk : ∀ y ∈ xs.take k,
      y.off < 2 ^ 64 ∧ y.len < 2 ^ 64 ∧ y.neg < 2 ^ 64 ∧ y.pad < 2 ^ 64 :=
    fun y hy => hbd y (List.mem_of_mem_take hy)
  have hW : VkAlgWordSlots (p + BitVec.ofNat 64 (32 * k)) (4 * (xs.length - k)) m2 :=
    ⟨(xs.drop k).flatMap vkAlgNumWords,
      by rw [vkAlgNumWords_flatMap_length, List.length_drop], h2⟩
  have hFull : ((VkAlgNumArrayAt p (xs.take k) ⋆
      VkAlgWordSlots (p + BitVec.ofNat 64 (32 * k)) (4 * (xs.length - k))) ⋆ R) m :=
    sep_iff.mpr ⟨mA, mR, hu, hdj, sep_iff.mpr ⟨m1, m2, hu1, hdj1, ⟨hbdTk, h1⟩, hW⟩, hR⟩
  exact fperm% hFull

public theorem vkAlgPoly1BufSlot_pack {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {xs : List VkAlgNumModel} {dlen : Nat} {pad : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hCap : outCap ≤ vkAlgMaxPoly1Len) (hDle : dlen ≤ xs.length) (hXle : xs.length ≤ outCap)
    (hIn : ∀ n ∈ xs.take dlen, VkAlgNumInArena st n)
    (hTop : ∀ h : 0 < dlen, 0 < ((xs.take dlen)[dlen - 1]'(by simp; omega)).len)
    (hm : (array64 outPtr [outCPtr, BitVec.ofNat 64 dlen, BitVec.ofNat 64 outCap, pad] ⋆
           VkAlgNumArrayAt outCPtr xs ⋆
           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * xs.length))
             (4 * (outCap - xs.length)) ⋆ R) m) :
    (VkAlgPoly1BufAt outPtr outCPtr outCap st (xs.take dlen) ⋆ R) m := by
  have hSp := vkAlgNumArrayAt_split_take hDle (fperm% hm : (VkAlgNumArrayAt outCPtr xs ⋆ _) m)
  have hTail : (VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * dlen)) (4 * (outCap - dlen)) ⋆
      (array64 outPtr [outCPtr, BitVec.ofNat 64 dlen, BitVec.ofNat 64 outCap, pad] ⋆
       VkAlgNumArrayAt outCPtr (xs.take dlen) ⋆ R)) m := by
    apply vkAlgWordSlots_join_sep (n := 4 * (outCap - dlen)) (4 * (xs.length - dlen)) (by omega)
    rw [vkAlg_bv64_add_ofNat,
      show 32 * dlen + 8 * (4 * (xs.length - dlen)) = 32 * xs.length by omega,
      show 4 * (outCap - dlen) - 4 * (xs.length - dlen) = 4 * (outCap - xs.length) by omega]
    exact fperm% hSp
  have hLenTk : (xs.take dlen).length = dlen := by simp; omega
  have hmA : ((array64 outPtr [outCPtr, BitVec.ofNat 64 (xs.take dlen).length,
      BitVec.ofNat 64 outCap, pad] ⋆
      VkAlgNumArrayAt outCPtr (xs.take dlen) ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (xs.take dlen).length))
        (4 * (outCap - (xs.take dlen).length))) ⋆ R) m := by
    rw [hLenTk]; exact fperm% hTail
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hmA
  exact sep_iff.mpr ⟨m1, m2, hu, hdj,
    ⟨by omega, hCap, hIn, fun h => by
      have h1 := hTop (by rwa [hLenTk] at h)
      simpa [hLenTk] using h1, pad, h1⟩, h2⟩

public theorem vkAlgPoly1BufSlot_repack {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {xs : List VkAlgNumModel} {lenBv pad : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hCap : outCap ≤ vkAlgMaxPoly1Len) (hXle : xs.length ≤ outCap)
    (hm : (array64 outPtr [outCPtr, lenBv, BitVec.ofNat 64 outCap, pad] ⋆
           VkAlgNumArrayAt outCPtr xs ⋆
           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * xs.length))
             (4 * (outCap - xs.length)) ⋆ R) m) :
    (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m := by
  have hW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt outCPtr xs ⋆ _) m)
  have hJ : (VkAlgWordSlots outCPtr (4 * outCap) ⋆
      (array64 outPtr [outCPtr, lenBv, BitVec.ofNat 64 outCap, pad] ⋆ R)) m := by
    apply vkAlgWordSlots_join_sep (n := 4 * outCap) (4 * xs.length) (by omega)
    rw [show 8 * (4 * xs.length) = 32 * xs.length by omega,
      show 4 * outCap - 4 * xs.length = 4 * (outCap - xs.length) by omega]
    exact fperm% hW
  have hmA : ((array64 outPtr [outCPtr, lenBv, BitVec.ofNat 64 outCap, pad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap)) ⋆ R) m := by fperm hJ
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hmA
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨hCap, lenBv, pad, h1⟩, h2⟩

public theorem vkAlgPoly1Norm_eq_take {cs : List Int} {dlen : Nat} (hle : dlen ≤ cs.length)
    (hZero : ∀ i, dlen ≤ i → (hi : i < cs.length) → cs[i]'hi = 0)
    (hTop : (hp : 0 < dlen) → cs[dlen - 1]'(by omega) ≠ 0) :
    vkAlgPoly1Norm cs = cs.take dlen := by
  unfold vkAlgPoly1Norm
  have hEq : cs = cs.take dlen ++ cs.drop dlen := (List.take_append_drop dlen cs).symm
  conv => lhs; rw [hEq, List.reverse_append]
  have hDrop0 : ∀ x ∈ (cs.drop dlen).reverse, (x == 0) = true := by
    intro x hx; rw [List.mem_reverse] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_drop] at hj
    simp only [List.getElem_drop, beq_iff_eq]
    exact hZero (dlen + j) (by omega) (by omega)
  have hDwApp : ∀ (l1 l2 : List Int), (∀ x ∈ l1, (x == 0) = true) →
      (l1 ++ l2).dropWhile (· == 0) = l2.dropWhile (· == 0) := by
    intro l1 l2 h1; induction l1 with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.cons_append, List.dropWhile_cons, h1 a (List.mem_cons_self ..)]
      exact ih fun y hy => h1 y (List.mem_cons_of_mem a hy)
  rw [hDwApp _ _ hDrop0]
  cases h : (cs.take dlen).reverse with
  | nil =>
    have hNil : cs.take dlen = [] := by
      have := congrArg List.reverse h; simpa using this
    rw [hNil]; rfl
  | cons a rest =>
    have hPos : 0 < dlen := Nat.pos_of_ne_zero fun hd0 => by subst hd0; simp at h
    have haNe : a ≠ 0 := by
      have h0 := congrArg (fun l => l[0]?) h
      simp only [List.getElem?_cons_zero] at h0
      have hLast : (cs.take dlen).reverse[0]? = some (cs[dlen - 1]'(by omega)) := by
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
        simp only [List.length_take, Nat.min_eq_left hle, Nat.sub_zero, List.getElem_take]
      rw [hLast] at h0; cases h0; exact hTop hPos
    have hBeqF : (a == 0) = false := beq_false_of_ne haNe
    have hDw : List.dropWhile (fun x => x == 0) (a :: rest) = a :: rest := by
      simp [List.dropWhile, hBeqF]
    rw [hDw, ← h, List.reverse_reverse]

public theorem vkAlgNumSlot_store_steps {p : BitVec 64} (n : VkAlgNumModel)
    (hoff : n.off < 2 ^ 64) (hlen : n.len < 2 ^ 64)
    (hneg : n.neg < 2 ^ 64) (hpad : n.pad < 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgNumSlot p ⋆ F) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 n.off)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 n.len)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 n.neg)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 n.pad)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (∃ Q1 : Mem 64 → Prop, (Q1 ⋆ F) m1) ∧
    (∃ Q2 : Mem 64 → Prop, (Q2 ⋆ F) m2) ∧
    (∃ Q3 : Mem 64 → Prop, (Q3 ⋆ F) m3) ∧
    (VkAlgNumAt p n ⋆ F) m4 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hws, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [vkAlg_array64_four_eq] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) ⋆ F) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofNat 64 n.off) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofNat 64 n.len)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofNat 64 n.neg)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofNat 64 n.pad)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ⟨_, fperm% m1⟩, ⟨_, fperm% m2⟩, ⟨_, fperm% m3⟩, ?_⟩
    have hmA : (array64 p (vkAlgNumWords n) ⋆ F)
        (storeMem (storeMem (storeMem (storeMem m i64 p (BitVec.ofNat 64 n.off))
          i64 (p + 8#64) (BitVec.ofNat 64 n.len))
          i64 (p + 16#64) (BitVec.ofNat 64 n.neg))
          i64 (p + 24#64) (BitVec.ofNat 64 n.pad)) := by
      unfold vkAlgNumWords; rw [vkAlg_array64_four_eq]; exact fperm% m4
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hmA
    exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hoff, hlen, hneg, hpad, hA'⟩, hB'⟩

public theorem vkAlg_store_u64_1_wf {st : VkAlgArenaState} {v : Nat}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) (hPos : 0 < v) (hLt32 : v < 2 ^ 32) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len v, st.len + 1, st.cap⟩
    let rv : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 rv ∧
    vkAlgLimbsVal (vkAlgNumSlice st1.limbs rv) = v := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hLLen := hWf.2.2.1; have hBd := hWf.2.2.2
  have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  let st1 : VkAlgArenaState := ⟨st.limbs.set st.len v, st.len + 1, st.cap⟩
  let rv : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
  have hWf1 : st1.Wf := ⟨by dsimp [st1]; omega, hCap, by simp [st1, hLLen], fun i hi => by
    dsimp [st1] at hi ⊢; by_cases hlt : i < st.len
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
        Option.getD_some, List.getElem_set_ne (by omega)]
      have := hBd i hlt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        at this
    · have hiE : i = st.len := by omega
      subst hiE; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
        Option.getD_some, List.getElem_set_self]; omega⟩
  have hExt1 : st.Extends st1 := ⟨rfl, by dsimp [st1]; omega, fun i hi => by
    dsimp [st1]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
      Option.getD_some, List.getElem_set_ne (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
  have hInV : VkAlgNumInArena st1 rv :=
    ⟨by dsimp [rv, st1]; omega, vkAlgNumWf_mk (by simp [st1, hLLen]; omega)
      (by simp [st1, hLLen]; omega) (by omega) (fun h => by omega)
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; rw [Nat.add_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [st1, hLLen]; omega), Option.getD_some]
        dsimp [st1]; rw [List.getElem_set_self]; omega)
      (fun _ => by
        rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [st1, hLLen]; omega), Option.getD_some]
        dsimp [st1]; rw [List.getElem_set_self]; exact hPos)⟩
  have hSl : vkAlgNumSlice st1.limbs rv = [v] := by
    apply List.ext_getElem
    · rw [vkAlgNumSlice_length hInV.2.1 hInV.2.2.1]; rfl
    · intro k hk1 hk2
      have hk0 : k = 0 := by simp at hk2; omega
      subst hk0
      have hg := vkAlgNumSlice_getD hInV.2.1 hInV.2.2.1 (k := 0) (by dsimp [rv]; omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some,
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by dsimp [st1, rv]; simp [hLLen]; omega),
        Option.getD_some] at hg
      dsimp [st1, rv] at hg
      have hg' : (vkAlgNumSlice (st.limbs.set st.len v) { off := st.len, len := 1, neg := 0 })[0] =
          (st.limbs.set st.len v)[st.len]'(by simp [hLLen]; omega) := by
        simpa only [Nat.add_zero] using hg
      rw [List.getElem_set_self] at hg'; simpa using hg'
  exact ⟨hWf1, hExt1, hInV, by rw [hSl]; simp [vkAlgLimbsVal]⟩

/-! ## 2. Function 7: `brep_vkalg_bi_gcd_wp` -/

private theorem vk_gcd_two_limbs_val {limbs : List Nat} {u : VkAlgNumModel}
    (hWf : VkAlgNumWf limbs u) (hPos : 0 < u.len) (_hLe2 : u.len ≤ 2) :
    (u.len = 1 → vkAlgLimbsVal (vkAlgNumSlice limbs u) = limbs.getD u.off 0) ∧
    (u.len = 2 →
      (BitVec.ofNat 64 (limbs.getD u.off 0) |||
       (BitVec.ofNat 64 (limbs.getD (u.off + 1) 0) <<< 32)).toNat =
      vkAlgLimbsVal (vkAlgNumSlice limbs u)) := by
  have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  have h0Bd : limbs.getD u.off 0 < 2 ^ 32 := by
    have := hWf.2.2.2.2.1 0 hPos; simpa [hBaseV] using this
  constructor
  · intro h1
    have hSl : vkAlgNumSlice limbs u = [limbs.getD u.off 0] := by
      apply List.ext_getElem
      · rw [vkAlgNumSlice_length hWf.1 hWf.2.1, h1]; rfl
      · intro k hk1 hk2
        have hk0 : k = 0 := by simp at hk2; omega
        subst hk0
        have hg := vkAlgNumSlice_getD hWf.1 hWf.2.1 (k := 0) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at hg
        simpa using hg
    rw [hSl]; simp [vkAlgLimbsVal]
  · intro h2
    have h1Bd : limbs.getD (u.off + 1) 0 < 2 ^ 32 := by
      have := hWf.2.2.2.2.1 1 (by omega); simpa [hBaseV] using this
    have hSl : vkAlgNumSlice limbs u = [limbs.getD u.off 0, limbs.getD (u.off + 1) 0] := by
      apply List.ext_getElem
      · rw [vkAlgNumSlice_length hWf.1 hWf.2.1, h2]; rfl
      · intro k hk1 hk2
        have hkLt : k < 2 := by simp at hk2; omega
        have hg := vkAlgNumSlice_getD hWf.1 hWf.2.1 (k := k) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at hg
        by_cases hk0 : k = 0
        · subst hk0; simpa using hg
        · have hk1' : k = 1 := by omega
          subst hk1'; simpa using hg
    rw [hSl]; simp only [vkAlgLimbsVal, Nat.mul_zero, Nat.add_zero, hBaseV]
    have hSh : (BitVec.ofNat 64 (limbs.getD (u.off + 1) 0) <<< 32).toNat =
        limbs.getD (u.off + 1) 0 * 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, vkAlg_bv64_ofNat_toNat (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_or, vkAlg_bv64_ofNat_toNat (by omega), hSh,
      vkAlg_nat_or_eq_add_lt (k := 32) h0Bd (by rw [Nat.mul_mod_left])]
    omega

private theorem vk_gcd_store_u64_2 {st : VkAlgArenaState} {g : BitVec 64}
    (hWf : st.Wf) (hFit : 2 ≤ st.cap - st.len) (hHiPos : 0 < g.toNat / 2 ^ 32) :
    let lo := g.toNat % 2 ^ 32
    let hi := g.toNat / 2 ^ 32
    let st2 : VkAlgArenaState := ⟨(st.limbs.set st.len lo).set (st.len + 1) hi, st.len + 2, st.cap⟩
    let rg : VkAlgNumModel := ⟨st.len, 2, 0, 0⟩
    st2.Wf ∧ st.Extends st2 ∧ VkAlgNumInArena st2 rg ∧
    vkAlgLimbsVal (vkAlgNumSlice st2.limbs rg) = g.toNat := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hLLen := hWf.2.2.1; have hBd := hWf.2.2.2
  have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  have hgLt : g.toNat < 2 ^ 64 := g.isLt
  let lo := g.toNat % 2 ^ 32
  let hi := g.toNat / 2 ^ 32
  let st2 : VkAlgArenaState := ⟨(st.limbs.set st.len lo).set (st.len + 1) hi, st.len + 2, st.cap⟩
  let rg : VkAlgNumModel := ⟨st.len, 2, 0, 0⟩
  have hLoLt : lo < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hHiLt : hi < 2 ^ 32 := by dsimp [hi]; omega
  have hWf2 : st2.Wf := ⟨by dsimp [st2]; omega, hCap, by simp [st2, hLLen], fun i hiI => by
    dsimp [st2] at hiI ⊢; by_cases hlt : i < st.len
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
        Option.getD_some, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      have := hBd i hlt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        at this
    · by_cases h0 : i = st.len
      · subst h0; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
          Option.getD_some, List.getElem_set_ne (by omega), List.getElem_set_self]; omega
      · have h1 : i = st.len + 1 := by omega
        subst h1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
          Option.getD_some, List.getElem_set_self]; omega⟩
  have hExt2 : st.Extends st2 := ⟨rfl, by dsimp [st2]; omega, fun i hiI => by
    dsimp [st2]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
      Option.getD_some, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
  have hInG : VkAlgNumInArena st2 rg :=
    ⟨by dsimp [rg, st2]; omega, vkAlgNumWf_mk (by simp [st2, hLLen]; omega)
      (by simp [st2, hLLen]; omega) (by omega) (fun h => by omega)
      (fun k hk => by
        by_cases hk0 : k = 0
        · subst hk0; rw [Nat.add_zero, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by dsimp [st2]; simp [hLLen]; omega), Option.getD_some]
          dsimp [st2]; rw [List.getElem_set_ne (by omega), List.getElem_set_self]; omega
        · have hk1 : k = 1 := by omega
          subst hk1; rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by dsimp [st2]; simp [hLLen]; omega), Option.getD_some]
          dsimp [st2]; rw [List.getElem_set_self]; omega)
      (fun _ => by
        rw [show st.len + 2 - 1 = st.len + 1 by omega, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by dsimp [st2]; simp [hLLen]; omega), Option.getD_some]
        dsimp [st2]; rw [List.getElem_set_self]; exact hHiPos)⟩
  have hVal : vkAlgLimbsVal (vkAlgNumSlice st2.limbs rg) = g.toNat := by
    have hSl : vkAlgNumSlice st2.limbs rg = [lo, hi] := by
      apply List.ext_getElem
      · rw [vkAlgNumSlice_length hInG.2.1 hInG.2.2.1]; rfl
      · intro k hk1 hk2
        have hkLt : k < 2 := by simp at hk2; omega
        have hg := vkAlgNumSlice_getD hInG.2.1 hInG.2.2.1 (k := k) hkLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some,
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by dsimp [st2, rg]; simp [hLLen]; omega),
          Option.getD_some] at hg
        dsimp [st2, rg] at hg
        by_cases hk0 : k = 0
        · subst hk0
          have hg' : (vkAlgNumSlice st2.limbs rg)[0] =
              ((st.limbs.set st.len lo).set (st.len + 1) hi)[st.len]'(by simp [hLLen]; omega) := by
            simpa only [Nat.add_zero] using hg
          rw [List.getElem_set_ne (by omega), List.getElem_set_self] at hg'
          simpa using hg'
        · have hk1' : k = 1 := by omega
          subst hk1'; rw [List.getElem_set_self] at hg; simpa using hg
    rw [hSl]; simp only [vkAlgLimbsVal, Nat.mul_zero, Nat.add_zero, hBaseV]
    dsimp [lo, hi]; omega
  exact ⟨hWf2, hExt2, hInG, hVal⟩

private theorem vk_gcd_divrem_step (va vb q r : Nat) (h : va = q * vb + r) :
    Nat.gcd vb r = Nat.gcd va vb := by
  rw [h, Nat.add_comm, Nat.gcd_comm (r + q * vb), Nat.gcd_add_mul_right_right]

private theorem vk_gcd_close_err {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st' : VkAlgArenaState} {u v : VkAlgNumModel} {mR ml : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkAlgNumAt tmpPtr u ⋆ VkAlgNumAt (tmpPtr + 32#64) v ⋆
           VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆ VkAlgNumSlot outGPtr ⋆ Eq mR) ml) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumSlot outGPtr ⋆ R) ml := by
  have h1 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt tmpPtr u ⋆ _) ml)
  have h2 := vkAlgNumAt_to_slot_sep (fperm% h1 : (VkAlgNumAt (tmpPtr + 32#64) v ⋆ _) ml)
  have h3 := vkAlg_prefix4_close (fperm% h2)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h3 : (_ ⋆ Eq mR) ml))

private theorem vk_gcd_close_ok {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st' : VkAlgArenaState} {u v g : VkAlgNumModel} {mR ml : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           VkAlgNumAt tmpPtr u ⋆ VkAlgNumAt (tmpPtr + 32#64) v ⋆
           VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆ VkAlgNumAt outGPtr g ⋆ Eq mR) ml) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumAt outGPtr g ⋆ R) ml := by
  have h1 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt tmpPtr u ⋆ _) ml)
  have h2 := vkAlgNumAt_to_slot_sep (fperm% h1 : (VkAlgNumAt (tmpPtr + 32#64) v ⋆ _) ml)
  have h3 := vkAlg_prefix4_close (fperm% h2)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h3 : (_ ⋆ Eq mR) ml))

private theorem vk_gcd_store_u64_1_mem {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st' : VkAlgArenaState} {u v : VkAlgNumModel} {gBv : BitVec 64} {mR mN : Mem 64}
    {R : Mem 64 → Prop} (hRm : R mR) (hWf' : st'.Wf) (hFit1 : 1 ≤ st'.cap - st'.len)
    (hPos : 0 < gBv.toNat) (hLt32 : gBv.toNat < 2 ^ 32)
    (hmAr' : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st'.len, BitVec.ofNat 64 st'.cap,
      tmpPtr] ⋆ VkAlgU64ArrayAt limbsPtr st'.limbs ⋆ VkAlgNumAt tmpPtr u ⋆
      VkAlgNumAt (tmpPtr + 32#64) v ⋆ VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆
      VkAlgNumSlot outGPtr ⋆ Eq mR) mN) :
    let st1 : VkAlgArenaState := ⟨st'.limbs.set st'.len gBv.toNat, st'.len + 1, st'.cap⟩
    let rg : VkAlgNumModel := ⟨st'.len, 1, 0, 0⟩
    let m1 := storeMem mN i64 (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64))
      (BitVec.ofNat 64 gBv.toNat)
    let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st'.len + 1))
    let m3 := storeMem m2 i64 outGPtr (BitVec.ofNat 64 st'.len)
    let m4 := storeMem m3 i64 (outGPtr + 8#64) 1#64
    let m5 := storeMem m4 i64 (outGPtr + 16#64) 0#64
    let m6 := storeMem m5 i64 (outGPtr + 24#64) 0#64
    st1.Wf ∧ st'.Extends st1 ∧ VkAlgNumInArena st1 rg ∧
    vkAlgLimbsVal (vkAlgNumSlice st1.limbs rg) = gBv.toNat ∧
    storeOk mN i64 (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧
    storeOk m2 i64 outGPtr ∧ storeOk m3 i64 (outGPtr + 8#64) ∧
    storeOk m4 i64 (outGPtr + 16#64) ∧ storeOk m5 i64 (outGPtr + 24#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 4 ⋆ VkAlgNumAt outGPtr rg ⋆ R) m6 := by
  have hLen' := hWf'.1; have hCap' := hWf'.2.1; have hLLen' := hWf'.2.2.1
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hStLen64' := vkAlg_bv64_ofNat_toNat (n := st'.len) (by omega)
  obtain ⟨hWf1, hExt1, hInG1, hVal1⟩ := vkAlg_store_u64_1_wf hWf' hFit1 hPos hLt32
  obtain ⟨okL0, hmL0⟩ := vkAlgU64ArrayAt_store gBv.toNat (by omega) (i := st'.len) (by omega)
    (fperm% hmAr' : (VkAlgU64ArrayAt limbsPtr st'.limbs ⋆ _) mN)
  rw [show limbsPtr + BitVec.ofNat 64 (8 * st'.len) =
    limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64) by
      rw [vkAlg_bv64_mul8, hStLen64']] at okL0 hmL0
  obtain ⟨okLen, hmLen⟩ := vkAlgArenaLimbsAt_store_len
    (st := ⟨st'.limbs.set st'.len gBv.toNat, st'.len, st'.cap⟩) (st'.len + 1) hWf1 (by fperm hmL0)
  let rg : VkAlgNumModel := ⟨st'.len, 1, 0, 0⟩
  obtain ⟨og0, og1, og2, og3, hmG⟩ := vkAlgNumSlot_store rg (by dsimp [rg]; omega)
    (by dsimp [rg]; omega) (by dsimp [rg]; omega) (by dsimp [rg]; omega)
    (fperm% hmLen : (VkAlgNumSlot outGPtr ⋆ _) _)
  exact ⟨hWf1, hExt1, hInG1, hVal1, okL0, okLen, og0, og1, og2, og3,
    vk_gcd_close_ok hRm (fperm% hmG)⟩

private theorem vk_gcd_store_u64_2_mem {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st' : VkAlgArenaState} {u v : VkAlgNumModel} {gBv : BitVec 64} {mR mN : Mem 64}
    {R : Mem 64 → Prop} (hRm : R mR) (hWf' : st'.Wf) (hFit2 : 2 ≤ st'.cap - st'.len)
    (hHiPos : 0 < gBv.toNat / 2 ^ 32)
    (hmAr' : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st'.len, BitVec.ofNat 64 st'.cap,
      tmpPtr] ⋆ VkAlgU64ArrayAt limbsPtr st'.limbs ⋆ VkAlgNumAt tmpPtr u ⋆
      VkAlgNumAt (tmpPtr + 32#64) v ⋆ VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆
      VkAlgNumSlot outGPtr ⋆ Eq mR) mN) :
    let lo := gBv.toNat % 2 ^ 32
    let hi := gBv.toNat / 2 ^ 32
    let st2 : VkAlgArenaState :=
      ⟨(st'.limbs.set st'.len lo).set (st'.len + 1) hi, st'.len + 2, st'.cap⟩
    let rg : VkAlgNumModel := ⟨st'.len, 2, 0, 0⟩
    let m1 := storeMem mN i64 (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64))
      (BitVec.ofNat 64 lo)
    let m2 := storeMem m1 i64 (limbsPtr + (BitVec.ofNat 64 st'.len + 1#64) * (8 : BitVec 64))
      (BitVec.ofNat 64 hi)
    let m3 := storeMem m2 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st'.len + 2))
    let m4 := storeMem m3 i64 outGPtr (BitVec.ofNat 64 st'.len)
    let m5 := storeMem m4 i64 (outGPtr + 8#64) 2#64
    let m6 := storeMem m5 i64 (outGPtr + 16#64) 0#64
    let m7 := storeMem m6 i64 (outGPtr + 24#64) 0#64
    st2.Wf ∧ st'.Extends st2 ∧ VkAlgNumInArena st2 rg ∧
    vkAlgLimbsVal (vkAlgNumSlice st2.limbs rg) = gBv.toNat ∧
    storeOk mN i64 (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (limbsPtr + (BitVec.ofNat 64 st'.len + 1#64) * (8 : BitVec 64)) ∧
    storeOk m2 i64 (arenaPtr + 8#64) ∧
    storeOk m3 i64 outGPtr ∧ storeOk m4 i64 (outGPtr + 8#64) ∧
    storeOk m5 i64 (outGPtr + 16#64) ∧ storeOk m6 i64 (outGPtr + 24#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st2 4 ⋆ VkAlgNumAt outGPtr rg ⋆ R) m7 := by
  have hLen' := hWf'.1; have hCap' := hWf'.2.1; have hLLen' := hWf'.2.2.1
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hStLen64' := vkAlg_bv64_ofNat_toNat (n := st'.len) (by omega)
  have hgLt : gBv.toNat < 2 ^ 64 := gBv.isLt
  obtain ⟨hWf2, hExt2, hInG2, hVal2⟩ := vk_gcd_store_u64_2 hWf' hFit2 hHiPos
  obtain ⟨okL0, hmL0⟩ := vkAlgU64ArrayAt_store (gBv.toNat % 2 ^ 32) (by omega)
    (i := st'.len) (by omega) (fperm% hmAr' : (VkAlgU64ArrayAt limbsPtr st'.limbs ⋆ _) mN)
  rw [show limbsPtr + BitVec.ofNat 64 (8 * st'.len) =
    limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64) by
      rw [vkAlg_bv64_mul8, hStLen64']] at okL0 hmL0
  obtain ⟨okL1, hmL1⟩ := vkAlg_limb_store_bv (limbsPtr := limbsPtr)
    (offBv := BitVec.ofNat 64 st'.len) (k := 1#64) (gBv.toNat / 2 ^ 32) (by omega)
    (by simp [hStLen64', show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)
    (by rw [hStLen64', show (1#64 : BitVec 64).toNat = 1 from rfl]; omega) hmL0
  simp only [hStLen64', show (1#64 : BitVec 64).toNat = 1 from rfl] at okL1 hmL1
  obtain ⟨okLen, hmLen⟩ := vkAlgArenaLimbsAt_store_len
    (st := ⟨(st'.limbs.set st'.len (gBv.toNat % 2 ^ 32)).set (st'.len + 1) (gBv.toNat / 2 ^ 32),
      st'.len, st'.cap⟩) (st'.len + 2) hWf2 (by fperm hmL1)
  let rg : VkAlgNumModel := ⟨st'.len, 2, 0, 0⟩
  obtain ⟨og0, og1, og2, og3, hmG⟩ := vkAlgNumSlot_store rg (by dsimp [rg]; omega)
    (by dsimp [rg]; omega) (by dsimp [rg]; omega) (by dsimp [rg]; omega)
    (fperm% hmLen : (VkAlgNumSlot outGPtr ⋆ _) _)
  exact ⟨hWf2, hExt2, hInG2, hVal2, okL0, okL1, okLen, og0, og1, og2, og3,
    vk_gcd_close_ok hRm (fperm% hmG)⟩

private theorem vk_gcd_load_limb1 {limbsPtr : BitVec 64} {st' : VkAlgArenaState}
    {u : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hWf' : st'.Wf) (hIn : VkAlgNumInArena st' u) (hu2 : u.len = 2)
    (hm : (VkAlgU64ArrayAt limbsPtr st'.limbs ⋆ R) m) :
    loadVal m i64 (limbsPtr + (BitVec.ofNat 64 u.off + 1#64) * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (st'.limbs.getD (u.off + 1) 0)) := by
  have hLen := hWf'.1; have hCap := hWf'.2.1; have hLLen := hWf'.2.2.1
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hIn1 := hIn.1
  have hO64 := vkAlg_bv64_ofNat_toNat (n := u.off) (by omega)
  have hIdx : u.off + 1 < st'.limbs.length := by omega
  have h := vkAlg_limb_load_bv (limbsPtr := limbsPtr) (offBv := BitVec.ofNat 64 u.off) (k := 1#64)
    (by rw [hO64, show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hIdx)
    (by rw [hO64, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega) hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx, Option.getD_some]
  simpa [hO64] using h

private theorem vk_gcd_divrem_repack2 {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st2 : VkAlgArenaState} {u2 v2 q2 r2 : VkAlgNumModel} {mR m2 : Mem 64}
    (hmV2 : (VkAlgNumAt (tmpPtr + 32#64) v2 ⋆ VkAlgNumAt tmpPtr u2 ⋆
      VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st2 ⋆ VkAlgNumAt (tmpPtr + 64#64) q2 ⋆
      VkAlgNumAt (tmpPtr + 96#64) r2 ⋆ VkAlgNumSlot outGPtr ⋆ Eq mR) m2) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st2 ⋆ VkAlgNumAt tmpPtr u2 ⋆
     VkAlgNumAt (tmpPtr + 32#64) v2 ⋆ VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆
     VkAlgNumSlot outGPtr ⋆ Eq mR) m2 := by
  have s2 := vkAlgNumAt_to_slot_sep (fperm% hmV2 : (VkAlgNumAt (tmpPtr + 64#64) q2 ⋆ _) m2)
  have s3 := vkAlgNumAt_to_slot_sep (fperm% s2 : (VkAlgNumAt (tmpPtr + 96#64) r2 ⋆ _) m2)
  have h96 : tmpPtr + 64#64 + 32#64 = tmpPtr + 96#64 := by rw [BitVec.add_assoc]; rfl
  have sJ := vkAlg_wordSlots8_join (p := tmpPtr + 64#64) (by rw [h96]; exact fperm% s3)
  exact fperm% sJ

private theorem vk_gcd_num_nonneg {st : VkAlgArenaState} {a : VkAlgNumModel}
    (hIn : VkAlgNumInArena st a) :
    VkAlgNumInArena st ⟨a.off, a.len, 0, 0⟩ :=
  ⟨hIn.1, vkAlgNumWf_mk hIn.2.1 hIn.2.2.1 (by omega) (fun _ => rfl)
    hIn.2.2.2.2.2.1 hIn.2.2.2.2.2.2⟩

private theorem vk_gcd_arena_hdr_loads {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st' : VkAlgArenaState} {F : Mem 64 → Prop} {ml : Mem 64}
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st'.len, BitVec.ofNat 64 st'.cap,
      tmpPtr] ⋆ F) ml) :
    loadVal ml i64 arenaPtr = some limbsPtr ∧
    loadVal ml i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 st'.len) ∧
    loadVal ml i64 (arenaPtr + 16#64) = some (BitVec.ofNat 64 st'.cap) :=
  ⟨by simpa using loadVal_array64 (i := 0) (by simp) hm,
   by simpa using loadVal_array64 (i := 1) (by simp) hm,
   by simpa using loadVal_array64 (i := 2) (by simp) hm⟩

private theorem vk_gcd_load_limb0 {limbsPtr : BitVec 64} {st' : VkAlgArenaState}
    {u : VkAlgNumModel} {F : Mem 64 → Prop} {ml : Mem 64}
    (hWf' : st'.Wf) (hIn : VkAlgNumInArena st' u) (huPos : 0 < u.len)
    (hOffLt : u.off < 2 ^ 64)
    (hm : (VkAlgU64ArrayAt limbsPtr st'.limbs ⋆ F) ml) :
    loadVal ml i64 (limbsPtr + BitVec.ofNat 64 u.off * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (st'.limbs.getD u.off 0)) := by
  have hLen' := hWf'.1; have hLLen' := hWf'.2.2.1; have hIn1 := hIn.1
  have hIdx : u.off < st'.limbs.length := by omega
  rw [vkAlg_bv64_mul8, vkAlg_bv64_ofNat_toNat hOffLt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hIdx, Option.getD_some]
  exact vkAlgU64ArrayAt_load hIdx hm

private theorem vk_gcd_fit_of_not_lt {st' : VkAlgArenaState} {need : Nat}
    (hWf' : st'.Wf) (hNeedLt : need < 2 ^ 64)
    (hNotLt : ¬ (2 ^ 64 - st'.len % 2 ^ 64 + st'.cap) % 2 ^ 64 <
      (BitVec.ofNat 64 need).toNat) :
    need ≤ st'.cap - st'.len := by
  have hLen' := hWf'.1; have hCap' := hWf'.2.1; have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hModL : st'.len % 2 ^ 64 = st'.len := Nat.mod_eq_of_lt (by omega)
  have hSubM : (2 ^ 64 - st'.len + st'.cap) % 2 ^ 64 = st'.cap - st'.len := by
    rw [show 2 ^ 64 - st'.len + st'.cap = (st'.cap - st'.len) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hN := vkAlg_bv64_ofNat_toNat hNeedLt
  rw [hModL, hSubM, hN] at hNotLt; omega

private theorem vk_gcd_u64_bits {gBv : BitVec 64} :
    (gBv >>> 32).toNat = gBv.toNat / 2 ^ 32 ∧
    gBv &&& (4294967295 : BitVec 64) = BitVec.ofNat 64 (gBv.toNat % 2 ^ 32) ∧
    gBv >>> 32 = BitVec.ofNat 64 (gBv.toNat / 2 ^ 32) := by
  have hHi : (gBv >>> 32).toNat = gBv.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨hHi, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_and, show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,
      vkAlg_bv64_ofNat_toNat (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  · rw [hHi, vkAlg_bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) gBv.isLt)]

private theorem vk_gcd_add_len_bv {len k : Nat} (hLt : len + k < 2 ^ 64) :
    BitVec.ofNat 64 len + BitVec.ofNat 64 k = BitVec.ofNat 64 (len + k) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt hLt, vkAlg_bv64_ofNat_toNat hLt])

private theorem vk_gcd_len1_val {st' : VkAlgArenaState} {u : VkAlgNumModel}
    (hIn : VkAlgNumInArena st' u) (hPos : 0 < u.len) (hLe2 : u.len ≤ 2)
    (hNe2 : BitVec.ofNat 64 u.len ≠ 2#64) :
    (BitVec.ofNat 64 (st'.limbs.getD u.off 0)).toNat =
      vkAlgLimbsVal (vkAlgNumSlice st'.limbs u) := by
  have hu1 : u.len = 1 := Classical.byContradiction fun hne => by
    have hu2 : u.len = 2 := by omega
    exact hNe2 (by rw [hu2])
  have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  have h0Bd : st'.limbs.getD u.off 0 < 2 ^ 32 := by
    have := hIn.2.2.2.2.2.1 0 hPos; simpa [hBaseV] using this
  rw [vkAlg_bv64_ofNat_toNat (by omega), (vk_gcd_two_limbs_val hIn.2 hPos hLe2).1 hu1]

private theorem vk_gcd_len2_of_eq {u : VkAlgNumModel} (hL64 : (BitVec.ofNat 64 u.len).toNat = u.len)
    (hEq2 : BitVec.ofNat 64 u.len = 2#64) : u.len = 2 := by
  have h := congrArg BitVec.toNat hEq2; rw [hL64] at h; exact h

private theorem vk_gcd_swap_prep {arenaPtr limbsPtr tmpPtr outGPtr : BitVec 64}
    {st2 : VkAlgArenaState} {u v q2 r2 : VkAlgNumModel} {mR m2 : Mem 64}
    (hm1 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st2 ⋆ VkAlgNumAt (tmpPtr + 64#64) q2 ⋆
      VkAlgNumAt (tmpPtr + 96#64) r2 ⋆ (VkAlgNumAt tmpPtr u ⋆ VkAlgNumAt (tmpPtr + 32#64) v ⋆
      VkAlgNumSlot outGPtr ⋆ Eq mR)) m2) :
    let u2 : VkAlgNumModel := ⟨v.off, v.len, 0, 0⟩
    let v2 : VkAlgNumModel := ⟨r2.off, r2.len, 0, 0⟩
    let m1 := storeMem m2 i64 tmpPtr (BitVec.ofNat 64 v.off)
    let m2' := storeMem m1 i64 (tmpPtr + 8#64) (BitVec.ofNat 64 v.len)
    let m3 := storeMem m2' i64 (tmpPtr + 16#64) 0#64
    let m4 := storeMem m3 i64 (tmpPtr + 24#64) 0#64
    let m5 := storeMem m4 i64 (tmpPtr + 32#64) (BitVec.ofNat 64 r2.off)
    let m6 := storeMem m5 i64 (tmpPtr + 32#64 + 8#64) (BitVec.ofNat 64 r2.len)
    let m7 := storeMem m6 i64 (tmpPtr + 32#64 + 16#64) 0#64
    let m8 := storeMem m7 i64 (tmpPtr + 32#64 + 24#64) 0#64
    loadVal m2 i64 (tmpPtr + 32#64) = some (BitVec.ofNat 64 v.off) ∧
    storeOk m2 i64 tmpPtr ∧
    loadVal m1 i64 (tmpPtr + 32#64 + 8#64) = some (BitVec.ofNat 64 v.len) ∧
    storeOk m1 i64 (tmpPtr + 8#64) ∧ storeOk m2' i64 (tmpPtr + 16#64) ∧
    storeOk m3 i64 (tmpPtr + 24#64) ∧
    loadVal m4 i64 (tmpPtr + 96#64) = some (BitVec.ofNat 64 r2.off) ∧
    storeOk m4 i64 (tmpPtr + 32#64) ∧
    loadVal m5 i64 (tmpPtr + 96#64 + 8#64) = some (BitVec.ofNat 64 r2.len) ∧
    storeOk m5 i64 (tmpPtr + 32#64 + 8#64) ∧ storeOk m6 i64 (tmpPtr + 32#64 + 16#64) ∧
    storeOk m7 i64 (tmpPtr + 32#64 + 24#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st2 ⋆ VkAlgNumAt tmpPtr u2 ⋆
     VkAlgNumAt (tmpPtr + 32#64) v2 ⋆ VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆
     VkAlgNumSlot outGPtr ⋆ Eq mR) m8 := by
  have hV2Ro0 := vkAlgNumAt_to_ro (fperm% hm1 : (VkAlgNumAt (tmpPtr + 32#64) v ⋆ _) m2)
  have hR2Ro0 := vkAlgNumAt_to_ro (fperm% hm1 : (VkAlgNumAt (tmpPtr + 96#64) r2 ⋆ _) m2)
  let u2 : VkAlgNumModel := ⟨v.off, v.len, 0, 0⟩
  let v2 : VkAlgNumModel := ⟨r2.off, r2.len, 0, 0⟩
  have hmS0 := vkAlgNumAt_to_slot_sep (fperm% hm1 : (VkAlgNumAt tmpPtr u ⋆ _) m2)
  obtain ⟨ou0, ou1, ou2, ou3, ⟨_, hMu1⟩, _, _, hmU2⟩ :=
    vkAlgNumSlot_store_steps u2 hV2Ro0.1 hV2Ro0.2.1 (by dsimp [u2]; omega)
      (by dsimp [u2]; omega) (fperm% hmS0 : (VkAlgNumSlot tmpPtr ⋆ _) m2)
  have hV2Ro1 := vkAlgNumAt_to_ro (fperm% hMu1 : (VkAlgNumAt (tmpPtr + 32#64) v ⋆ _) _)
  have hR2RoU := vkAlgNumAt_to_ro (fperm% hmU2 : (VkAlgNumAt (tmpPtr + 96#64) r2 ⋆ _) _)
  have hmS1 := vkAlgNumAt_to_slot_sep (fperm% hmU2 : (VkAlgNumAt (tmpPtr + 32#64) v ⋆ _) _)
  obtain ⟨ov0, ov1, ov2, ov3, ⟨_, hMv1⟩, _, _, hmV2⟩ :=
    vkAlgNumSlot_store_steps v2 hR2Ro0.1 hR2Ro0.2.1 (by dsimp [v2]; omega)
      (by dsimp [v2]; omega) (fperm% hmS1 : (VkAlgNumSlot (tmpPtr + 32#64) ⋆ _) _)
  have hR2RoV := vkAlgNumAt_to_ro (fperm% hMv1 : (VkAlgNumAt (tmpPtr + 96#64) r2 ⋆ _) _)
  exact ⟨hV2Ro0.2.2.2.2.1, ou0, hV2Ro1.2.2.2.2.2.1, ou1, ou2, ou3,
    hR2RoU.2.2.2.2.1, ov0, hR2RoV.2.2.2.2.2.1, ov1, ov2, ov3, vk_gcd_divrem_repack2 (fperm% hmV2)⟩

private theorem vk_gcd_init_uv {arenaPtr limbsPtr tmpPtr outGPtr aPtr bPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {mR m : Mem 64}
    (hARoR : VkAlgNumRoAt aPtr a mR) (hBRoR : VkAlgNumRoAt bPtr b mR)
    (hSp : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot tmpPtr ⋆
      VkAlgNumSlot (tmpPtr + 32#64) ⋆ VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆
      VkAlgNumSlot outGPtr ⋆ Eq mR) m) :
    let u0 : VkAlgNumModel := ⟨a.off, a.len, 0, 0⟩
    let v0 : VkAlgNumModel := ⟨b.off, b.len, 0, 0⟩
    let m1 := storeMem m i64 tmpPtr (BitVec.ofNat 64 a.off)
    let m2 := storeMem m1 i64 (tmpPtr + 8#64) (BitVec.ofNat 64 a.len)
    let m3 := storeMem m2 i64 (tmpPtr + 16#64) 0#64
    let m4 := storeMem m3 i64 (tmpPtr + 24#64) 0#64
    let m5 := storeMem m4 i64 (tmpPtr + 32#64) (BitVec.ofNat 64 b.off)
    let m6 := storeMem m5 i64 (tmpPtr + 32#64 + 8#64) (BitVec.ofNat 64 b.len)
    let m7 := storeMem m6 i64 (tmpPtr + 32#64 + 16#64) 0#64
    let m8 := storeMem m7 i64 (tmpPtr + 32#64 + 24#64) 0#64
    loadVal m i64 aPtr = some (BitVec.ofNat 64 a.off) ∧ storeOk m i64 tmpPtr ∧
    loadVal m1 i64 (aPtr + 8#64) = some (BitVec.ofNat 64 a.len) ∧
    storeOk m1 i64 (tmpPtr + 8#64) ∧ storeOk m2 i64 (tmpPtr + 16#64) ∧
    storeOk m3 i64 (tmpPtr + 24#64) ∧
    loadVal m4 i64 bPtr = some (BitVec.ofNat 64 b.off) ∧ storeOk m4 i64 (tmpPtr + 32#64) ∧
    loadVal m5 i64 (bPtr + 8#64) = some (BitVec.ofNat 64 b.len) ∧
    storeOk m5 i64 (tmpPtr + 32#64 + 8#64) ∧ storeOk m6 i64 (tmpPtr + 32#64 + 16#64) ∧
    storeOk m7 i64 (tmpPtr + 32#64 + 24#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumAt tmpPtr u0 ⋆
     VkAlgNumAt (tmpPtr + 32#64) v0 ⋆ VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆
     VkAlgNumSlot outGPtr ⋆ Eq mR) m8 := by
  have hARo := vkAlgNumRoAt_lift (fperm% hSp : (_ ⋆ Eq mR) m) hARoR
  have hBRo := vkAlgNumRoAt_lift (fperm% hSp : (_ ⋆ Eq mR) m) hBRoR
  let u0 : VkAlgNumModel := ⟨a.off, a.len, 0, 0⟩
  let v0 : VkAlgNumModel := ⟨b.off, b.len, 0, 0⟩
  obtain ⟨ot00, ot01, ot02, ot03, ⟨_, hM1⟩, _, _, hmT0⟩ := vkAlgNumSlot_store_steps
    u0 hARo.1 hARo.2.1 (by dsimp [u0]; omega) (by dsimp [u0]; omega)
    (fperm% hSp : (VkAlgNumSlot tmpPtr ⋆ _) m)
  obtain ⟨ot10, ot11, ot12, ot13, ⟨_, hM5⟩, _, _, hmT1⟩ := vkAlgNumSlot_store_steps
    v0 hBRo.1 hBRo.2.1 (by dsimp [v0]; omega) (by dsimp [v0]; omega)
    (fperm% hmT0 : (VkAlgNumSlot (tmpPtr + 32#64) ⋆ _) _)
  exact ⟨hARo.2.2.2.2.1, ot00,
    (vkAlgNumRoAt_lift (fperm% hM1 : (_ ⋆ Eq mR) _) hARoR).2.2.2.2.2.1, ot01, ot02, ot03,
    (vkAlgNumRoAt_lift (fperm% hmT0 : (_ ⋆ Eq mR) _) hBRoR).2.2.2.2.1, ot10,
    (vkAlgNumRoAt_lift (fperm% hM5 : (_ ⋆ Eq mR) _) hBRoR).2.2.2.2.2.1, ot11, ot12, ot13,
    fperm% hmT1⟩

public theorem brep_vkalg_bi_gcd_wp (Γ : Env)
    (hGcd64 : Γ.Has "brep_vkalg_bi_gcd_u64" brepVkAlgBiGcdU64Spec)
    (hDivRem : Γ.Has "brep_vkalg_bi_divrem_mag" brepVkAlgBiDivremMagSpec) :
    ∀ xs m Q X, brepVkAlgBiGcdSpec xs m Q X →
      Func.wp Γ brep_vkalg_bi_gcd.body xs m Q X := by
  dsimp [brep_vkalg_bi_gcd]
  rintro ⟨arenaPtr, aPtr, bPtr, outGPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ VkAlgNumSlot outGPtr) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
      VkAlgNumSlot outGPtr ⋆ Eq mR) m := fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  have hARo := vkAlgNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hARoR
  have hBRo := vkAlgNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hBRoR
  have hSp0 := vkAlg_prefix4_open (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 4 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hSp0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1; have hLLen := hWf.2.2.1
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hLdLen0 : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 st.len) := by
    simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hLdTmp0 : loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hmEqHide := vk_ball_hide_intro hmEq0; have hSpHide := vk_ball_hide_intro hSp0
  clear hmAr0 hSp0 hmEq0 hm0
  let va0 := vkAlgLimbsVal (vkAlgNumSlice st.limbs a)
  let vb0 := vkAlgLimbsVal (vkAlgNumSlice st.limbs b)
  have hI0 := vkAlg_bv64_idx32_0; have hI1 := vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)
  have hI2 := vkAlg_bv64_idx32_k (k := 2#64) (c := 64#64)
  have hI3 := vkAlg_bv64_idx32_k (k := 3#64) (c := 96#64)
  unfold Func.wp brep_vkalg_bi_gcd_body
  apply wp_join_group (ts := []) (P := fun () m0 => m = m0 ∧ (a.len ≠ 0 ∨ b.len ≠ 0))
  · rintro _J0 ⟨⟩ m0 ⟨rfl, _hNz⟩
    sym =>
      fsteps_nogrp
      ftactic => apply vkAlg_wp_load64 hARo.2.2.2.2.2.1
      fsteps_nogrp
      · ftactic =>
          have ha0 := vkAlg_bv64_eq0_nat hARo.2.1 (by assumption)
          let rb : VkAlgNumModel := ⟨b.off, b.len, 0, 0⟩
          obtain ⟨og0, og1, og2, og3, ⟨_, hM1⟩, _, _, hmG⟩ := vkAlgNumSlot_store_steps rb
            hBRo.1 hBRo.2.1 (by dsimp [rb]; omega) (by dsimp [rb]; omega)
            (fperm% (vk_ball_hide_elim hmEqHide) : (VkAlgNumSlot outGPtr ⋆ _) m)
          have hBRo1 := vkAlgNumRoAt_lift (fperm% hM1 : (_ ⋆ Eq mR) _) hBRoR
          have hmGHide := vk_ball_hide_intro hmG; clear hmG hM1
          apply vkAlg_wp_load64 hBRo.2.2.2.2.1
        fsteps_nogrp; ftactic => apply vkAlg_wp_store64 og0
        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hBRo1.2.2.2.2.2.1
        fsteps_nogrp; ftactic => apply vkAlg_wp_store64 og1
        fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og2
        fsteps_nogrp; ftactic =>
          apply vkAlg_wp_store64_imm og3
          apply hQ 1#64 st _ (Or.inl rfl) hWf (vkAlgArenaExtends_refl st)
          · intro _; exact ⟨rb, vk_gcd_num_nonneg hInB, rfl,
              by simp [rb, vkAlgNumSlice, ha0, vkAlgLimbsVal, Nat.gcd_zero_left],
              fperm% (vkAlg_sep_eq_to_pred hRm
                (fperm% (vk_ball_hide_elim hmGHide) : (_ ⋆ Eq mR) _))⟩
          · intro h; exact absurd rfl h
      · ftactic =>
          have haPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.len ≠ 0#64)
          apply vkAlg_wp_load64 hBRo.2.2.2.2.2.1
        fsteps_nogrp
        · ftactic =>
            have hb0 := vkAlg_bv64_eq0_nat hBRo.2.1 (by assumption)
            let ra : VkAlgNumModel := ⟨a.off, a.len, 0, 0⟩
            obtain ⟨og0, og1, og2, og3, ⟨_, hM1⟩, _, _, hmG⟩ := vkAlgNumSlot_store_steps ra
              hARo.1 hARo.2.1 (by dsimp [ra]; omega) (by dsimp [ra]; omega)
              (fperm% (vk_ball_hide_elim hmEqHide) : (VkAlgNumSlot outGPtr ⋆ _) m)
            have hARo1 := vkAlgNumRoAt_lift (fperm% hM1 : (_ ⋆ Eq mR) _) hARoR
            have hmGHide := vk_ball_hide_intro hmG; clear hmG hM1
            apply vkAlg_wp_load64 hARo.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkAlg_wp_store64 og0
          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hARo1.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkAlg_wp_store64 og1
          fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og2
          fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64_imm og3
            apply hQ 1#64 st _ (Or.inl rfl) hWf (vkAlgArenaExtends_refl st)
            · intro _; exact ⟨ra, vk_gcd_num_nonneg hInA, rfl,
                by simp [ra, vkAlgNumSlice, hb0, vkAlgLimbsVal, Nat.gcd_zero_right],
                fperm% (vkAlg_sep_eq_to_pred hRm
                  (fperm% (vk_ball_hide_elim hmGHide) : (_ ⋆ Eq mR) _))⟩
            · intro h; exact absurd rfl h
        · ftactic =>
            have hbPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
            obtain ⟨hLdAO, ot00, hLdAL, ot01, ot02, ot03, hLdBO, ot10, hLdBL, ot11, ot12, ot13,
              hmT1⟩ := vk_gcd_init_uv hARoR hBRoR (fperm% (vk_ball_hide_elim hSpHide))
            have hmT1Hide := vk_ball_hide_intro hmT1
            clear hmT1 hARo hBRo hARoR hBRoR hmEqHide hSpHide
            apply vkAlg_wp_load64 hLdTmp0
          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdAO
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI0]; apply vkAlg_wp_store64 ot00
          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdAL
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI0]; apply vkAlg_wp_store64 ot01
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI0]; apply vkAlg_wp_store64_imm ot02
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI0]; apply vkAlg_wp_store64_imm ot03
          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBO
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI1]; apply vkAlg_wp_store64 ot10
          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBL
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI1]; apply vkAlg_wp_store64 ot11
          fsteps_nogrp; ftactic => (try dsimp only); rw [hI1]; apply vkAlg_wp_store64_imm ot12
          fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI1]; apply vkAlg_wp_store64_imm ot13
            floop_inv
              (inv := fun (iter, ()) ml =>
                iter.toNat ≤ 4096 ∧
                ∃ (st' : VkAlgArenaState) (u v : VkAlgNumModel),
                  st'.Wf ∧ st.Extends st' ∧ VkAlgNumInArena st' u ∧ VkAlgNumInArena st' v ∧
                  0 < u.len ∧ u.neg = 0 ∧ v.neg = 0 ∧
                  Nat.gcd (vkAlgLimbsVal (vkAlgNumSlice st'.limbs u))
                          (vkAlgLimbsVal (vkAlgNumSlice st'.limbs v)) = Nat.gcd va0 vb0 ∧
                  (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
                   VkAlgNumAt tmpPtr u ⋆ VkAlgNumAt (tmpPtr + 32#64) v ⋆
                   VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆ VkAlgNumSlot outGPtr ⋆ Eq mR) ml)
              (μ := fun (iter, ()) => 4096 - iter.toNat)
            · fjump
              exact ⟨by decide, st, ⟨a.off, a.len, 0, 0⟩, ⟨b.off, b.len, 0, 0⟩, hWf,
                vkAlgArenaExtends_refl st, vk_gcd_num_nonneg hInA, vk_gcd_num_nonneg hInB,
                haPos, rfl, rfl, rfl, fperm% (vk_ball_hide_elim hmT1Hide)⟩
            rename_i ml ih hIterLe st' u v hWf' hExt' hInU hInV huPos huNeg hvNeg hGcdEq hmL
            have hURo := vkAlgNumAt_to_ro (fperm% hmL : (VkAlgNumAt tmpPtr u ⋆ _) ml)
            have hVRo := vkAlgNumAt_to_ro (fperm% hmL : (VkAlgNumAt (tmpPtr + 32#64) v ⋆ _) ml)
            have hUL64 := vkAlg_bv64_ofNat_toNat hURo.2.1
            have hVL64 := vkAlg_bv64_ofNat_toNat hVRo.2.1
            have hmLHide := vk_ball_hide_intro hmL; clear hmL
            sym =>
              fsteps_nogrp
              ftactic => (try dsimp only); rw [hI1]; apply vkAlg_wp_load64 hVRo.2.2.2.2.2.1
              fsteps_nogrp
              · ftactic =>
                  have hvPos : 0 < v.len := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
                  apply wp_join_group (ts := []) (P := fun () mlD => ml = mlD)
                · ftactic => rintro _Jd ⟨⟩ mlD rfl
                  fsteps_nogrp
                  · ftactic =>
                      exact hQ 2#64 st' ml (Or.inr (Or.inl rfl)) hWf' hExt'
                        (fun h => absurd h (by decide))
                        (fun _ => vk_gcd_close_err hRm (vk_ball_hide_elim hmLHide))
                  · ftactic =>
                      have hIterLt : iter.toNat < 4096 := by
                        have : (4096 : BitVec 64).toNat = 4096 := rfl; omega
                      have hW8 := vkAlg_wordSlots8_split (fperm% (vk_ball_hide_elim hmLHide) :
                        (VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆ _) ml)
                      have h96 : tmpPtr + 64#64 + 32#64 = tmpPtr + 96#64 := by
                        rw [BitVec.add_assoc]; rfl
                      rw [h96] at hW8
                      (try dsimp only); rw [hI0, hI1, hI2, hI3]
                      apply wp_call_of_spec; apply hDivRem
                      dsimp only [vals, Arg.val, brepVkAlgBiDivremMagSpec]
                      refine ⟨limbsPtr, tmpPtr, st', u, v, _, hInU, hInV, fperm% hW8,
                        fun mF hmF =>
                          ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt tmpPtr u ⋆ _) mF),
                           vkAlgNumAt_to_ro
                             (fperm% hmF : (VkAlgNumAt (tmpPtr + 32#64) v ⋆ _) mF)⟩, ?_⟩
                      intro rc st2 m2 hRc hWf2 hExt2 h3 h5 h1
                    fsteps_nogrp
                    · ftactic =>
                        rcases hRc with rfl | rfl | rfl
                        · exact absurd rfl (by assumption)
                        · exact absurd (h3 rfl).1 (by omega)
                        · have hm5J := vkAlg_wordSlots8_join (p := tmpPtr + 64#64)
                            (by rw [h96]; exact fperm% (h5 rfl))
                          exact hQ 5#64 st2 m2 (Or.inr (Or.inr rfl)) hWf2
                            (vkAlgArenaExtends_trans hExt' hExt2) (fun h => absurd h (by decide))
                            (fun _ => vk_gcd_close_err hRm (fperm% hm5J))
                    · ftactic =>
                        obtain ⟨_, q2, r2, _, hInR2, _, _, hDivEq, _, hm1⟩ := h1 (by assumption)
                        obtain ⟨hInV2, hV2Eq⟩ := vkAlgNumInArena_extends hWf' hWf2 hExt2 hInV
                        obtain ⟨hLV0, ou0, hLV1, ou1, ou2, ou3, hLR0, ov0, hLR1, ov1, ov2, ov3,
                          hmV2⟩ := vk_gcd_swap_prep (fperm% hm1)
                        have hmV2Hide := vk_ball_hide_intro hmV2; clear hm1 hmV2 hW8
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI1]; apply vkAlg_wp_load64 hLV0
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI0]; apply vkAlg_wp_store64 ou0
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI1]; apply vkAlg_wp_load64 hLV1
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI0]; apply vkAlg_wp_store64 ou1
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI0]; apply vkAlg_wp_store64_imm ou2
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI0]; apply vkAlg_wp_store64_imm ou3
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI3]; apply vkAlg_wp_load64 hLR0
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI1]; apply vkAlg_wp_store64 ov0
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI3]; apply vkAlg_wp_load64 hLR1
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI1]; apply vkAlg_wp_store64 ov1
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI1]; apply vkAlg_wp_store64_imm ov2
                      fsteps_nogrp
                      ftactic => (try dsimp only); rw [hI1]; apply vkAlg_wp_store64_imm ov3
                      fsteps_nogrp
                      · ftactic =>
                          have h1 : (iter + 1).toNat = iter.toNat + 1 :=
                            vkAlg_bv64_add1_toNat (by omega)
                          rw [h1]; omega
                      · ftactic =>
                          have h1 : (iter + 1).toNat = iter.toNat + 1 :=
                            vkAlg_bv64_add1_toNat (by omega)
                          refine ⟨by rw [h1]; omega, st2,
                            ⟨v.off, v.len, 0, 0⟩, ⟨r2.off, r2.len, 0, 0⟩,
                            hWf2, vkAlgArenaExtends_trans hExt' hExt2,
                            vk_gcd_num_nonneg hInV2, vk_gcd_num_nonneg hInR2,
                            hvPos, rfl, rfl, ?_, fperm% (vk_ball_hide_elim hmV2Hide)⟩
                          have hV2Sl :
                              vkAlgLimbsVal (vkAlgNumSlice st2.limbs ⟨v.off, v.len, 0, 0⟩) =
                              vkAlgLimbsVal (vkAlgNumSlice st'.limbs v) := by
                            unfold vkAlgNumVal at hV2Eq; simp only [hvNeg] at hV2Eq
                            change vkAlgLimbsVal (vkAlgNumSlice st2.limbs v) = _; omega
                          rw [hV2Sl]; exact (vk_gcd_divrem_step _ _ _ _ hDivEq).trans hGcdEq
                · ftactic => intro Jd hJd
                  fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI0]; apply vkAlg_wp_load64 hURo.2.2.2.2.2.1
                  fsteps_nogrp
                  · ftactic => (try dsimp only); rw [hI1]; apply vkAlg_wp_load64 hVRo.2.2.2.2.2.1
                    fsteps_nogrp
                    · ftactic =>
                        have huLe2 : u.len ≤ 2 := by have : (2 : BitVec 64).toNat = 2 := rfl; omega
                        have hvLe2 : v.len ≤ 2 := by have : (2 : BitVec 64).toNat = 2 := rfl; omega
                        obtain ⟨_, hmAr'⟩ := vkAlgArenaLimbsAt_open
                          (fperm% (vk_ball_hide_elim hmLHide) :
                            (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ _) ml)
                        have hLen' := hWf'.1; have hCap' := hWf'.2.1
                        obtain ⟨hLdLP, hLdLen', hLdCap'⟩ := vk_gcd_arena_hdr_loads
                          (fperm% hmAr' : (array64 arenaPtr _ ⋆ _) ml)
                        have hLdU0 := vk_gcd_load_limb0 hWf' hInU huPos hURo.1
                          (fperm% hmAr' : (VkAlgU64ArrayAt limbsPtr st'.limbs ⋆ _) ml)
                        have hLdV0 := vk_gcd_load_limb0 hWf' hInV hvPos hVRo.1
                          (fperm% hmAr' : (VkAlgU64ArrayAt limbsPtr st'.limbs ⋆ _) ml)
                        have hmArHide := vk_ball_hide_intro hmAr'; clear hmAr'
                        apply vkAlg_wp_load64 hLdLP
                      fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI0]; apply vkAlg_wp_load64 hURo.2.2.2.2.1
                      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdU0
                      fsteps_nogrp; ftactic =>
                        apply wp_join_group (ts := [i64]) (P := fun (vaBv, ()) mA =>
                          ml = mA ∧ vaBv.toNat = vkAlgLimbsVal (vkAlgNumSlice st'.limbs u))
                      · ftactic => rintro _Ja ⟨vaBv, ⟨⟩⟩ mA ⟨rfl, hVaEq⟩
                        fsteps_nogrp; ftactic =>
                          (try dsimp only); rw [hI1]; apply vkAlg_wp_load64 hVRo.2.2.2.2.1
                        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdV0
                        fsteps_nogrp; ftactic =>
                          apply wp_join_group (ts := [i64]) (P := fun (vbBv, ()) mB =>
                            ml = mB ∧ vbBv.toNat = vkAlgLimbsVal (vkAlgNumSlice st'.limbs v))
                        · ftactic =>
                            rintro _Jb ⟨vbBv, ⟨⟩⟩ mB ⟨rfl, hVbEq⟩
                            apply wp_call_of_spec; apply hGcd64
                            dsimp only [vals, Arg.val, brepVkAlgBiGcdU64Spec]
                            have hGPos : 0 < Nat.gcd vaBv.toNat vbBv.toNat :=
                              Nat.gcd_pos_of_pos_right _ (by
                                rw [hVbEq]; exact vkAlgNumVal_mag_pos hInV.2 hvPos)
                            let gBv : BitVec 64 := BitVec.ofNat 64 (Nat.gcd vaBv.toNat vbBv.toNat)
                            have hGBvNat : gBv.toNat = Nat.gcd vaBv.toNat vbBv.toNat :=
                              vkAlg_bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.gcd_le_right _ (by
                                rw [hVbEq]; exact vkAlgNumVal_mag_pos hInV.2 hvPos)) vbBv.isLt)
                          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdLen'
                          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCap'
                          fsteps_nogrp; ftactic =>
                            obtain ⟨hHiNat, hLoMask, hHiBvEq⟩ := vk_gcd_u64_bits (gBv := gBv)
                            apply wp_join_group (ts := [i64]) (P := fun (needBv, ()) mN =>
                              ml = mN ∧ ((gBv >>> 32 = 0#64 ∧ needBv = 1#64) ∨
                                (gBv >>> 32 ≠ 0#64 ∧ needBv = 2#64)))
                          · ftactic => rintro _Jn ⟨needBv, ⟨⟩⟩ mN ⟨rfl, hNeed⟩
                            fsteps_nogrp
                            · ftactic =>
                                exact hQ 5#64 st' ml (Or.inr (Or.inr rfl)) hWf' hExt'
                                  (fun h => absurd h (by decide))
                                  (fun _ => vk_gcd_close_err hRm (vk_ball_hide_elim hmLHide))
                            · ftactic =>
                                rcases hNeed with ⟨hHi0, rfl⟩ | ⟨hHiNz, rfl⟩
                                · have hFit1 := vk_gcd_fit_of_not_lt hWf' (need := 1)
                                    (by decide) (by assumption)
                                  have hLt32 : gBv.toNat < 2 ^ 32 := by
                                    have := congrArg BitVec.toNat hHi0
                                    rw [hHiNat] at this; dsimp at this; omega
                                  obtain ⟨hWf1, hExt1, hInG1, hVal1, okL0, okLen, og0, og1,
                                    og2, og3, hmFin⟩ := vk_gcd_store_u64_1_mem hRm hWf'
                                      hFit1 (by omega) hLt32 (fperm% (vk_ball_hide_elim hmArHide))
                                  have hmFinHide := vk_ball_hide_intro hmFin
                                  clear hmFin hmLHide hmArHide
                                  have hAdd1 := vk_gcd_add_len_bv (len := st'.len) (k := 1)
                                    (by omega)
                                  rw [Nat.mod_eq_of_lt hLt32] at hLoMask
                                  dsimp only [gBv] at hLoMask ⊢; rw [hLoMask]
                                  sym =>
                                    ftactic => apply vkAlg_wp_store64 okL0
                                    fsteps_nogrp; ftactic =>
                                      apply wp_join_group (ts := []) (P := fun () mJ =>
                                        mJ = storeMem ml i64
                                          (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64))
                                          (BitVec.ofNat 64 gBv.toNat))
                                      · rintro _Jh ⟨⟩ mJ rfl
                                        sym =>
                                          fsteps_nogrp; ftactic =>
                                            rw [hAdd1]; apply vkAlg_wp_store64 okLen
                                          fsteps_nogrp; ftactic => apply vkAlg_wp_store64 og0
                                          fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og1
                                          fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og2
                                          fsteps_nogrp; ftactic =>
                                            apply vkAlg_wp_store64_imm og3
                                            exact hQ 1#64 _ _ (Or.inl rfl) hWf1
                                              (vkAlgArenaExtends_trans hExt' hExt1)
                                              (fun _ => ⟨_, hInG1, rfl, by
                                                rw [hVal1, hGBvNat, hVaEq, hVbEq, hGcdEq],
                                                vk_ball_hide_elim hmFinHide⟩)
                                              (fun h => absurd rfl h)
                                      intro Jh hJh; sym => fsteps_nogrp; ftactic => rfl
                                · have hFit2 := vk_gcd_fit_of_not_lt hWf' (need := 2)
                                    (by decide) (by assumption)
                                  have hHiPos : 0 < gBv.toNat / 2 ^ 32 := by
                                    apply Nat.pos_of_ne_zero; intro h0
                                    exact hHiNz (BitVec.eq_of_toNat_eq (by rw [hHiNat, h0]; rfl))
                                  obtain ⟨hWf2, hExt2, hInG2, hVal2, okL0, okL1, okLen, og0,
                                    og1, og2, og3, hmFin⟩ := vk_gcd_store_u64_2_mem hRm hWf'
                                      hFit2 hHiPos (fperm% (vk_ball_hide_elim hmArHide))
                                  have hmFinHide := vk_ball_hide_intro hmFin
                                  clear hmFin hmLHide hmArHide
                                  have hAdd2 := vk_gcd_add_len_bv (len := st'.len) (k := 2)
                                    (by omega)
                                  dsimp only [gBv] at hLoMask hHiBvEq ⊢; rw [hLoMask]
                                  sym =>
                                    ftactic => apply vkAlg_wp_store64 okL0
                                    fsteps_nogrp; ftactic =>
                                      apply wp_join_group (ts := []) (P := fun () mJ =>
                                        mJ = storeMem (storeMem ml i64
                                          (limbsPtr + BitVec.ofNat 64 st'.len * (8 : BitVec 64))
                                          (BitVec.ofNat 64 (gBv.toNat % 2 ^ 32))) i64
                                          (limbsPtr + (BitVec.ofNat 64 st'.len + 1#64) *
                                            (8 : BitVec 64)) (BitVec.ofNat 64 (gBv.toNat / 2 ^ 32)))
                                      · rintro _Jh ⟨⟩ mJ rfl
                                        sym =>
                                          fsteps_nogrp; ftactic =>
                                            rw [hAdd2]; apply vkAlg_wp_store64 okLen
                                          fsteps_nogrp; ftactic => apply vkAlg_wp_store64 og0
                                          fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og1
                                          fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og2
                                          fsteps_nogrp; ftactic =>
                                            apply vkAlg_wp_store64_imm og3
                                            exact hQ 1#64 _ _ (Or.inl rfl) hWf2
                                              (vkAlgArenaExtends_trans hExt' hExt2)
                                              (fun _ => ⟨_, hInG2, rfl, by
                                                rw [hVal2, hGBvNat, hVaEq, hVbEq, hGcdEq],
                                                vk_ball_hide_elim hmFinHide⟩)
                                              (fun h => absurd rfl h)
                                      intro Jh hJh
                                      sym =>
                                        fsteps_nogrp; ftactic =>
                                          rw [hHiBvEq]; apply vkAlg_wp_store64 okL1
                                        fsteps_nogrp; ftactic => rfl
                          · ftactic => intro Jn hJn
                            fsteps_nogrp
                            · ftactic => exact ⟨rfl, Or.inr ⟨by assumption, rfl⟩⟩
                            · ftactic => exact ⟨rfl, Or.inl ⟨by assumption, rfl⟩⟩
                        · ftactic => intro Jb hJb
                          fsteps_nogrp; ftactic =>
                            (try dsimp only); rw [hI1]; apply vkAlg_wp_load64 hVRo.2.2.2.2.2.1
                          fsteps_nogrp
                          · ftactic =>
                              have hv2 := vk_gcd_len2_of_eq hVL64 (by assumption)
                              (try dsimp only); rw [hI1]; apply vkAlg_wp_load64 hVRo.2.2.2.2.1
                            fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 (vk_gcd_load_limb1 hWf' hInV hv2
                                (fperm% (vk_ball_hide_elim hmArHide) :
                                  (VkAlgU64ArrayAt limbsPtr st'.limbs ⋆ _) ml))
                            fsteps_nogrp; ftactic =>
                              exact ⟨rfl, (vk_gcd_two_limbs_val hInV.2 hvPos hvLe2).2 hv2⟩
                          · ftactic => exact ⟨rfl, vk_gcd_len1_val hInV hvPos hvLe2 (by assumption)⟩
                      · ftactic => intro Ja hJa
                        fsteps_nogrp; ftactic =>
                          (try dsimp only); rw [hI0]; apply vkAlg_wp_load64 hURo.2.2.2.2.2.1
                        fsteps_nogrp
                        · ftactic =>
                            have hu2 := vk_gcd_len2_of_eq hUL64 (by assumption)
                            (try dsimp only); rw [hI0]; apply vkAlg_wp_load64 hURo.2.2.2.2.1
                          fsteps_nogrp; ftactic =>
                            apply vkAlg_wp_load64 (vk_gcd_load_limb1 hWf' hInU hu2
                              (fperm% (vk_ball_hide_elim hmArHide) :
                                (VkAlgU64ArrayAt limbsPtr st'.limbs ⋆ _) ml))
                          fsteps_nogrp; ftactic =>
                            exact ⟨rfl, (vk_gcd_two_limbs_val hInU.2 huPos huLe2).2 hu2⟩
                        · ftactic => exact ⟨rfl, vk_gcd_len1_val hInU huPos huLe2 (by assumption)⟩
                    · ftactic => rfl
                  · ftactic => rfl
              · ftactic =>
                  have hv0 : v.len = 0 := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
                  let ru : VkAlgNumModel := ⟨u.off, u.len, 0, 0⟩
                  obtain ⟨og0, og1, og2, og3, ⟨_, hMg1⟩, _, _, hmG⟩ := vkAlgNumSlot_store_steps ru
                    hURo.1 hURo.2.1 (by dsimp [ru]; omega) (by dsimp [ru]; omega)
                    (fperm% (vk_ball_hide_elim hmLHide) : (VkAlgNumSlot outGPtr ⋆ _) ml)
                  have hURo1 := vkAlgNumAt_to_ro (fperm% hMg1 : (VkAlgNumAt tmpPtr u ⋆ _) _)
                  have hmGHide := vk_ball_hide_intro hmG; clear hmG hMg1 hmLHide
                  (try dsimp only); rw [hI0]; apply vkAlg_wp_load64 hURo.2.2.2.2.1
                fsteps_nogrp; ftactic => apply vkAlg_wp_store64 og0
                fsteps_nogrp; ftactic =>
                  (try dsimp only); rw [hI0]; apply vkAlg_wp_load64 hURo1.2.2.2.2.2.1
                fsteps_nogrp; ftactic => apply vkAlg_wp_store64 og1
                fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og2
                fsteps_nogrp; ftactic =>
                  apply vkAlg_wp_store64_imm og3
                  apply hQ 1#64 st' _ (Or.inl rfl) hWf' hExt'
                  · intro _; refine ⟨ru, vk_gcd_num_nonneg hInU, rfl, ?_,
                      vk_gcd_close_ok hRm (fperm% (vk_ball_hide_elim hmGHide))⟩
                    have hV0Val : vkAlgLimbsVal (vkAlgNumSlice st'.limbs v) = 0 := by
                      simp [vkAlgNumSlice, hv0, vkAlgLimbsVal]
                    rw [← hGcdEq, hV0Val, Nat.gcd_zero_right]; rfl
                  · intro h; exact absurd rfl h
  · intro J0 hJ0
    sym =>
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hARo.2.2.2.2.2.1
      fsteps_nogrp
      · ftactic =>
          have ha0 := vkAlg_bv64_eq0_nat hARo.2.1 (by assumption)
          apply vkAlg_wp_load64 hBRo.2.2.2.2.2.1
        fsteps_nogrp
        · ftactic =>
            have hb0 := vkAlg_bv64_eq0_nat hBRo.2.1 (by assumption)
            let rz : VkAlgNumModel := ⟨st.len, 0, 0, 0⟩
            obtain ⟨og0, og1, og2, og3, hmG⟩ := vkAlgNumSlot_store rz (by dsimp [rz]; omega)
              (by dsimp [rz]; omega) (by dsimp [rz]; omega) (by dsimp [rz]; omega)
              (fperm% (vk_ball_hide_elim hmEqHide) : (VkAlgNumSlot outGPtr ⋆ _) m)
            have hmGHide := vk_ball_hide_intro hmG; clear hmG hmEqHide hSpHide
            apply vkAlg_wp_load64 hLdLen0
          fsteps_nogrp; ftactic => apply vkAlg_wp_store64 og0
          fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og1
          fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og2
          fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64_imm og3
            apply hQ 1#64 st _ (Or.inl rfl) hWf (vkAlgArenaExtends_refl st)
            · intro _; exact ⟨rz, ⟨by dsimp [rz]; omega, vkAlgNumWf_mk (by omega) (Nat.zero_le _)
                (by omega) (fun _ => rfl) (fun _ hk => by omega) (fun hp => by omega)⟩, rfl,
                by simp [vkAlgNumSlice, rz, ha0, hb0, vkAlgLimbsVal],
                fperm% (vkAlg_sep_eq_to_pred hRm
                  (fperm% (vk_ball_hide_elim hmGHide) : (_ ⋆ Eq mR) _))⟩
            · intro h; exact absurd rfl h
        · ftactic => exact ⟨rfl, Or.inr (Nat.ne_of_gt (vkAlg_bv64_ne0_pos (by assumption)))⟩
      · ftactic => exact ⟨rfl, Or.inl (Nat.ne_of_gt (vkAlg_bv64_ne0_pos (by assumption)))⟩

/-! ## 3. Function 8: `brep_vkalg_ball_eval_poly1_wp` -/

private theorem vk_ballNorm_idempotent {b : VkAlgBall}
    (h : b.mid.natAbs ≤ vkAlgBallMantMax ∧ b.rad ≤ vkAlgBallMantMax) (fuel : Nat) :
    vkAlgBallNorm fuel b = b := by
  cases fuel with
  | zero => rfl
  | succ k => unfold vkAlgBallNorm; simp [h]

private theorem vk_ballNorm_fuel_indep {b : VkAlgBall} {f1 f2 : Nat}
    (h1 : b.mid.natAbs ≤ 2 ^ (28 + f1) ∧ b.rad ≤ 2 ^ (28 + f1) + 2)
    (h2 : b.mid.natAbs ≤ 2 ^ (28 + f2) ∧ b.rad ≤ 2 ^ (28 + f2) + 2) :
    vkAlgBallNorm f1 b = vkAlgBallNorm f2 b := by
  induction f1 generalizing b f2 with
  | zero =>
    have hbd : b.mid.natAbs ≤ vkAlgBallMantMax ∧ b.rad ≤ vkAlgBallMantMax := by
      unfold vkAlgBallMantMax; omega
    exact (vk_ballNorm_idempotent hbd f2).symm
  | succ k1 ih =>
    cases f2 with
    | zero =>
      have hbd : b.mid.natAbs ≤ vkAlgBallMantMax ∧ b.rad ≤ vkAlgBallMantMax := by
        unfold vkAlgBallMantMax; omega
      exact vk_ballNorm_idempotent hbd (k1 + 1)
    | succ k2 =>
      unfold vkAlgBallNorm
      split
      · rfl
      · apply ih
        · unfold vkAlgBallHalfStep; dsimp only
          have hp : 2 ^ (28 + (k1 + 1)) = 2 * 2 ^ (28 + k1) := by
            rw [show 28 + (k1 + 1) = (28 + k1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          omega
        · unfold vkAlgBallHalfStep; dsimp only
          have hp : 2 ^ (28 + (k2 + 1)) = 2 * 2 ^ (28 + k2) := by
            rw [show 28 + (k2 + 1) = (28 + k2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          omega

private theorem vk_ballNorm_step64 {b : VkAlgBall}
    (hNot : ¬ (b.mid.natAbs ≤ vkAlgBallMantMax ∧ b.rad ≤ vkAlgBallMantMax))
    (hSmall : b.mid.natAbs ≤ 2 ^ 61 ∧ b.rad ≤ 2 ^ 61 + 2) :
    vkAlgBallNorm 64 (vkAlgBallHalfStep b) = vkAlgBallNorm 64 b := by
  have hUnf : vkAlgBallNorm 64 b = vkAlgBallNorm 63 (vkAlgBallHalfStep b) := by
    simp only [vkAlgBallNorm, hNot, ↓reduceIte]
  rw [hUnf]
  apply vk_ballNorm_fuel_indep (f1 := 64) (f2 := 63)
  · unfold vkAlgBallHalfStep; dsimp only; omega
  · unfold vkAlgBallHalfStep; dsimp only; omega

private theorem vk_ball_bv64_sar1_toInt (x : BitVec 64) :
    (x.sshiftRight 1).toInt = x.toInt / 2 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl

private theorem vk_ball_bv64_toInt_add {x y : BitVec 64}
    (h : -(2 ^ 63 : Int) ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt < 2 ^ 63) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem vk_ball_bv64_toInt_sub {x y : BitVec 64}
    (h : -(2 ^ 63 : Int) ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt < 2 ^ 63) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem vk_ball_bv64_toInt_mul {x y : BitVec 64}
    (h : -(2 ^ 63 : Int) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ 63) :
    (x * y).toInt = x.toInt * y.toInt := by
  rw [BitVec.toInt_mul, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem vk_ball_bv64_toInt_ofNat {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, vkAlg_bv64_ofNat_toNat (by omega)]
  simp [show 2 * n < 2 ^ 64 by omega]

private theorem vk_ball_bv64_ofInt_toInt {z : Int} (h1 : -(2 ^ 63 : Int) ≤ z) (h2 : z < 2 ^ 63) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem vk_ball_not_slt_le {x y : BitVec 64} (h : x.slt y = false) :
    y.toInt ≤ x.toInt :=
  Classical.byContradiction fun hlt =>
    Bool.false_ne_true (h ▸ (BitVec.slt_iff_toInt_lt (x := x) (y := y)).mpr (by omega))

private theorem vk_ball_slt_mmax_ok {x : BitVec 64}
    (h1 : x.slt (0 - 536870912#64) = false) (h2 : (536870912#64 : BitVec 64).slt x = false) :
    x.toInt.natAbs ≤ vkAlgBallMantMax := by
  have ha := vk_ball_not_slt_le h1; have hb := vk_ball_not_slt_le h2
  have hC1 : (0 - 536870912#64 : BitVec 64).toInt = -536870912 := by decide
  have hC2 : (536870912#64 : BitVec 64).toInt = 536870912 := by decide
  unfold vkAlgBallMantMax; omega

private theorem vk_ball_slt_emax_ok {x : BitVec 64}
    (h1 : x.slt (0 - 1000000#64) = false) (h2 : (1000000#64 : BitVec 64).slt x = false) :
    -vkAlgBallExpMax ≤ x.toInt ∧ x.toInt ≤ vkAlgBallExpMax := by
  have ha := vk_ball_not_slt_le h1; have hb := vk_ball_not_slt_le h2
  have hC1 : (0 - 1000000#64 : BitVec 64).toInt = -1000000 := by decide
  have hC2 : (1000000#64 : BitVec 64).toInt = 1000000 := by decide
  unfold vkAlgBallExpMax; omega

private theorem vk_ball_contains_const (c : Int) :
    vkAlgBallContains ⟨c, 0, 0⟩ (CReal.ofRat (c : Rat)) := by
  unfold vkAlgBallContains vkAlgBallLo vkAlgBallHi vkAlgPow2Real dyadicVal
  simp only [Int.ofNat_zero, Int.sub_zero, Int.add_zero, Int.le_refl, ↓reduceIte,
    Int.toNat_zero, Rat.pow_zero, Rat.mul_one, Rat.intCast_one]
  change CReal.ofRat (c : Rat) * (1 : CReal) ≤ _ ∧ _ ≤ CReal.ofRat (c : Rat) * (1 : CReal)
  rw [CReal.mul_one]; exact ⟨CReal.le_refl _, CReal.le_refl _⟩

private theorem vk_ball_sign_real_sound {b : VkAlgBall} {v : CReal}
    (hc : vkAlgBallContains b v) :
    ((b.rad : Int) < b.mid → vkAlgRealHasSign v 1) ∧
    (b.mid < -(b.rad : Int) → vkAlgRealHasSign v (-1)) := by
  have hp : (0 : CReal) < vkAlgPow2Real b.exp := by
    unfold vkAlgPow2Real; apply (vkAlg_ofRat_lt_iff 0 _).mpr
    unfold dyadicVal; split
    · rw [Rat.intCast_one, Rat.one_mul]; exact Rat.pow_pos (by decide)
    · rw [Rat.intCast_one, Rat.div_def, Rat.one_mul]
      exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))
  constructor
  · intro hPos; left; refine ⟨rfl, ?_⟩
    have hlo : (0 : CReal) < vkAlgBallLo b := by
      unfold vkAlgBallLo
      have h1 := vkAlg_ofInt_pos (by omega : 0 < b.mid - (b.rad : Int))
      have h2 := vkAlg_mul_lt_of_pos_right h1 hp
      rwa [CReal.zero_mul] at h2
    exact (vkAlg_lt_iff 0 v).mpr ⟨CReal.le_trans hlo.1 hc.1, fun hle =>
      (vkAlg_lt_iff 0 _).mp hlo |>.2 (CReal.le_trans hc.1 hle)⟩
  · intro hNeg; right; left; refine ⟨rfl, ?_⟩
    have hhi : vkAlgBallHi b < (0 : CReal) := by
      unfold vkAlgBallHi
      have h1 : CReal.ofRat ((b.mid + (b.rad : Int) : Int) : Rat) < (0 : CReal) := by
        rw [show (0 : CReal) = CReal.ofRat ((0 : Int) : Rat) from rfl]
        exact (vkAlg_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr (by omega))
      have h2 := vkAlg_mul_lt_of_pos_right h1 hp
      rwa [CReal.zero_mul] at h2
    exact (vkAlg_lt_iff v 0).mpr ⟨CReal.le_trans hc.2 hhi.1, fun hle =>
      (vkAlg_lt_iff _ 0).mp hhi |>.2 (CReal.le_trans hle hc.2)⟩

private theorem vk_ball_half_dec {m : Int} {r : Nat}
    (hNot : ¬ (m.natAbs ≤ vkAlgBallMantMax ∧ r ≤ vkAlgBallMantMax)) :
    (m / 2).natAbs + (r + 2) / 2 < m.natAbs + r := by
  unfold vkAlgBallMantMax at hNot; omega

private theorem vk_ball_mul_init {accM accR accE absAm absXm : BitVec 64} {ball : VkAlgBall}
    (hAMBd : accM.toInt.natAbs ≤ vkAlgBallMantMax) (hARBd : accR.toNat ≤ vkAlgBallMantMax)
    (hAE1 : -vkAlgBallExpMax ≤ accE.toInt) (hAE2 : accE.toInt ≤ vkAlgBallExpMax + 64)
    (hBMBd : ball.mid.natAbs ≤ vkAlgBallMantMax) (hBRBd : ball.rad ≤ vkAlgBallMantMax)
    (hBEBd : -vkAlgBallExpMax ≤ ball.exp ∧ ball.exp ≤ vkAlgBallExpMax)
    (hAbsAm : absAm.toNat = accM.toInt.natAbs) (hAbsXm : absXm.toNat = ball.mid.natAbs) :
    let pm := accM * BitVec.ofInt 64 ball.mid
    let pr := absAm * BitVec.ofNat 64 ball.rad + absXm * accR + accR * BitVec.ofNat 64 ball.rad
    let pe := accE + BitVec.ofInt 64 ball.exp
    pm.toInt.natAbs ≤ 2 ^ 61 ∧ pr.toNat ≤ 2 ^ 61 + 2 ∧
    -2000000 ≤ pe.toInt ∧ pe.toInt ≤ 2000064 + 64 ∧
    vkAlgBallNorm 64 ⟨pm.toInt, pr.toNat, pe.toInt⟩ =
      vkAlgBallMul ⟨accM.toInt, accR.toNat, accE.toInt⟩ ball ∧
    ∃ rem : Nat, rem ≤ 34 ∧ pm.toInt.natAbs ≤ 2 ^ (28 + rem) ∧
      pr.toNat ≤ 2 ^ (28 + rem) + 2 ∧ pe.toInt + (rem : Int) ≤ 2000064 + 34 := by
  have hMmaxV : vkAlgBallMantMax = 536870912 := rfl
  have hEmaxV : vkAlgBallExpMax = 1000000 := rfl
  have hBMInt := vk_ball_bv64_ofInt_toInt (z := ball.mid) (by omega) (by omega)
  have hBRNat := vkAlg_bv64_ofNat_toNat (n := ball.rad) (by omega)
  have hBEInt := vk_ball_bv64_ofInt_toInt (z := ball.exp) (by omega) (by omega)
  have h1 : accM.toInt.natAbs * ball.mid.natAbs ≤ 536870912 * 536870912 :=
    Nat.mul_le_mul hAMBd hBMBd
  have h2 : accM.toInt.natAbs * ball.rad ≤ 536870912 * 536870912 := Nat.mul_le_mul hAMBd hBRBd
  have h3 : ball.mid.natAbs * accR.toNat ≤ 536870912 * 536870912 := Nat.mul_le_mul hBMBd hARBd
  have h4 : accR.toNat * ball.rad ≤ 536870912 * 536870912 := Nat.mul_le_mul hARBd hBRBd
  have hAbsM : (accM.toInt * ball.mid).natAbs = accM.toInt.natAbs * ball.mid.natAbs :=
    Int.natAbs_mul _ _
  have hPmInt : (accM * BitVec.ofInt 64 ball.mid).toInt = accM.toInt * ball.mid := by
    rw [vk_ball_bv64_toInt_mul (by rw [hBMInt]; omega), hBMInt]
  have hPrNat : (absAm * BitVec.ofNat 64 ball.rad + absXm * accR +
      accR * BitVec.ofNat 64 ball.rad).toNat =
      accM.toInt.natAbs * ball.rad + ball.mid.natAbs * accR.toNat + accR.toNat * ball.rad := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, hAbsAm, hAbsXm, hBRNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hPeInt : (accE + BitVec.ofInt 64 ball.exp).toInt = accE.toInt + ball.exp := by
    rw [vk_ball_bv64_toInt_add (by rw [hBEInt]; omega), hBEInt]
  refine ⟨by rw [hPmInt, hAbsM]; omega, by rw [hPrNat]; omega, by rw [hPeInt]; omega,
    by rw [hPeInt]; omega, by unfold vkAlgBallMul; dsimp only; rw [hPmInt, hPrNat, hPeInt],
    34, Nat.le_refl _, by rw [hPmInt, hAbsM]; omega, by rw [hPrNat]; omega,
    by rw [hPeInt]; omega⟩

private theorem vk_ball_num_val_eq_single {limbs : List Nat} {n : VkAlgNumModel}
    (hWf : VkAlgNumWf limbs n) (hLen1 : n.len = 1) :
    let mag := limbs.getD n.off 0
    mag < 2 ^ 32 ∧
    vkAlgNumVal limbs n = (if n.neg = 1 then -(mag : Int) else (mag : Int)) := by
  have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  have hBd : limbs.getD n.off 0 < 2 ^ 32 := by
    have := hWf.2.2.2.2.1 0 (by omega); simpa [hBaseV] using this
  have hSl : vkAlgNumSlice limbs n = [limbs.getD n.off 0] := by
    apply List.ext_getElem
    · rw [vkAlgNumSlice_length hWf.1 hWf.2.1, hLen1]; rfl
    · intro k hk1 hk2
      have hk0 : k = 0 := by simp at hk2; omega
      subst hk0
      have hg := vkAlgNumSlice_getD hWf.1 hWf.2.1 (k := 0) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at hg
      simpa using hg
  refine ⟨hBd, ?_⟩; unfold vkAlgNumVal; rw [hSl]; simp [vkAlgLimbsVal]

private theorem vk_ball_abs_branches {x : BitVec 64} (h : x.toInt.natAbs ≤ 2 ^ 62) :
    (x.slt 0#64 = true → (0#64 - x).toNat = x.toInt.natAbs) ∧
    (x.slt 0#64 = false → x.toNat = x.toInt.natAbs) := by
  constructor
  · intro hlt
    have hNeg : x.toInt < 0 := (BitVec.slt_iff_toInt_lt (x := x) (y := 0#64)).mp hlt
    have hSubInt : (0#64 - x).toInt = -x.toInt := by
      rw [vk_ball_bv64_toInt_sub (by simp; omega)]; simp
    have hEq := BitVec.toInt_eq_toNat_cond (x := 0#64 - x)
    rw [hSubInt] at hEq; split at hEq <;> omega
  · intro hge
    have hGe : 0 ≤ x.toInt := vk_ball_not_slt_le hge
    have hEq := BitVec.toInt_eq_toNat_cond (x := x)
    split at hEq <;> omega

private theorem vk_ball_rshift_succ (rBv : BitVec 64) {s : Nat}
    (hr : rBv.toNat ≤ 2 ^ 61 + 2) (hs : s < 34) :
    ((rBv + (2#64 <<< s) - 2#64) >>> s + 2#64) >>> 1 =
      (rBv + (2#64 <<< (s + 1)) - 2#64) >>> (s + 1) := by
  have hp : 2 ^ s ≤ 2 ^ 34 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPowPos : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have h2s : (2#64 <<< s).toNat = 2 * 2 ^ s := by
    rw [BitVec.toNat_shiftLeft, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  have h2s1 : (2#64 <<< (s + 1)).toNat = 2 * 2 ^ (s + 1) := by
    rw [BitVec.toNat_shiftLeft, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]
  have hSubS : (rBv + (2#64 <<< s) - 2#64).toNat = rBv.toNat + 2 * 2 ^ s - 2 := by
    have hAdd : (rBv + (2#64 <<< s)).toNat = rBv.toNat + 2 * 2 ^ s := by
      rw [BitVec.toNat_add, h2s, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hAdd]; show 2 ≤ _; omega), hAdd]; rfl
  have hSubS1 : (rBv + (2#64 <<< (s + 1)) - 2#64).toNat = rBv.toNat + 2 * 2 ^ (s + 1) - 2 := by
    have hAdd : (rBv + (2#64 <<< (s + 1))).toNat = rBv.toNat + 2 * 2 ^ (s + 1) := by
      rw [BitVec.toNat_add, h2s1, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hAdd]; show 2 ≤ _; rw [Nat.pow_succ]; omega),
      hAdd]; rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ushiftRight, hSubS,
    BitVec.toNat_ushiftRight, hSubS1, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, show (2#64 : BitVec 64).toNat = 2 from rfl]
  have hDivLe : (rBv.toNat + 2 * 2 ^ s - 2) / 2 ^ s ≤ rBv.toNat + 2 * 2 ^ s :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  rw [Nat.mod_eq_of_lt (by omega), Nat.pow_one,
    show (rBv.toNat + 2 * 2 ^ s - 2) / 2 ^ s + 2 =
      (rBv.toNat + 2 * 2 ^ s - 2 + 2 ^ s * 2) / 2 ^ s by
        rw [Nat.add_mul_div_left _ _ hPowPos],
    Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  congr 1; rw [Nat.pow_succ]; omega

public theorem brep_vkalg_ball_norm_k_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgBallNormKSpec xs m Q X →
      Func.wp Γ brep_vkalg_ball_norm_k.body xs m Q X := by
  dsimp [brep_vkalg_ball_norm_k]
  rintro ⟨mBv, rBv, ⟨⟩⟩ m Q X ⟨hMBd, hRBd, hQ⟩
  unfold Func.wp brep_vkalg_ball_norm_k_body
  have hMmaxV : vkAlgBallMantMax = 536870912 := rfl
  sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (mc, rc, s, ()) ml =>
      m = ml ∧ s.toNat ≤ 34 ∧
      mc = mBv.sshiftRight s.toNat ∧
      rc = (rBv + (2#64 <<< s.toNat) - 2#64) >>> s.toNat ∧
      mc.toInt.natAbs ≤ 2 ^ (28 + (34 - s.toNat)) ∧
      rc.toNat ≤ 2 ^ (28 + (34 - s.toNat)) + 2 ∧
      ∀ e : Int, vkAlgBallNorm 64 ⟨mBv.toInt, rBv.toNat, e⟩ =
        vkAlgBallNorm 64 ⟨mc.toInt, rc.toNat, e + (s.toNat : Int)⟩)
    (μ := fun (_, _, s, ()) => 34 - s.toNat)
  · fjump
    have hR0 : (rBv + (2#64 <<< 0) - 2#64) >>> 0 = rBv := by bv_omega
    have h0Nat : BitVec.toNat (0 : BitVec 64) = 0 := rfl
    refine ⟨rfl, by decide, by rw [h0Nat]; simp, by rw [h0Nat]; exact hR0.symm,
      by rw [h0Nat]; omega, by rw [h0Nat]; omega, fun e => by rw [h0Nat]; simp⟩
  · rename_i ih hSLe hMcEq hRcEq hMcR hRcR hNormAll
    apply wp_join_group (ts := []) (P := fun () mlB =>
      m = mlB ∧ ¬ (mc.toInt.natAbs ≤ vkAlgBallMantMax ∧ rc.toNat ≤ vkAlgBallMantMax))
    · rintro _Jb ⟨⟩ mlB ⟨rfl, hNot⟩
      have hSLt : s.toNat < 34 :=
        Classical.byContradiction fun hGe => by
          have hs34 : s.toNat = 34 := by omega
          rw [hs34] at hMcR hRcR; exact hNot ⟨by omega, by omega⟩
      have hS1 : (s + 1).toNat = s.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hPow : 2 ^ (28 + (34 - s.toNat)) = 2 * 2 ^ (28 + (34 - (s.toNat + 1))) := by
        rw [show 28 + (34 - s.toNat) = (28 + (34 - (s.toNat + 1))) + 1 by omega,
          Nat.pow_succ, Nat.mul_comm]
      have hPowLe61 : 2 ^ (28 + (34 - s.toNat)) ≤ 2 ^ 62 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hMc1 : (mc.sshiftRight 1).toInt = mc.toInt / 2 := vk_ball_bv64_sar1_toInt mc
      have hRc1 : ((rc + 2) >>> 1).toNat = (rc.toNat + 2) / 2 := by
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
      have hMcS1 : mc.sshiftRight 1 = mBv.sshiftRight (s.toNat + 1) := by
        rw [hMcEq, ← BitVec.sshiftRight_add]
      have hRcS1 : (rc + 2) >>> 1 = (rBv + (2#64 <<< (s.toNat + 1)) - 2#64) >>> (s.toNat + 1) := by
        rw [hRcEq]; exact vk_ball_rshift_succ rBv hRBd hSLt
      have hMcLe61 : mc.toInt.natAbs ≤ 2 ^ 61 := by
        by_cases h0 : s.toNat = 0
        · rw [hMcEq, h0]; simpa using hMBd
        · have hPL : 2 ^ (28 + (34 - s.toNat)) ≤ 2 ^ 61 :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have hRcLe61 : rc.toNat ≤ 2 ^ 61 + 2 := by
        by_cases h0 : s.toNat = 0
        · rw [hRcEq, h0]
          have hR0 : (rBv + (2#64 <<< 0) - 2#64) >>> 0 = rBv := by bv_omega
          rw [hR0]; exact hRBd
        · have hPL : 2 ^ (28 + (34 - s.toNat)) ≤ 2 ^ 61 :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
      sym =>
        fsteps_nogrp
        · ftactic => rw [hS1]; omega
        · ftactic =>
          refine ⟨rfl, by rw [hS1]; omega, by rw [hS1]; exact hMcS1, by rw [hS1]; exact hRcS1,
            by rw [hS1, hMc1]; omega, by rw [hS1, hRc1]; omega, fun e => ?_⟩
          rw [hS1, hMc1, hRc1, hNormAll e]
          have hStep := vk_ballNorm_step64 (b := ⟨mc.toInt, rc.toNat, e + (s.toNat : Int)⟩)
            hNot ⟨hMcLe61, hRcLe61⟩
          rw [← hStep]; unfold vkAlgBallHalfStep
          have hEAdd : e + ((s.toNat + 1 : Nat) : Int) = e + (s.toNat : Int) + 1 := by omega
          rw [hEAdd]
    · intro Jb hJb; sym =>
      fsteps_nogrp
      · ftactic =>
        have hLt := (BitVec.slt_iff_toInt_lt (x := mc) (y := 0 - 536870912#64)).mp (by assumption)
        have hC : (0 - 536870912#64 : BitVec 64).toInt = -536870912 := by decide
        exact ⟨rfl, by omega⟩
      · ftactic =>
        have hGt := (BitVec.slt_iff_toInt_lt (x := 536870912#64) (y := mc)).mp (by assumption)
        have hC : (536870912#64 : BitVec 64).toInt = 536870912 := by decide
        exact ⟨rfl, by omega⟩
      · ftactic =>
        have : BitVec.toNat (536870912 : BitVec 64) = 536870912 := rfl
        exact ⟨rfl, by omega⟩
      · ftactic => exact hSLe
      · ftactic =>
        have hMcOk := vk_ball_slt_mmax_ok (x := mc) (by assumption) (by assumption)
        exact hMcEq ▸ hMcOk
      · ftactic =>
        have hRcOk : rc.toNat ≤ vkAlgBallMantMax := by
          have : BitVec.toNat (536870912 : BitVec 64) = 536870912 := rfl; omega
        exact hRcEq ▸ hRcOk
      · ftactic =>
        have hMcOk := vk_ball_slt_mmax_ok (x := mc) (by assumption) (by assumption)
        have hRcOk : rc.toNat ≤ vkAlgBallMantMax := by
          have : BitVec.toNat (536870912 : BitVec 64) = 536870912 := rfl; omega
        intro e; rw [hNormAll e, vk_ballNorm_idempotent ⟨hMcOk, hRcOk⟩, hMcEq, hRcEq]

private theorem vk_ball_addInt_eq0 {m : Int} {r : Nat} {c : Int} (hc : c ≠ 0) :
    vkAlgBallNorm 64 ⟨m + c, r, 0⟩ = vkAlgBallAddInt ⟨m, r, 0⟩ c := by
  unfold vkAlgBallAddInt; dsimp only
  simp only [hc, ↓reduceIte]

private theorem vk_ball_addInt_pos_gt29 {m : Int} {r : Nat} {e c : Int}
    (hc : c ≠ 0) (he : 29 < e) :
    vkAlgBallNorm 64 ⟨m, r + 1, e⟩ = vkAlgBallAddInt ⟨m, r, e⟩ c := by
  unfold vkAlgBallAddInt; dsimp only
  simp only [hc, show e ≠ 0 by omega, show 0 < e by omega, show ¬ (e ≤ 29) by omega, ↓reduceIte]

private theorem vk_ball_addInt_neg_gt29 {m : Int} {r : Nat} {e c : Int}
    (hc : c ≠ 0) (he : e < -29) (hcBd : c.natAbs ≤ vkAlgBallMantMax) :
    vkAlgBallNorm 64 ⟨c, 1, 0⟩ = vkAlgBallAddInt ⟨m, r, e⟩ c := by
  unfold vkAlgBallAddInt; dsimp only
  simp only [hc, show e ≠ 0 by omega, show ¬ (0 < e) by omega, show ¬ (-e ≤ 29) by omega,
    ↓reduceIte]
  exact vk_ballNorm_idempotent ⟨hcBd, by unfold vkAlgBallMantMax; dsimp only; omega⟩ 64

private theorem vk_ball_sle_true {x y : BitVec 64} (h : x.sle y = true) : x.toInt ≤ y.toInt :=
  (BitVec.sle_iff_toInt_le (x := x) (y := y)).mp h

private theorem vk_ball_sle_false {x y : BitVec 64} (h : x.sle y = false) : y.toInt < x.toInt :=
  Classical.byContradiction fun hle =>
    Bool.false_ne_true (h ▸ (BitVec.sle_iff_toInt_le (x := x) (y := y)).mpr (by omega))

private theorem vk_ball_addRaw_eq_addInt {nm nr ne ckBv am2 ar2 ae2 : BitVec 64}
    (hCkBd : ckBv.toInt.natAbs ≤ vkAlgBallMantMax) (hCkNe0 : ckBv.toInt ≠ 0)
    (hAm : am2.toInt =
      (if ne.toInt = 0 then nm.toInt + ckBv.toInt
       else if 0 < ne.toInt then
         if ne.toInt ≤ 29 then nm.toInt * ((2 ^ ne.toInt.toNat : Nat) : Int) + ckBv.toInt
         else nm.toInt
       else if -ne.toInt ≤ 29 then
         nm.toInt + ckBv.toInt * ((2 ^ (-ne.toInt).toNat : Nat) : Int)
       else ckBv.toInt))
    (hAr : ar2.toNat =
      (if ne.toInt = 0 then nr.toNat
       else if 0 < ne.toInt then
         if ne.toInt ≤ 29 then nr.toNat * 2 ^ ne.toInt.toNat
         else nr.toNat + 1
       else if -ne.toInt ≤ 29 then nr.toNat
       else 1))
    (hAe : ae2.toInt =
      (if ne.toInt = 0 then 0
       else if 0 < ne.toInt then if ne.toInt ≤ 29 then 0 else ne.toInt
       else if -ne.toInt ≤ 29 then ne.toInt else 0)) :
    vkAlgBallNorm 64 ⟨am2.toInt, ar2.toNat, ae2.toInt⟩ =
      vkAlgBallAddInt ⟨nm.toInt, nr.toNat, ne.toInt⟩ ckBv.toInt := by
  rw [hAm, hAr, hAe]
  by_cases h0 : ne.toInt = 0
  · simp only [h0, ↓reduceIte]; exact vk_ball_addInt_eq0 hCkNe0
  · by_cases hp : 0 < ne.toInt
    · by_cases h29 : ne.toInt ≤ 29
      · simp only [h0, hp, h29, ↓reduceIte]; unfold vkAlgBallAddInt; dsimp only
        simp only [hCkNe0, h0, hp, h29, ↓reduceIte]
      · simp only [h0, hp, h29, ↓reduceIte]
        exact vk_ball_addInt_pos_gt29 hCkNe0 (by omega)
    · by_cases hd : -ne.toInt ≤ 29
      · simp only [h0, hp, hd, ↓reduceIte]; unfold vkAlgBallAddInt; dsimp only
        simp only [hCkNe0, h0, hp, hd, ↓reduceIte]
      · simp only [h0, hp, hd, ↓reduceIte]
        exact vk_ball_addInt_neg_gt29 hCkNe0 (by omega) hCkBd

public theorem brep_vkalg_ball_add_m_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgBallAddMSpec xs m Q X →
      Func.wp Γ brep_vkalg_ball_add_m.body xs m Q X := by
  dsimp [brep_vkalg_ball_add_m]
  rintro ⟨mBv, eBv, ckBv, ⟨⟩⟩ m Q X ⟨hMBd, hCkBd, hE1, hE2, hQ⟩
  unfold Func.wp brep_vkalg_ball_add_m_body
  unfold vkAlgBallMantMax at hMBd hCkBd; unfold vkAlgBallExpMax at hE1 hE2
  have hQHide := vk_ball_hide_intro hQ; clear hQ
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  have h29I : (29 : BitVec 64).toInt = 29 := rfl
  sym =>
    fsteps
    · ftactic =>
        have hE0 : eBv.toInt = 0 := congrArg BitVec.toInt (by assumption : eBv = 0)
        have hAdd := vk_ball_bv64_toInt_add (x := mBv) (y := ckBv) (by omega)
        exact (vk_ball_hide_elim hQHide) _ (by rw [hAdd]; omega)
          (by rw [hAdd]; simp only [hE0, ↓reduceIte])
    · ftactic =>
        have hEPos : 0 < eBv.toInt := by
          have := (BitVec.slt_iff_toInt_lt (x := 0) (y := eBv)).mp (by assumption); omega
        have hELe29 : eBv.toInt ≤ 29 := by
          have := vk_ball_sle_true (x := eBv) (y := 29) (by assumption); omega
        have hENat : eBv.toNat = eBv.toInt.toNat := by
          have hEq := BitVec.toInt_eq_toNat_cond (x := eBv); split at hEq <;> omega
        have hMod64 : eBv.toNat % 64 = eBv.toInt.toNat := by
          rw [hENat]; exact Nat.mod_eq_of_lt (by omega)
        have hPowLe : 2 ^ eBv.toInt.toNat ≤ 536870912 :=
          show 2 ^ eBv.toInt.toNat ≤ 2 ^ 29 from Nat.pow_le_pow_right (by omega) (by omega)
        have hScNat : ((1 : BitVec 64) <<< (eBv.toNat % 64)).toNat = 2 ^ eBv.toInt.toNat := by
          rw [hMod64, BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
        have hScInt : ((1 : BitVec 64) <<< (eBv.toNat % 64)).toInt =
            ((2 ^ eBv.toInt.toNat : Nat) : Int) := by
          have hEq := BitVec.toInt_eq_toNat_cond (x := ((1 : BitVec 64) <<< (eBv.toNat % 64)))
          rw [hScNat] at hEq; split at hEq <;> omega
        have hA : (mBv.toInt * ((2 ^ eBv.toInt.toNat : Nat) : Int)).natAbs =
            mBv.toInt.natAbs * 2 ^ eBv.toInt.toNat := by rw [Int.natAbs_mul]; rfl
        have hB1 : (mBv.toInt * ((2 ^ eBv.toInt.toNat : Nat) : Int)).natAbs ≤
            536870912 * 536870912 := hA ▸ Nat.mul_le_mul hMBd hPowLe
        have hMul := vk_ball_bv64_toInt_mul (x := mBv) (y := (1 : BitVec 64) <<< (eBv.toNat % 64))
          (by rw [hScInt]; omega)
        rw [hScInt] at hMul
        have hAdd := vk_ball_bv64_toInt_add (x := mBv * ((1 : BitVec 64) <<< (eBv.toNat % 64)))
          (y := ckBv) (by rw [hMul]; omega)
        rw [hMul] at hAdd
        exact (vk_ball_hide_elim hQHide) _ (by rw [hAdd]; omega)
          (by rw [hAdd]; simp only [show eBv.toInt ≠ 0 by omega, hEPos, hELe29, ↓reduceIte])
    · ftactic =>
        have hEPos : 0 < eBv.toInt := by
          have := (BitVec.slt_iff_toInt_lt (x := 0) (y := eBv)).mp (by assumption); omega
        have hEGt29 : 29 < eBv.toInt := by
          have := vk_ball_sle_false (x := eBv) (y := 29) (by assumption); omega
        exact (vk_ball_hide_elim hQHide) _ (by omega)
          (by simp only [show eBv.toInt ≠ 0 by omega, hEPos,
            show ¬ (eBv.toInt ≤ 29) by omega, ↓reduceIte])
    · ftactic =>
        have hENe0 : eBv.toInt ≠ 0 := fun h0 =>
          (by assumption : eBv ≠ 0) (BitVec.eq_of_toInt_eq h0)
        have hELe0 := vk_ball_not_slt_le (x := 0) (y := eBv) (by assumption)
        have hENeg : eBv.toInt < 0 := by omega
        have hDInt : ((0 : BitVec 64) - eBv).toInt = -eBv.toInt := by
          rw [vk_ball_bv64_toInt_sub (by omega)]; omega
        have hDLe29 : -eBv.toInt ≤ 29 := by
          have := vk_ball_sle_true (x := (0 : BitVec 64) - eBv) (y := 29) (by assumption); omega
        have hDNat : ((0 : BitVec 64) - eBv).toNat = (-eBv.toInt).toNat := by
          have hEq := BitVec.toInt_eq_toNat_cond (x := (0 : BitVec 64) - eBv)
          rw [hDInt] at hEq; split at hEq <;> omega
        have hDMod64 : ((0 : BitVec 64) - eBv).toNat % 64 = (-eBv.toInt).toNat := by
          rw [hDNat]; exact Nat.mod_eq_of_lt (by omega)
        have hPowLe : 2 ^ (-eBv.toInt).toNat ≤ 536870912 :=
          show 2 ^ (-eBv.toInt).toNat ≤ 2 ^ 29 from Nat.pow_le_pow_right (by omega) (by omega)
        have hScNat : ((1 : BitVec 64) <<< (((0 : BitVec 64) - eBv).toNat % 64)).toNat =
            2 ^ (-eBv.toInt).toNat := by
          rw [hDMod64, BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
        have hScInt : ((1 : BitVec 64) <<< (((0 : BitVec 64) - eBv).toNat % 64)).toInt =
            ((2 ^ (-eBv.toInt).toNat : Nat) : Int) := by
          have hEq := BitVec.toInt_eq_toNat_cond
            (x := ((1 : BitVec 64) <<< (((0 : BitVec 64) - eBv).toNat % 64)))
          rw [hScNat] at hEq; split at hEq <;> omega
        have hA : (ckBv.toInt * ((2 ^ (-eBv.toInt).toNat : Nat) : Int)).natAbs =
            ckBv.toInt.natAbs * 2 ^ (-eBv.toInt).toNat := by rw [Int.natAbs_mul]; rfl
        have hB : (ckBv.toInt * ((2 ^ (-eBv.toInt).toNat : Nat) : Int)).natAbs ≤
            536870912 * 536870912 := hA ▸ Nat.mul_le_mul hCkBd hPowLe
        have hMul := vk_ball_bv64_toInt_mul (x := ckBv)
          (y := (1 : BitVec 64) <<< (((0 : BitVec 64) - eBv).toNat % 64)) (by rw [hScInt]; omega)
        rw [hScInt] at hMul
        have hAdd := vk_ball_bv64_toInt_add (x := mBv)
          (y := ckBv * ((1 : BitVec 64) <<< (((0 : BitVec 64) - eBv).toNat % 64)))
          (by rw [hMul]; omega)
        rw [hMul] at hAdd
        exact (vk_ball_hide_elim hQHide) _ (by rw [hAdd]; omega)
          (by rw [hAdd]; simp only [hENe0, show ¬ (0 < eBv.toInt) by omega, hDLe29, ↓reduceIte])
    · ftactic =>
        have hENe0 : eBv.toInt ≠ 0 := fun h0 =>
          (by assumption : eBv ≠ 0) (BitVec.eq_of_toInt_eq h0)
        have hELe0 := vk_ball_not_slt_le (x := 0) (y := eBv) (by assumption)
        have hDInt : ((0 : BitVec 64) - eBv).toInt = -eBv.toInt := by
          rw [vk_ball_bv64_toInt_sub (by omega)]; omega
        have hDGt29 : 29 < -eBv.toInt := by
          have := vk_ball_sle_false (x := (0 : BitVec 64) - eBv) (y := 29) (by assumption); omega
        exact (vk_ball_hide_elim hQHide) _ (by omega)
          (by simp only [hENe0, show ¬ (0 < eBv.toInt) by omega,
            show ¬ (-eBv.toInt ≤ 29) by omega, ↓reduceIte])

public theorem brep_vkalg_ball_add_r_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgBallAddRSpec xs m Q X →
      Func.wp Γ brep_vkalg_ball_add_r.body xs m Q X := by
  dsimp [brep_vkalg_ball_add_r]
  rintro ⟨rBv, eBv, ⟨⟩⟩ m Q X ⟨hRBd, hE1, hE2, hQ⟩
  unfold Func.wp brep_vkalg_ball_add_r_body
  unfold vkAlgBallMantMax at hRBd; unfold vkAlgBallExpMax at hE1 hE2
  have hQHide := vk_ball_hide_intro hQ; clear hQ
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  have h29I : (29 : BitVec 64).toInt = 29 := rfl
  sym =>
    fsteps
    · ftactic =>
        have hE0 : eBv.toInt = 0 := congrArg BitVec.toInt (by assumption : eBv = 0)
        exact (vk_ball_hide_elim hQHide) _ (by omega) (by simp only [hE0, ↓reduceIte])
    · ftactic =>
        have hEPos : 0 < eBv.toInt := by
          have := (BitVec.slt_iff_toInt_lt (x := 0) (y := eBv)).mp (by assumption); omega
        have hELe29 : eBv.toInt ≤ 29 := by
          have := vk_ball_sle_true (x := eBv) (y := 29) (by assumption); omega
        have hENat : eBv.toNat = eBv.toInt.toNat := by
          have hEq := BitVec.toInt_eq_toNat_cond (x := eBv); split at hEq <;> omega
        have hMod64 : eBv.toNat % 64 = eBv.toInt.toNat := by
          rw [hENat]; exact Nat.mod_eq_of_lt (by omega)
        have hPowLe : 2 ^ eBv.toInt.toNat ≤ 536870912 :=
          show 2 ^ eBv.toInt.toNat ≤ 2 ^ 29 from Nat.pow_le_pow_right (by omega) (by omega)
        have hB2 : rBv.toNat * 2 ^ eBv.toInt.toNat ≤ 536870912 * 536870912 :=
          Nat.mul_le_mul hRBd hPowLe
        have hRad : (rBv <<< (eBv.toNat % 64)).toNat = rBv.toNat * 2 ^ eBv.toInt.toNat := by
          rw [hMod64, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
        exact (vk_ball_hide_elim hQHide) _ (by rw [hRad]; omega)
          (by rw [hRad]; simp only [show eBv.toInt ≠ 0 by omega, hEPos, hELe29, ↓reduceIte])
    · ftactic =>
        have hEPos : 0 < eBv.toInt := by
          have := (BitVec.slt_iff_toInt_lt (x := 0) (y := eBv)).mp (by assumption); omega
        have hEGt29 : 29 < eBv.toInt := by
          have := vk_ball_sle_false (x := eBv) (y := 29) (by assumption); omega
        have hR1 : (rBv + 1).toNat = rBv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
        exact (vk_ball_hide_elim hQHide) _ (by rw [hR1]; omega)
          (by rw [hR1]; simp only [show eBv.toInt ≠ 0 by omega, hEPos,
            show ¬ (eBv.toInt ≤ 29) by omega, ↓reduceIte])
    · ftactic =>
        have hENe0 : eBv.toInt ≠ 0 := fun h0 =>
          (by assumption : eBv ≠ 0) (BitVec.eq_of_toInt_eq h0)
        have hELe0 := vk_ball_not_slt_le (x := 0) (y := eBv) (by assumption)
        have hDInt : ((0 : BitVec 64) - eBv).toInt = -eBv.toInt := by
          rw [vk_ball_bv64_toInt_sub (by omega)]; omega
        have hDLe29 : -eBv.toInt ≤ 29 := by
          have := vk_ball_sle_true (x := (0 : BitVec 64) - eBv) (y := 29) (by assumption); omega
        exact (vk_ball_hide_elim hQHide) _ (by omega)
          (by simp only [hENe0, show ¬ (0 < eBv.toInt) by omega, hDLe29, ↓reduceIte])
    · ftactic =>
        have hENe0 : eBv.toInt ≠ 0 := fun h0 =>
          (by assumption : eBv ≠ 0) (BitVec.eq_of_toInt_eq h0)
        have hELe0 := vk_ball_not_slt_le (x := 0) (y := eBv) (by assumption)
        have hDInt : ((0 : BitVec 64) - eBv).toInt = -eBv.toInt := by
          rw [vk_ball_bv64_toInt_sub (by omega)]; omega
        have hDGt29 : 29 < -eBv.toInt := by
          have := vk_ball_sle_false (x := (0 : BitVec 64) - eBv) (y := 29) (by assumption); omega
        exact (vk_ball_hide_elim hQHide) _ (by decide)
          (by simp only [hENe0, show ¬ (0 < eBv.toInt) by omega,
            show ¬ (-eBv.toInt ≤ 29) by omega, ↓reduceIte]; rfl)

public theorem brep_vkalg_ball_add_e_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgBallAddESpec xs m Q X →
      Func.wp Γ brep_vkalg_ball_add_e.body xs m Q X := by
  dsimp [brep_vkalg_ball_add_e]
  rintro ⟨eBv, ⟨⟩⟩ m Q X ⟨hE1, hE2, hQ⟩
  unfold Func.wp brep_vkalg_ball_add_e_body
  have hQHide := vk_ball_hide_intro hQ; clear hQ
  have hEmaxV : vkAlgBallExpMax = 1000000 := rfl
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  have h29I : (29 : BitVec 64).toInt = 29 := rfl
  sym =>
    fsteps
    · ftactic =>
        have hGe0 : 0 ≤ eBv.toInt := by
          have := vk_ball_sle_true (x := 0) (y := eBv) (by assumption); omega
        have hLe29 : eBv.toInt ≤ 29 := by
          have := vk_ball_sle_true (x := eBv) (y := 29) (by assumption); omega
        exact (vk_ball_hide_elim hQHide) _ (by simp [hEmaxV]) (by simp [hEmaxV]) (by
          by_cases h0 : eBv.toInt = 0
          · simp only [h0, ↓reduceIte]; rfl
          · simp only [h0, show 0 < eBv.toInt by omega, hLe29, ↓reduceIte]; rfl)
    · ftactic =>
        have hGt29 : 29 < eBv.toInt := by
          have := vk_ball_sle_false (x := eBv) (y := 29) (by assumption); omega
        exact (vk_ball_hide_elim hQHide) _ hE1 hE2
          (by simp only [show eBv.toInt ≠ 0 by omega, show 0 < eBv.toInt by omega,
            show ¬ (eBv.toInt ≤ 29) by omega, ↓reduceIte])
    · ftactic =>
        have hLt : eBv.toInt < -29 := by
          have := (BitVec.slt_iff_toInt_lt (x := eBv) (y := 0 - 29)).mp (by assumption)
          have hC : ((0 : BitVec 64) - 29).toInt = -29 := by decide
          omega
        exact (vk_ball_hide_elim hQHide) _ (by simp [hEmaxV]) (by simp [hEmaxV])
          (by simp only [show eBv.toInt ≠ 0 by omega, show ¬ (0 < eBv.toInt) by omega,
            show ¬ (-eBv.toInt ≤ 29) by omega, ↓reduceIte]; rfl)
    · ftactic =>
        have hLt0 : eBv.toInt < 0 := by
          have := vk_ball_sle_false (x := 0) (y := eBv) (by assumption); omega
        have hGe : -29 ≤ eBv.toInt := by
          have := vk_ball_not_slt_le (x := eBv) (y := (0 : BitVec 64) - 29) (by assumption)
          have hC : ((0 : BitVec 64) - 29).toInt = -29 := by decide
          omega
        exact (vk_ball_hide_elim hQHide) _ hE1 hE2
          (by simp only [show eBv.toInt ≠ 0 by omega, show ¬ (0 < eBv.toInt) by omega,
            show -eBv.toInt ≤ 29 by omega, ↓reduceIte])

private def VkBallInvCont (limbs : List Nat) (poly : VkAlgPoly1Model) (ball : VkAlgBall)
    (accM accR accE : BitVec 64) (k : Nat) : Prop :=
  ∀ x : CReal, vkAlgBallContains ball x →
    vkAlgBallContains ⟨accM.toInt, accR.toNat, accE.toInt⟩
      (vkAlgEvalPoly1Real ((poly.toIntList limbs).drop k) x)

private theorem vk_ball_ck_loads {cPtr k : BitVec 64} {ckMod : VkAlgNumModel} {m : Mem 64}
    (hKm1 : (k - 1#64).toNat = k.toNat - 1)
    (hCkRo : VkAlgNumRoAt (cPtr + BitVec.ofNat 64 (32 * (k.toNat - 1))) ckMod m) :
    loadVal m i64 (cPtr + (k - 1#64) * (32 : BitVec 64)) = some (BitVec.ofNat 64 ckMod.off) ∧
    loadVal m i64 (cPtr + (k - 1#64) * (32 : BitVec 64) + 8#64) =
      some (BitVec.ofNat 64 ckMod.len) ∧
    loadVal m i64 (cPtr + (k - 1#64) * (32 : BitVec 64) + 16#64) =
      some (BitVec.ofNat 64 ckMod.neg) :=
  ⟨by rw [vkAlg_bv64_mul32, hKm1]; exact hCkRo.2.2.2.2.1,
   by rw [vkAlg_bv64_mul32, hKm1]; exact hCkRo.2.2.2.2.2.1,
   by rw [vkAlg_bv64_mul32, hKm1]; exact hCkRo.2.2.2.2.2.2.1⟩

private theorem vk_ball_shift_int {s : BitVec 64} (hLe : s.toNat ≤ 63) :
    s.toNat % 64 = s.toNat ∧ s.toInt = (s.toNat : Int) := by
  refine ⟨Nat.mod_eq_of_lt (by omega), ?_⟩
  have hEq := BitVec.toInt_eq_toNat_cond (x := s); split at hEq <;> omega

private theorem vk_ball_drop_cons {limbs : List Nat} {poly : VkAlgPoly1Model}
    {k : BitVec 64} {ckBv : BitVec 64} (hKPos : 0 < k.toNat) (hKLe : k.toNat ≤ poly.coeffs.length)
    (hCkInt : ckBv.toInt = vkAlgNumVal limbs (poly.coeffs[k.toNat - 1]'(by omega))) :
    (poly.toIntList limbs).drop (k.toNat - 1) =
      ckBv.toInt :: (poly.toIntList limbs).drop k.toNat := by
  unfold VkAlgPoly1Model.toIntList
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp only [List.getElem_map, hCkInt, show k.toNat - 1 + 1 = k.toNat by omega]

private theorem vk_ball_load_ck_mag {limbsPtr : BitVec 64} {limbs : List Nat}
    {ckMod : VkAlgNumModel} {m : Mem 64} (hLRo : VkAlgU64RoArrayAt limbsPtr limbs m)
    (hCkWf : VkAlgNumWf limbs ckMod) (hCLen1 : ckMod.len = 1) (hOffLt : ckMod.off < 2 ^ 64) :
    loadVal m i64 (limbsPtr + BitVec.ofNat 64 ckMod.off * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (limbs.getD ckMod.off 0)) := by
  have h1 := hCkWf.1; have h2 := hCkWf.2.1
  have hOffIdx : ckMod.off < limbs.length := by omega
  rw [vkAlg_bv64_mul8, vkAlg_bv64_ofNat_toNat hOffLt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hOffIdx, Option.getD_some]
  exact (hLRo.2 ckMod.off hOffIdx).2

private theorem vk_ball_ck_neg_vals {limbs : List Nat} {ckMod : VkAlgNumModel}
    (hCkWf : VkAlgNumWf limbs ckMod) (hCLen1 : ckMod.len = 1)
    (hMagBd : limbs.getD ckMod.off 0 ≤ vkAlgBallMantMax) :
    (ckMod.neg = 1 →
      ((0 : BitVec 64) - BitVec.ofNat 64 (limbs.getD ckMod.off 0)).toInt =
        vkAlgNumVal limbs ckMod ∧
      ((0 : BitVec 64) - BitVec.ofNat 64 (limbs.getD ckMod.off 0)).toInt.natAbs ≤
        vkAlgBallMantMax) ∧
    (ckMod.neg = 0 →
      (BitVec.ofNat 64 (limbs.getD ckMod.off 0)).toInt = vkAlgNumVal limbs ckMod ∧
      (BitVec.ofNat 64 (limbs.getD ckMod.off 0)).toInt.natAbs ≤ vkAlgBallMantMax) := by
  have hMmaxV : vkAlgBallMantMax = 536870912 := rfl
  obtain ⟨_, hVal1⟩ := vk_ball_num_val_eq_single hCkWf hCLen1
  have hMagToInt := vk_ball_bv64_toInt_ofNat (n := limbs.getD ckMod.off 0) (by omega)
  refine ⟨fun hNeg1 => ?_, fun hNeg0 => ?_⟩
  · have hToInt : ((0 : BitVec 64) - BitVec.ofNat 64 (limbs.getD ckMod.off 0)).toInt =
        -(limbs.getD ckMod.off 0 : Int) := by
      rw [vk_ball_bv64_toInt_sub (by have : (0 : BitVec 64).toInt = 0 := rfl; omega)]
      have : (0 : BitVec 64).toInt = 0 := rfl; omega
    exact ⟨by rw [hToInt, hVal1]; simp [hNeg1], by rw [hToInt]; omega⟩
  · exact ⟨by rw [hMagToInt, hVal1]; simp [hNeg0], by rw [hMagToInt]; omega⟩

public theorem brep_vkalg_ball_eval_poly1_wp (Γ : Env)
    (hNormK : Γ.Has "brep_vkalg_ball_norm_k" brepVkAlgBallNormKSpec)
    (hAddM : Γ.Has "brep_vkalg_ball_add_m" brepVkAlgBallAddMSpec)
    (hAddR : Γ.Has "brep_vkalg_ball_add_r" brepVkAlgBallAddRSpec)
    (hAddE : Γ.Has "brep_vkalg_ball_add_e" brepVkAlgBallAddESpec) :
    ∀ xs m Q X, brepVkAlgBallEvalPoly1Spec xs m Q X →
      Func.wp Γ brep_vkalg_ball_eval_poly1.body xs m Q X := by
  dsimp [brep_vkalg_ball_eval_poly1]
  rintro ⟨limbsPtr, pPtr, ballPtr, sgnOutPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_ball_eval_poly1_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hLP, hPP, hBP, hSP, limbs, poly, ball, oldSgn, R, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp hm0
    have hmEq0 : (cell64 sgnOutPtr oldSgn ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩
    obtain ⟨hLRoR, hPRoR, hBRoR, hCoeffsWf⟩ := hRoR mR hRm
    have hLRo := vkAlgU64RoArrayAt_lift hmEq0 hLRoR
    have hPRo := vkAlgPoly1RoAt_lift hmEq0 hPRoR
    have hBRo := vkAlgBallRoAt_lift hmEq0 hBRoR
    have hmEqHide := vk_ball_hide_intro hmEq0
    have hQHide := vk_ball_hide_intro hQ
    have hCWfHide := vk_ball_hide_intro hCoeffsWf
    clear hmEq0 hm0 hQ hRoR hLRoR hPRoR hBRoR hCoeffsWf
    rcases hPRo with ⟨cPtr, hPLenLeCap, hPCapLeMax, _, hLdC, hLdPLen, hLdPCap, _, _, hCArr⟩
    rcases hBRo with ⟨hBM1, hBM2, hBR1, hBE1, hBE2, hLdBM, hLdBR, hLdBE⟩
    have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hMmaxV : vkAlgBallMantMax = 536870912 := rfl
    have hEmaxV : vkAlgBallExpMax = 1000000 := rfl
    have hRet0 : ∀ (stM : Mem 64), stM = m →
        wp Γ Q X (Expr.store (t := i64) (Arg.imm 0#64) (Arg.var sgnOutPtr)
          (Expr.ret (Arg.imm 1#64, ()))) stM := by
      rintro _ rfl
      obtain ⟨okS, hmS⟩ := store_cell64 0#64 (vk_ball_hide_elim hmEqHide)
      apply vkAlg_wp_store64_imm okS
      exact (vk_ball_hide_elim hQHide) 1#64 0 _ (Or.inl rfl)
        (fun _ => ⟨Or.inr (Or.inl rfl), fun h => absurd rfl h, vkAlg_sep_eq_to_pred hRm hmS⟩)
        (fun h => absurd h (by decide))
    sym =>
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPLen
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPCap
      fsteps_nogrp
      · ftactic => exact hRet0 m rfl
      · ftactic =>
          have hPLen64 := vkAlg_bv64_ofNat_toNat (n := poly.coeffs.length) (by omega)
          have hPLenPos : 0 < poly.coeffs.length :=
            vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 poly.coeffs.length ≠ 0#64)
          apply vkAlg_wp_load64 hLdBM
        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBR
        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBE
        fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := []) (P := fun () m0 => m = m0)
          · rintro _Jr0 ⟨⟩ m0 rfl; exact hRet0 m rfl
          intro Jr0 hJr0
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic => rfl
            · ftactic => rfl
            · ftactic => rfl
            · ftactic => rfl
            ftactic =>
              have hBMInt := vk_ball_bv64_ofInt_toInt hBM1 hBM2
              have hBRNat := vkAlg_bv64_ofNat_toNat hBR1
              have hBEInt := vk_ball_bv64_ofInt_toInt hBE1 hBE2
              have hBMBd : ball.mid.natAbs ≤ vkAlgBallMantMax := by
                have := vk_ball_slt_mmax_ok (x := BitVec.ofInt 64 ball.mid)
                  (by assumption) (by assumption); rwa [hBMInt] at this
              have hBRBd : ball.rad ≤ vkAlgBallMantMax := by
                have hMod : ball.rad % 2 ^ 64 = ball.rad := Nat.mod_eq_of_lt hBR1
                have : BitVec.toNat (536870912 : BitVec 64) = 536870912 := rfl; omega
              have hBEBd : -vkAlgBallExpMax ≤ ball.exp ∧ ball.exp ≤ vkAlgBallExpMax := by
                have := vk_ball_slt_emax_ok (x := BitVec.ofInt 64 ball.exp)
                  (by assumption) (by assumption); rwa [hBEInt] at this
              apply wp_join_group (ts := [i64]) (P := fun (absXm, ()) mA =>
                m = mA ∧ absXm.toNat = ball.mid.natAbs)
              · rintro _Jabs ⟨absXm, ⟨⟩⟩ mA ⟨rfl, hAbsXm⟩
                floop_inv
                  (inv := fun (accM, accR, accE, k, ()) ml =>
                    m = ml ∧ k.toNat ≤ poly.coeffs.length ∧
                    accM.toInt.natAbs ≤ vkAlgBallMantMax ∧ accR.toNat ≤ vkAlgBallMantMax ∧
                    -vkAlgBallExpMax ≤ accE.toInt ∧ accE.toInt ≤ vkAlgBallExpMax + 64 ∧
                    (k.toNat < poly.coeffs.length →
                      VkBallInvCont limbs poly ball accM accR accE k.toNat))
                  (μ := fun (_, _, _, k, ()) => k.toNat)
                · fjump
                  exact ⟨rfl, by rw [hPLen64]; exact Nat.le_refl _,
                    by simp [hMmaxV], by simp [hMmaxV], by simp [hEmaxV], by simp [hEmaxV],
                    fun hlt => by rw [hPLen64] at hlt; omega⟩
                rename_i ih hKLe hAMBd hARBd hAE1 hAE2 hCont
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hKPos : 0 < k.toNat := by
                        have : (0 : BitVec 64).toNat = 0 := rfl; omega
                      have hKm1 : (k - 1#64).toNat = k.toNat - 1 := vkAlg_bv64_sub1_toNat hKPos
                      have hKm1' : (k - 1).toNat = k.toNat - 1 := hKm1
                      have hIdx : k.toNat - 1 < poly.coeffs.length := by omega
                      let ckMod := poly.coeffs[k.toNat - 1]'hIdx
                      have hCkRo := hCArr (k.toNat - 1) hIdx
                      have hCkWf : VkAlgNumWf limbs ckMod :=
                        (vk_ball_hide_elim hCWfHide) ckMod (List.getElem_mem hIdx)
                      obtain ⟨hLdCOff, hLdCLen, hLdCNeg⟩ := vk_ball_ck_loads hKm1 hCkRo
                      apply vkAlg_wp_load64 hLdC
                    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCLen
                    fsteps_nogrp
                    · ftactic => exact hRet0 m rfl
                    · ftactic =>
                        have hCLenLe1 : ckMod.len ≤ 1 := by
                          have hMod : ckMod.len % 2 ^ 64 = ckMod.len :=
                            Nat.mod_eq_of_lt hCkRo.2.1
                          dsimp only [ckMod] at hMod ⊢
                          have : (1 : BitVec 64).toNat = 1 := rfl; omega
                        apply wp_join_group (ts := [i64]) (P := fun (ckBv, ()) mC =>
                          m = mC ∧ ckBv.toInt = vkAlgNumVal limbs ckMod ∧
                          ckBv.toInt.natAbs ≤ vkAlgBallMantMax)
                        · rintro _Jck ⟨ckBv, ⟨⟩⟩ mC ⟨rfl, hCkInt, hCkBd⟩
                          have hDropHide := vk_ball_hide_intro
                            (vk_ball_drop_cons hKPos hKLe hCkInt)
                          apply wp_join_group (ts := [i64, i64, i64])
                            (P := fun (mN, rN, eN, ()) mNext =>
                              m = mNext ∧ mN.toInt.natAbs ≤ vkAlgBallMantMax ∧
                              rN.toNat ≤ vkAlgBallMantMax ∧ -vkAlgBallExpMax ≤ eN.toInt ∧
                              eN.toInt ≤ vkAlgBallExpMax + 64 ∧
                              VkBallInvCont limbs poly ball mN rN eN (k.toNat - 1))
                          · rintro _Jnext ⟨mN, rN, eN, ⟨⟩⟩ mNext ⟨rfl, h1, h2, h3, h4, h5⟩
                            apply ih; · dsimp only [vals, Arg.val]; rw [hKm1']; omega
                            dsimp only [vals, Arg.val]
                            refine ⟨rfl, by rw [hKm1']; omega, h1, h2, h3, h4, fun _ => ?_⟩
                            rw [hKm1']; exact h5
                          intro Jnext hJnext
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hTop : k.toNat = poly.coeffs.length := by
                                  have hEq := congrArg BitVec.toNat (by assumption :
                                    k - 1#64 + 1#64 = BitVec.ofNat 64 poly.coeffs.length)
                                  rw [show k - 1#64 + 1#64 = k by bv_omega, hPLen64] at hEq
                                  exact hEq
                                refine ⟨rfl, hCkBd, by simp [hMmaxV], by simp [hEmaxV],
                                  by simp [hEmaxV], fun x _ => ?_⟩
                                rw [vk_ball_hide_elim hDropHide, hTop]
                                have hNil : (poly.toIntList limbs).drop poly.coeffs.length = [] :=
                                  List.drop_eq_nil_of_le (by simp [VkAlgPoly1Model.toIntList])
                                rw [hNil]; simp only [vkAlgEvalPoly1Real, CReal.mul_zero,
                                  CReal.add_zero]; exact vk_ball_contains_const ckBv.toInt
                            · ftactic =>
                                have hKLt : k.toNat < poly.coeffs.length :=
                                  Classical.byContradiction fun hGe => by
                                    have hEqK : k.toNat = poly.coeffs.length := by omega
                                    exact (by assumption : k - 1#64 + 1#64 ≠
                                      BitVec.ofNat 64 poly.coeffs.length)
                                      (BitVec.eq_of_toNat_eq (by
                                        rw [show k - 1#64 + 1#64 = k by bv_omega, hPLen64, hEqK]))
                                apply wp_join_group (ts := [i64]) (P := fun (absAm, ()) mAm =>
                                  m = mAm ∧ absAm.toNat = accM.toInt.natAbs)
                                · rintro _Jam ⟨absAm, ⟨⟩⟩ mAm ⟨rfl, hAbsAm⟩
                                  let b0 : VkAlgBall := ⟨accM.toInt, accR.toNat, accE.toInt⟩
                                  obtain ⟨hPmBd, hPrBd, hPe1, hPe2, hMulNorm, _⟩ :=
                                    vk_ball_mul_init hAMBd hARBd hAE1 hAE2 hBMBd hBRBd hBEBd
                                      hAbsAm hAbsXm
                                  have hMulHide := vk_ball_hide_intro hMulNorm; clear hMulNorm
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hNormK
                                      dsimp only [vals, Arg.val, brepVkAlgBallNormKSpec]
                                      refine ⟨hPmBd, hPrBd, ?_⟩
                                      intro s1 hS1Le hNmOk hNrOk hN1All
                                      obtain ⟨hS1Mod, hS1Int⟩ :=
                                        vk_ball_shift_int (s := s1) (by omega)
                                      let pm := accM * BitVec.ofInt 64 ball.mid
                                      let pr := absAm * BitVec.ofNat 64 ball.rad + absXm * accR +
                                        accR * BitVec.ofNat 64 ball.rad
                                      let pe := accE + BitVec.ofInt 64 ball.exp
                                      let nm := pm.sshiftRight s1.toNat
                                      let nr := (pr + (2#64 <<< s1.toNat) - 2#64) >>> s1.toNat
                                      let ne := pe + s1
                                      change nm.toInt.natAbs ≤ vkAlgBallMantMax at hNmOk
                                      change nr.toNat ≤ vkAlgBallMantMax at hNrOk
                                      change -2000000 ≤ pe.toInt at hPe1
                                      change pe.toInt ≤ 2000064 + 64 at hPe2
                                      have hNeInt : ne.toInt = pe.toInt + (s1.toNat : Int) := by
                                        rw [vk_ball_bv64_toInt_add (by omega), hS1Int]
                                      have hProdCont : ∀ x : CReal, vkAlgBallContains ball x →
                                          vkAlgBallContains ⟨nm.toInt, nr.toNat, ne.toInt⟩
                                            (vkAlgEvalPoly1Real
                                              ((poly.toIntList limbs).drop k.toNat) x * x) :=
                                        fun x hx => by
                                          have hProdEq :
                                              (⟨nm.toInt, nr.toNat, ne.toInt⟩ : VkAlgBall) =
                                              vkAlgBallMul b0 ball := by
                                            rw [hNeInt, ← hN1All pe.toInt,
                                              vk_ball_hide_elim hMulHide]
                                          rw [hProdEq]
                                          exact vkAlg_ball_mul_sound (hCont hKLt x hx) hx
                                      have hPCHide := vk_ball_hide_intro hProdCont
                                      clear hProdCont hN1All hMulHide
                                    fsteps_nogrp; ftactic =>
                                      rw [hS1Mod]
                                      apply wp_join_group (ts := []) (P := fun () mE => m = mE)
                                      · rintro _Je0 ⟨⟩ mE rfl; exact hRet0 m rfl
                                      intro Je0 hJe0
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rfl
                                        · ftactic => rfl
                                        ftactic =>
                                          have hNeBd := vk_ball_slt_emax_ok (x := ne)
                                            (by assumption) (by assumption)
                                          let prodB : VkAlgBall := ⟨nm.toInt, nr.toNat, ne.toInt⟩
                                          apply wp_join_group (ts := [i64, i64, i64])
                                            (P := fun (mN, rN, eN, ()) mNext =>
                                              m = mNext ∧ mN.toInt.natAbs ≤ vkAlgBallMantMax ∧
                                              rN.toNat ≤ vkAlgBallMantMax ∧
                                              -vkAlgBallExpMax ≤ eN.toInt ∧
                                              eN.toInt ≤ vkAlgBallExpMax + 64 ∧
                                              VkBallInvCont limbs poly ball mN rN eN (k.toNat - 1))
                                          · rintro _Jck0 ⟨mN, rN, eN, ⟨⟩⟩ mNext hP
                                            apply hJnext; exact hP
                                          intro Jck0 hJck0
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hCkNe0 : ckBv.toInt ≠ 0 := fun h0 =>
                                                  (by assumption : ckBv ≠ 0#64)
                                                    (BitVec.eq_of_toInt_eq h0)
                                                have h2Eq : (2 : BitVec 64) = 2#64 := rfl
                                                rw [h2Eq]
                                                apply wp_call_of_spec; apply hAddM
                                                dsimp only [vals, Arg.val, brepVkAlgBallAddMSpec]
                                                refine ⟨hNmOk, hCkBd, hNeBd.1, hNeBd.2, ?_⟩
                                                intro am2 hA2m hAmEq
                                                apply wp_call_of_spec; apply hAddR
                                                dsimp only [vals, Arg.val, brepVkAlgBallAddRSpec]
                                                refine ⟨hNrOk, hNeBd.1, hNeBd.2, ?_⟩
                                                intro ar2 hA2r hArEq
                                                apply wp_call_of_spec; apply hAddE
                                                dsimp only [vals, Arg.val, brepVkAlgBallAddESpec]
                                                refine ⟨hNeBd.1, hNeBd.2, ?_⟩
                                                intro ae2 hA2e1 hA2e2 hAeEq
                                                have hAddNorm := vk_ball_addRaw_eq_addInt
                                                  hCkBd hCkNe0 hAmEq hArEq hAeEq
                                                have hANHide := vk_ball_hide_intro hAddNorm
                                                clear hAddNorm hAmEq hArEq hAeEq
                                                apply wp_call_of_spec; apply hNormK
                                                dsimp only [vals, Arg.val, brepVkAlgBallNormKSpec]
                                                refine ⟨by omega, by omega, ?_⟩
                                                intro s2 hS2Le hFmOk hFrOk hN2All
                                                obtain ⟨hS2Mod, hS2Int⟩ :=
                                                  vk_ball_shift_int (s := s2) (by omega)
                                                have hFeInt : (ae2 + s2).toInt =
                                                    ae2.toInt + (s2.toNat : Int) := by
                                                  rw [vk_ball_bv64_toInt_add (by omega), hS2Int]
                                                have hN2Hide := vk_ball_hide_intro hN2All
                                                clear hN2All
                                                sym => fsteps_nogrp; ftactic =>
                                                  rw [hS2Mod]
                                                  refine ⟨rfl, hFmOk, hFrOk,
                                                    by rw [hFeInt]
                                                       exact Int.le_trans hA2e1
                                                         (Int.le_add_of_nonneg_right
                                                           (Int.natCast_nonneg _)),
                                                    by rw [hFeInt]
                                                       exact Int.add_le_add hA2e2
                                                         (Int.ofNat_le.mpr
                                                           (Nat.le_trans hS2Le (by decide))),
                                                    fun x hx => ?_⟩
                                                  have hFinEq : (⟨(am2.sshiftRight s2.toNat).toInt,
                                                      ((ar2 + (2#64 <<< s2.toNat) - 2#64) >>>
                                                        s2.toNat).toNat,
                                                      (ae2 + s2).toInt⟩ : VkAlgBall) =
                                                      vkAlgBallAddInt prodB ckBv.toInt := by
                                                    rw [hFeInt,
                                                      ← (vk_ball_hide_elim hN2Hide) ae2.toInt,
                                                      vk_ball_hide_elim hANHide]
                                                  rw [vk_ball_hide_elim hDropHide, hFinEq]
                                                  simp only [vkAlgEvalPoly1Real]
                                                  rw [CReal.add_comm, CReal.mul_comm]
                                                  exact vkAlg_ball_addInt_sound hNmOk hNrOk hCkBd
                                                    ((vk_ball_hide_elim hPCHide) x hx)
                                            · ftactic =>
                                                have hCk0 : ckBv.toInt = 0 :=
                                                  congrArg BitVec.toInt
                                                    (by assumption : ckBv = 0#64)
                                                have h2Eq : (2 : BitVec 64) = 2#64 := rfl
                                                rw [h2Eq]
                                                have hNe2 := hNeBd.2; dsimp only [ne, pe] at hNe2
                                                refine ⟨rfl, hNmOk, hNrOk, hNeBd.1,
                                                  Int.le_trans hNe2
                                                    (Int.le_add_of_nonneg_right (by decide)),
                                                  fun x hx => ?_⟩
                                                rw [vk_ball_hide_elim hDropHide, hCk0]
                                                simp only [vkAlgEvalPoly1Real]
                                                change vkAlgBallContains _ ((0 : CReal) + x * _)
                                                rw [CReal.zero_add, CReal.mul_comm]
                                                exact (vk_ball_hide_elim hPCHide) x hx
                                intro Jam hJam
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact ⟨rfl, (vk_ball_abs_branches (by omega)).1
                                        (by assumption)⟩
                                  · ftactic =>
                                      exact ⟨rfl, (vk_ball_abs_branches (by omega)).2
                                        (by assumption)⟩
                        intro Jck hJck
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hCLen1 : ckMod.len = 1 :=
                                vkAlg_bv64_eq1_nat hCkRo.2.1 (by assumption)
                              have hLdMag := vk_ball_load_ck_mag hLRo hCkWf hCLen1 hCkRo.1
                              apply vkAlg_wp_load64 hLdC
                            fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCOff
                            fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdMag
                            fsteps_nogrp
                            · ftactic => exact hRet0 m rfl
                            · ftactic =>
                                have hMagBd : limbs.getD ckMod.off 0 ≤ vkAlgBallMantMax := by
                                  have hMagLt32 := (vk_ball_num_val_eq_single hCkWf hCLen1).1
                                  have hMod : limbs.getD ckMod.off 0 % 2 ^ 64 =
                                      limbs.getD ckMod.off 0 := Nat.mod_eq_of_lt (by omega)
                                  have : BitVec.toNat (536870912 : BitVec 64) = 536870912 := rfl
                                  omega
                                have hNegVals := vk_ball_ck_neg_vals hCkWf hCLen1 hMagBd
                                apply wp_join_group (ts := [i64]) (P := fun (ckBv, ()) mN =>
                                  m = mN ∧ ckBv.toInt = vkAlgNumVal limbs ckMod ∧
                                  ckBv.toInt.natAbs ≤ vkAlgBallMantMax)
                                · rintro _Jneg ⟨ckBv, ⟨⟩⟩ mN ⟨rfl, h1, h2⟩
                                  apply hJck; exact ⟨rfl, h1, h2⟩
                                intro Jneg hJneg
                                sym =>
                                  ftactic => apply vkAlg_wp_load64 hLdC
                                  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCNeg
                                  fsteps_nogrp
                                  · ftactic =>
                                      have h1 := hNegVals.1
                                        (vkAlg_bv64_eq1_nat hCkRo.2.2.1 (by assumption))
                                      exact ⟨rfl, h1.1, h1.2⟩
                                  · ftactic =>
                                      have h0 := hNegVals.2
                                        (vkAlg_bv64_ne1_zero_of_le1 hCkWf.2.2.1 (by assumption))
                                      exact ⟨rfl, h0.1, h0.2⟩
                          · ftactic =>
                              have hCLen0 : ckMod.len = 0 :=
                                Classical.byContradiction fun hne => by
                                  have h1 : ckMod.len = 1 := by omega
                                  exact (by assumption : BitVec.ofNat 64 ckMod.len ≠ 1#64)
                                    (by rw [h1])
                              exact ⟨rfl,
                                by rw [(vkAlgNumVal_eq_zero_iff hCkWf).mpr hCLen0]; rfl,
                                by simp [hMmaxV]⟩
                  · ftactic =>
                      have hK0 : k.toNat = 0 := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
                      have hFinalCont : ∀ x : CReal, vkAlgBallContains ball x →
                          vkAlgBallContains ⟨accM.toInt, accR.toNat, accE.toInt⟩
                            (vkAlgEvalPoly1Real (poly.toIntList limbs) x) :=
                        fun x hx => by
                          have h := hCont (by omega) x hx; rwa [hK0, List.drop_zero] at h
                      have hFCHide := vk_ball_hide_intro hFinalCont; clear hFinalCont
                      have hRsInt : accR.toInt = (accR.toNat : Int) := by
                        have hEq := BitVec.toInt_eq_toNat_cond (x := accR)
                        split at hEq <;> omega
                      have hNegRsInt : (0#64 - accR).toInt = -(accR.toNat : Int) := by
                        rw [vk_ball_bv64_toInt_sub (by rw [hRsInt]; simp; omega), hRsInt]; simp
                      apply wp_join_group (ts := []) (P := fun () mF => Q (1#64, ()) mF)
                      · rintro _Jfin ⟨⟩ mF hFin; exact hFin
                      intro Jfin hJfin
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hGt : (accR.toNat : Int) < accM.toInt := by
                              have := (BitVec.slt_iff_toInt_lt (x := accR) (y := accM)).mp
                                (by assumption)
                              rwa [hRsInt] at this
                            obtain ⟨okS, hmS⟩ := store_cell64 1#64 (vk_ball_hide_elim hmEqHide)
                            apply vkAlg_wp_store64_imm okS; apply hJfin
                            exact (vk_ball_hide_elim hQHide) 1#64 1 _ (Or.inl rfl)
                              (fun _ => ⟨Or.inr (Or.inr rfl),
                                fun _ x hx =>
                                  (vk_ball_sign_real_sound ((vk_ball_hide_elim hFCHide) x hx)).1
                                    hGt,
                                vkAlg_sep_eq_to_pred hRm hmS⟩)
                              (fun h => absurd h (by decide))
                        · ftactic =>
                            apply wp_join_group (ts := []) (P := fun () mF => Q (1#64, ()) mF)
                            · rintro _Jfin2 ⟨⟩ mF hFin; apply hJfin; exact hFin
                            intro Jfin2 hJfin2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hLt : accM.toInt < -(accR.toNat : Int) := by
                                    have := (BitVec.slt_iff_toInt_lt (x := accM)
                                      (y := 0#64 - accR)).mp (by assumption)
                                    rwa [hNegRsInt] at this
                                  obtain ⟨okS, hmS⟩ := store_cell64 (BitVec.ofInt 64 (-1))
                                    (vk_ball_hide_elim hmEqHide)
                                  rw [vkAlg_bv64_neg1_eq]; apply vkAlg_wp_store64 okS; apply hJfin2
                                  exact (vk_ball_hide_elim hQHide) 1#64 (-1) _ (Or.inl rfl)
                                    (fun _ => ⟨Or.inl rfl,
                                      fun _ x hx =>
                                        (vk_ball_sign_real_sound
                                          ((vk_ball_hide_elim hFCHide) x hx)).2 hLt,
                                      vkAlg_sep_eq_to_pred hRm hmS⟩)
                                    (fun h => absurd h (by decide))
                              · ftactic =>
                                  obtain ⟨okS, hmS⟩ :=
                                    store_cell64 0#64 (vk_ball_hide_elim hmEqHide)
                                  apply vkAlg_wp_store64_imm okS; apply hJfin2
                                  exact (vk_ball_hide_elim hQHide) 1#64 0 _ (Or.inl rfl)
                                    (fun _ => ⟨Or.inr (Or.inl rfl), fun h => absurd rfl h,
                                      vkAlg_sep_eq_to_pred hRm hmS⟩)
                                    (fun h => absurd h (by decide))
              intro Jabs hJabs
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have := (vk_ball_abs_branches (x := BitVec.ofInt 64 ball.mid)
                      (by rw [hBMInt]; omega)).1 (by assumption)
                    rw [hBMInt] at this; exact ⟨rfl, this⟩
                · ftactic =>
                    have := (vk_ball_abs_branches (x := BitVec.ofInt 64 ball.mid)
                      (by rw [hBMInt]; omega)).2 (by assumption)
                    rw [hBMInt] at this; exact ⟨rfl, this⟩

#assert_std3 vkAlg_prefix12_open4
#assert_std3 vkAlg_prefix12_close4
#assert_std3 vkAlgNumArrayAt_split_take
#assert_std3 vkAlgPoly1BufSlot_pack
#assert_std3 vkAlgPoly1BufSlot_repack
#assert_std3 vkAlgPoly1Norm_eq_take
#assert_std3 vkAlgNumSlot_store_steps
#assert_std3 vkAlg_store_u64_1_wf
#assert_std3 brep_vkalg_bi_gcd_wp
#assert_std3 brep_vkalg_ball_norm_k_wp
#assert_std3 brep_vkalg_ball_add_m_wp
#assert_std3 brep_vkalg_ball_add_r_wp
#assert_std3 brep_vkalg_ball_add_e_wp
#assert_std3 brep_vkalg_ball_eval_poly1_wp

end LeanQbe.T.Examples.BRep.Proofs
