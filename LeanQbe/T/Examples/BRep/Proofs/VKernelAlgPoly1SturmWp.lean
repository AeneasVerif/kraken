/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgGcdBallWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRatPolyWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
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
# Univariate Polynomial GCD, Square-Free, & Sturm Real-Root Count WPs
  (`BRep/Proofs/VKernelAlgPoly1SturmWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_poly1_gcd_prs_wp` (exact primitive PRS GCD with positive leading coefficient).
2. `brep_vkalg_poly1_squarefree_wp` (exact square-free decomposition `sf(P) = prim(P) / gcd`).
3. `brep_vkalg_poly1_sturm_count_wp` (exact Sturm distinct real-root count `V(a) - V(b)`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Src.VKernelAlg

/-! ## 1. Stack Slot, `Poly1Buf` RO/Write, & Call-Check Combinators -/

private theorem vk_st_stack8_enter {p : BitVec 64} {bs : List UInt8}
    {P : Mem 64 → Prop} {m m_all : Mem 64}
    (hBs : bs.length = 8) (hm : P m) (hAll : (Eq m ⋆ bytes p bs) m_all) :
    ∃ v0 : BitVec 64, (cell64 p v0 ⋆ P) m_all := by
  obtain ⟨m1, m2, hu, hdj, rfl, hB⟩ := sep_iff.mp hAll
  obtain ⟨xs, hxsLen, hArr⟩ := region_to_array64 1 (by decide)
    (by have h := bytes_to_region hB; rw [hBs] at h; exact h)
  match xs, hxsLen with
  | [v0], _ =>
    rw [array64_cons, array64_nil, sep_emp] at hArr
    exact ⟨v0, fperm% (sep_iff.mpr ⟨m, m2, hu, hdj, hm, hArr⟩)⟩

private theorem vk_st_stack8_exit {p v : BitVec 64} {P Q : Mem 64 → Prop}
    {m_out : Mem 64} (hm : (cell64 p v ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  obtain ⟨m1, m2, hu, hdj, hP, hc⟩ := sep_iff.mp (fperm% hm : (P ⋆ cell64 p v) m_out)
  have hreg : region p 8 m2 :=
    array64_to_region (xs := [v]) (by simp) (by rw [array64_cons, array64_nil, sep_emp]; exact hc)
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, hreg⟩, hQ m1 hP⟩

private theorem vk_st_stack8_zero {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {ts : List Ty}
    {body : BitVec 64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    {P : Mem 64 → Prop} {m : Mem 64} (hm : P m)
    (hBody : ∀ (p : BitVec 64) (m1 : Mem 64) (done : Cont ts),
      (∀ res m_out, (∃ m', (Eq m' ⋆ region p 8) m_out ∧ wp Γ Q X (k res) m') → done res m_out) →
      (cell64 p 0#64 ⋆ P) m1 →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p 8) m_out) (body p done) m1) :
    wp Γ Q X (Expr.stackalloc 8 8
      (fun p d => Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p) (body p d)) k) m := by
  apply wp_stackalloc (hok := checkStackAllocOk_iff.mp rfl)
  intro p bs _ hBs m_all hmAll done hDone
  obtain ⟨v0, hm0⟩ := vk_st_stack8_enter hBs hm hmAll
  obtain ⟨ok0, hm1⟩ := store_cell64 0#64 hm0
  exact vkAlg_wp_store64_imm ok0 (hBody p _ done hDone hm1)

private theorem vk_st_wf_of_prefix12 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m) : st.Wf := by
  unfold VkAlgArenaPrefixAt at hm
  exact (vkAlgArenaLimbsAt_open
    (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)).1

private theorem vk_st_poly1BufAt_ro {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt hdrPtr bufPtr cap st cs ⋆ R) m) :
    cs.length ≤ cap ∧ cap ≤ vkAlgMaxPoly1Len ∧ (∀ n ∈ cs, VkAlgNumInArena st n) ∧
    (∀ hp : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) ∧
    loadVal m i64 hdrPtr = some bufPtr ∧
    loadVal m i64 (hdrPtr + 8#64) = some (BitVec.ofNat 64 cs.length) ∧
    (∀ i (hi : i < cs.length), VkAlgNumRoAt (bufPtr + BitVec.ofNat 64 (32 * i)) (cs[i]'hi) m) ∧
    ∃ pad : Nat, pad < 2 ^ 64 ∧ VkAlgPoly1RoAt hdrPtr ⟨cs, cap, pad⟩ m := by
  obtain ⟨mL, mR, hu, hdj, ⟨hLenLe, hCapLe, hIn, hNorm, padBv, hB⟩, hR⟩ := sep_iff.mp hm
  have hmB : (array64 hdrPtr [bufPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, padBv] ⋆
      VkAlgNumArrayAt bufPtr cs ⋆
      VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (cap - cs.length)) ⋆
      R) m := fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hB, hR⟩)
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hLdC : loadVal m i64 hdrPtr = some bufPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hLdLen : loadVal m i64 (hdrPtr + 8#64) = some (BitVec.ofNat 64 cs.length) := by
    simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hLdCap : loadVal m i64 (hdrPtr + 16#64) = some (BitVec.ofNat 64 cap) := by
    simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hLdPad : loadVal m i64 (hdrPtr + 24#64) = some (BitVec.ofNat 64 padBv.toNat) := by
    rw [BitVec.ofNat_toNat]
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hArr := (vkAlgNumArrayAt_to_ro (by omega)
    (fperm% hmB : (VkAlgNumArrayAt bufPtr cs ⋆ _) m)).2
  exact ⟨hLenLe, hCapLe, hIn, hNorm, hLdC, hLdLen, hArr, padBv.toNat, padBv.isLt,
    bufPtr, hLenLe, hCapLe, padBv.isLt, hLdC, hLdLen, hLdCap, hLdPad, by dsimp; omega, hArr⟩

private theorem vk_st_buf_slot_open {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ R) m) :
    cap ≤ vkAlgMaxPoly1Len ∧
    ∃ oldLen pad : BitVec 64,
      loadVal m i64 hdrPtr = some bufPtr ∧
      loadVal m i64 (hdrPtr + 16#64) = some (BitVec.ofNat 64 cap) ∧
      (array64 hdrPtr [bufPtr, oldLen, BitVec.ofNat 64 cap, pad] ⋆
       VkAlgWordSlots bufPtr (4 * cap) ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, ⟨hCapLe, oldLen, pad, hB⟩, hR⟩ := sep_iff.mp hm
  have hmB : (array64 hdrPtr [bufPtr, oldLen, BitVec.ofNat 64 cap, pad] ⋆
      VkAlgWordSlots bufPtr (4 * cap) ⋆ R) m := fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hB, hR⟩)
  exact ⟨hCapLe, oldLen, pad,
    by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m),
    by simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m), hmB⟩

private theorem vk_st_buf_slot_close {hdrPtr bufPtr oldLen pad : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (array64 hdrPtr [bufPtr, oldLen, BitVec.ofNat 64 cap, pad] ⋆
      VkAlgWordSlots bufPtr (4 * cap) ⋆ R) m) :
    (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, hB, hR⟩ := sep_iff.mp
    (fperm% hm : ((array64 hdrPtr _ ⋆ VkAlgWordSlots bufPtr (4 * cap)) ⋆ R) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hdj, ⟨hCapLe, oldLen, pad, hB⟩, hR⟩

private theorem vk_st_split_slot {base : BitVec 64} {cap len : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hLt : len < cap)
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * len)) (4 * (cap - len)) ⋆ F) m) :
    (VkAlgNumSlot (base + BitVec.ofNat 64 (32 * len)) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (len + 1))) (4 * (cap - (len + 1))) ⋆ F) m := by
  have hSp := vkAlgWordSlots_split_sep (n := 4 * (cap - len)) 4 (by omega) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * len + 8 * 4 = 32 * (len + 1) by omega,
    show 4 * (cap - len) - 4 = 4 * (cap - (len + 1)) by omega] at hSp
  unfold VkAlgNumSlot; exact hSp

private theorem vk_st_nil_buf (base : BitVec 64) (cap : Nat) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base (4 * cap) ⋆ F) m) :
    (VkAlgNumArrayAt base [] ⋆
      VkAlgWordSlots (base + BitVec.ofNat 64 (32 * ([] : List VkAlgNumModel).length))
        (4 * (cap - ([] : List VkAlgNumModel).length)) ⋆ F) m := by
  simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, vkAlgNumArrayAt_nil, BitVec.add_zero]
  exact fperm% hm

private theorem vk_st_store_len_pack {hdrPtr bufPtr oldLen pad : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {done : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hCapLe : cap ≤ vkAlgMaxPoly1Len) (hLenLe : done.length ≤ cap)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st n)
    (hNorm : ∀ hp : 0 < done.length, 0 < (done[done.length - 1]'(by omega)).len)
    (hm : (array64 hdrPtr [bufPtr, oldLen, BitVec.ofNat 64 cap, pad] ⋆
      VkAlgNumArrayAt bufPtr done ⋆
      VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * done.length)) (4 * (cap - done.length)) ⋆
      R) m) :
    storeOk m i64 (hdrPtr + 8#64) ∧
    (VkAlgPoly1BufAt hdrPtr bufPtr cap st done ⋆ R)
      (storeMem m i64 (hdrPtr + 8#64) (BitVec.ofNat 64 done.length)) := by
  obtain ⟨okL, hmL⟩ := store_array64 (BitVec.ofNat 64 done.length) (i := 1) (by simp)
    (fperm% hm : (array64 hdrPtr _ ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmL
  have hPack := vkAlgPoly1BufSlot_pack (st := st) (xs := done) (dlen := done.length)
    hCapLe (Nat.le_refl _) hLenLe (by simpa using hDoneIn) (by simpa using hNorm) (fperm% hmL)
  rw [List.take_length] at hPack
  exact ⟨okL, fperm% hPack⟩

private theorem vk_st_snoc_in_arena {st : VkAlgArenaState} {xs : List VkAlgNumModel}
    {v : VkAlgNumModel} (hIn : ∀ n ∈ xs, VkAlgNumInArena st n) (hv : VkAlgNumInArena st v) :
    ∀ n ∈ xs ++ [v], VkAlgNumInArena st n := fun n hn => by
  simp only [List.mem_append, List.mem_singleton] at hn
  rcases hn with h | rfl
  · exact hIn n h
  · exact hv

private theorem vk_st_snoc_lens {done src : List VkAlgNumModel} {i : Nat} {v : VkAlgNumModel}
    (hLen : done.length = i) (hLt : i < src.length) (hvLen : v.len = (src[i]'hLt).len)
    (hOld : ∀ k (hk : k < done.length) (hks : k < src.length),
      (done[k]'hk).len = (src[k]'hks).len) :
    ∀ k (hk : k < (done ++ [v]).length) (hks : k < src.length),
      ((done ++ [v])[k]'hk).len = (src[k]'hks).len := by
  intro k hk hks
  by_cases hkLt : k < done.length
  · rw [List.getElem_append_left hkLt]; exact hOld k hkLt hks
  · have hkEq : k = done.length := by simp at hk; omega
    subst hkEq; subst hLen; simpa using hvLen

private theorem vk_st_flip_in_arena {st : VkAlgArenaState} {n : VkAlgNumModel} {flip : BitVec 64}
    (hIn : VkAlgNumInArena st n) (hFlip : flip = 0#64 ∨ flip = 1#64) :
    VkAlgNumInArena st
      ⟨n.off, n.len, if n.len = 0 then 0 else (BitVec.ofNat 64 n.neg ^^^ flip).toNat, 0⟩ := by
  have hNegLe := hIn.2.2.2.1
  by_cases h0 : n.len = 0
  · simp only [h0, ↓reduceIte]
    exact ⟨by dsimp; have := hIn.1; omega, vkAlgNumWf_mk hIn.2.1 (by omega) (by omega)
      (fun _ => rfl) (fun k hk => by omega) (fun hp => by omega)⟩
  · simp only [h0, ↓reduceIte]
    have hXLe : (BitVec.ofNat 64 n.neg ^^^ flip).toNat ≤ 1 := by
      have h1 : n.neg = 0 ∨ n.neg = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases hFlip with rfl | rfl <;> simp [h1]
    exact ⟨hIn.1, vkAlgNumWf_mk hIn.2.1 hIn.2.2.1 hXLe (fun hz => by omega)
      hIn.2.2.2.2.2.1 hIn.2.2.2.2.2.2⟩

private theorem vk_st_norm_of_buf {st : VkAlgArenaState} {cs : List VkAlgNumModel}
    (hIn : ∀ n ∈ cs, VkAlgNumInArena st n)
    (hNorm : ∀ hp : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) :
    vkAlgPoly1Norm (cs.map (vkAlgNumVal st.limbs)) = cs.map (vkAlgNumVal st.limbs) := by
  by_cases h0 : cs.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero h0; subst hnil; rfl
  · have hPos : 0 < cs.length := by omega
    have hTop := hNorm hPos
    have hNe : (cs.map (vkAlgNumVal st.limbs)).getD
        ((cs.map (vkAlgNumVal st.limbs)).length - 1) 0 ≠ 0 := by
      rw [List.length_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map]
      intro hz
      have hmem : cs[cs.length - 1]'(by omega) ∈ cs := List.getElem_mem (by omega)
      have := (vkAlgNumVal_eq_zero_iff (hIn _ hmem).2).mp hz; omega
    have htake := vkAlgPoly1Norm_take_trailing (p := cs.map (vkAlgNumVal st.limbs))
      (dlen := (cs.map (vkAlgNumVal st.limbs)).length) (Nat.le_refl _) (Or.inr hNe)
      (fun _ h1 h2 => by omega)
    rw [List.take_length] at htake; exact htake.symm

private theorem vk_st_flip_num_val {st : VkAlgArenaState} {n : VkAlgNumModel} {flip : BitVec 64}
    (hIn : VkAlgNumInArena st n) (hFlip : flip = 0#64 ∨ flip = 1#64) :
    vkAlgNumVal st.limbs
      ⟨n.off, n.len, if n.len = 0 then 0 else (BitVec.ofNat 64 n.neg ^^^ flip).toNat, 0⟩ =
      (if flip = 1#64 then -1 else 1) * vkAlgNumVal st.limbs n := by
  have hNegLe := hIn.2.2.2.1; have hZeroNeg := hIn.2.2.2.2.1
  by_cases h0 : n.len = 0
  · have hz := (vkAlgNumVal_eq_zero_iff hIn.2).mpr h0
    rw [hz, Int.mul_zero]
    simp only [h0, ↓reduceIte]; unfold vkAlgNumVal vkAlgNumSlice; simp [vkAlgLimbsVal]
  · simp only [h0, ↓reduceIte]
    unfold vkAlgNumVal vkAlgNumSlice
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hNegLe with hn0 | hn1 <;>
      rcases hFlip with rfl | rfl <;> simp [*]

private theorem vk_st_scale_neg1_content (cs : List Int) :
    vkAlgPoly1Content (vkAlgPoly1Scale (-1) cs) = vkAlgPoly1Content cs := by
  unfold vkAlgPoly1Content vkAlgPoly1Scale
  have haux : ∀ (xs : List Int) (acc : Nat),
      (xs.map fun c => (-1 : Int) * c).foldl (fun a c => Nat.gcd a c.natAbs) acc =
        xs.foldl (fun a c => Nat.gcd a c.natAbs) acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons x rest ih =>
      intro acc; simp only [List.map_cons, List.foldl_cons]
      have habs : ((-1 : Int) * x).natAbs = x.natAbs := by omega
      rw [habs]; exact ih _
  exact haux cs 0

private theorem vk_st_lc_pos_of_neg0 {st : VkAlgArenaState} {cs : List VkAlgNumModel}
    (hIn : ∀ n ∈ cs, VkAlgNumInArena st n)
    (hNorm : ∀ hp : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len)
    (hPos : 0 < cs.length) :
    let top := cs[cs.length - 1]'(by omega)
    (top.neg = 1 → vkAlgPoly1Lc (cs.map (vkAlgNumVal st.limbs)) < 0) ∧
    (top.neg = 0 → 0 < vkAlgPoly1Lc (cs.map (vkAlgNumVal st.limbs))) := by
  intro top
  have hne : cs.map (vkAlgNumVal st.limbs) ≠ [] := by
    intro h0; have := congrArg List.length h0
    simp only [List.length_map, List.length_nil] at this; omega
  have hlc : vkAlgPoly1Lc (cs.map (vkAlgNumVal st.limbs)) = vkAlgNumVal st.limbs top := by
    unfold vkAlgPoly1Lc
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
      List.getLast_eq_getElem]
    simp only [List.length_map, List.getElem_map]; rfl
  have hMag := vkAlgNumVal_mag_pos (hIn top (List.getElem_mem (by omega))).2 (hNorm hPos)
  rw [hlc]; unfold vkAlgNumVal
  exact ⟨fun h1 => by simp [h1]; omega, fun h0 => by simp [h0]; omega⟩

private theorem vk_st_gcd_finish {st stL : VkAlgArenaState} {pa pb : VkAlgPoly1Model}
    {paL done : List VkAlgNumModel} {flip : BitVec 64}
    (hFlip : flip = 0#64 ∨ flip = 1#64)
    (hInv : VkAlgPrsIdealInv (pa.toIntList st.limbs) (pb.toIntList st.limbs)
      (paL.map (vkAlgNumVal stL.limbs)) [])
    (hCont : paL ≠ [] → vkAlgPoly1Content (paL.map (vkAlgNumVal stL.limbs)) = 1)
    (hLcFlip : paL ≠ [] →
      (flip = 1#64 → vkAlgPoly1Lc (paL.map (vkAlgNumVal stL.limbs)) < 0) ∧
      (flip = 0#64 → 0 < vkAlgPoly1Lc (paL.map (vkAlgNumVal stL.limbs))))
    (hDoneVal : done.map (vkAlgNumVal stL.limbs) =
      vkAlgPoly1Scale (if flip = 1#64 then -1 else 1) (paL.map (vkAlgNumVal stL.limbs)))
    (hDoneLen : done.length = paL.length) :
    vkAlgPoly1IsGcdQ (pa.toIntList st.limbs) (pb.toIntList st.limbs)
      (done.map (vkAlgNumVal stL.limbs)) ∧
    (done ≠ [] → vkAlgPoly1Content (done.map (vkAlgNumVal stL.limbs)) = 1 ∧
      0 < vkAlgPoly1Lc (done.map (vkAlgNumVal stL.limbs))) := by
  let fInt : Int := if flip = 1#64 then -1 else 1
  have hfOr : fInt = 1 ∨ fInt = -1 := by rcases hFlip with rfl | rfl <;> simp [fInt]
  have hGcd := vkAlgPrsIdealInv_finish (g := done.map (vkAlgNumVal stL.limbs)) hInv hfOr
    (by rw [hDoneVal]; exact vkAlgPoly1Eq_refl _)
  refine ⟨hGcd, fun hne => ?_⟩
  have hPaNe : paL ≠ [] := fun h0 => hne (List.eq_nil_of_length_eq_zero (by rw [hDoneLen, h0]; rfl))
  have hPaMapNe : paL.map (vkAlgNumVal stL.limbs) ≠ [] := by simp [hPaNe]
  rcases hFlip with rfl | rfl
  · have hEq : done.map (vkAlgNumVal stL.limbs) = paL.map (vkAlgNumVal stL.limbs) := by
      rw [hDoneVal]; unfold vkAlgPoly1Scale; simp
    rw [hEq]; exact ⟨hCont hPaNe, (hLcFlip hPaNe).2 rfl⟩
  · have hEq : done.map (vkAlgNumVal stL.limbs) =
        vkAlgPoly1Scale (-1) (paL.map (vkAlgNumVal stL.limbs)) := by simpa using hDoneVal
    rw [hEq, vk_st_scale_neg1_content]
    refine ⟨hCont hPaNe, ?_⟩
    have hlt := (hLcFlip hPaNe).1 rfl
    have hSNe : vkAlgPoly1Scale (-1) (paL.map (vkAlgNumVal stL.limbs)) ≠ [] := by
      unfold vkAlgPoly1Scale; simp [hPaNe]
    unfold vkAlgPoly1Lc at hlt ⊢
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hSNe, Option.getD_some,
      List.getLast_eq_getElem]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hPaMapNe, Option.getD_some,
      List.getLast_eq_getElem] at hlt
    simp only [vkAlgPoly1Scale, List.length_map, List.getElem_map] at hlt ⊢
    omega

private theorem vk_st_copy_val_snoc {st : VkAlgArenaState} {src done : List VkAlgNumModel}
    {j : BitVec 64} (hJLt : j.toNat < src.length) (hJ1 : (j + 1).toNat = j.toNat + 1)
    (hPrev : done.map (vkAlgNumVal st.limbs) = (src.take j.toNat).map (vkAlgNumVal st.limbs)) :
    (done ++ [{ src[j.toNat]'hJLt with pad := 0 }]).map (vkAlgNumVal st.limbs) =
      (src.take (j + 1).toNat).map (vkAlgNumVal st.limbs) := by
  rw [List.map_append, List.map_singleton, hPrev, hJ1, vkAlgNumVal_zeroPad,
    List.take_succ_eq_append_getElem hJLt, List.map_append, List.map_singleton]

private theorem vk_st_flip_val_snoc {stL : VkAlgArenaState} {paL done : List VkAlgNumModel}
    {k flip : BitVec 64} (hKLt : k.toNat < paL.length) (hK1 : (k + 1).toNat = k.toNat + 1)
    (hFlip : flip = 0#64 ∨ flip = 1#64) (hPaLIn : ∀ n ∈ paL, VkAlgNumInArena stL n)
    (hPrev : done.map (vkAlgNumVal stL.limbs) =
      vkAlgPoly1Scale (if flip = 1#64 then -1 else 1)
        ((paL.take k.toNat).map (vkAlgNumVal stL.limbs))) :
    let src := paL[k.toNat]'hKLt
    let negN := if src.len = 0 then 0 else (BitVec.ofNat 64 src.neg ^^^ flip).toNat
    (done ++ [({ off := src.off, len := src.len, neg := negN, pad := 0 } : VkAlgNumModel)]).map
        (vkAlgNumVal stL.limbs) =
      vkAlgPoly1Scale (if flip = 1#64 then -1 else 1)
        ((paL.take (k + 1).toNat).map (vkAlgNumVal stL.limbs)) := by
  intro src negN
  rw [List.map_append, List.map_singleton, hPrev, hK1,
    List.take_succ_eq_append_getElem hKLt, List.map_append, List.map_singleton]
  unfold vkAlgPoly1Scale; rw [List.map_append, List.map_singleton]
  congr 1; congr 1; exact vk_st_flip_num_val (hPaLIn src (List.getElem_mem hKLt)) hFlip

private theorem vk_st_gcd_step_inv {st stL st3 st4 : VkAlgArenaState} {pa pb : VkAlgPoly1Model}
    {paL pbL prL done pbN : List VkAlgNumModel} (hWf3 : st3.Wf) (hWf4 : st4.Wf)
    (hExt34 : st3.Extends st4) (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st3 n)
    (hDoneFull : done.length = pbL.length)
    (hDoneMap3 : done.map (vkAlgNumVal st3.limbs) = pbL.map (vkAlgNumVal stL.limbs))
    (hPrsInv : VkAlgPrsIdealInv (pa.toIntList st.limbs) (pb.toIntList st.limbs)
      (paL.map (vkAlgNumVal stL.limbs)) (pbL.map (vkAlgNumVal stL.limbs)))
    (hPbCont : pbL ≠ [] → vkAlgPoly1Content (pbL.map (vkAlgNumVal stL.limbs)) = 1)
    (hRemId : ∃ (c : Int) (q : List Int), 0 < c ∧
      vkAlgPoly1Eq (vkAlgPoly1Scale c (paL.map (vkAlgNumVal stL.limbs)))
        (vkAlgPoly1Add (vkAlgPoly1Mul q (pbL.map (vkAlgNumVal stL.limbs)))
          (prL.map (vkAlgNumVal st3.limbs))))
    (hPbNVal : pbN.map (vkAlgNumVal st4.limbs) =
      vkAlgPoly1PrimPart (prL.map (vkAlgNumVal st3.limbs))) :
    VkAlgPrsIdealInv (pa.toIntList st.limbs) (pb.toIntList st.limbs)
      (done.map (vkAlgNumVal st4.limbs)) (pbN.map (vkAlgNumVal st4.limbs)) ∧
    (done ≠ [] → vkAlgPoly1Content (done.map (vkAlgNumVal st4.limbs)) = 1) ∧
    (pbN ≠ [] → vkAlgPoly1Content (pbN.map (vkAlgNumVal st4.limbs)) = 1) := by
  have hDoneMap4 : done.map (vkAlgNumVal st4.limbs) = pbL.map (vkAlgNumVal stL.limbs) := by
    rw [vkAlgNumVal_map_extends hWf3 hWf4 hExt34 hDoneIn, hDoneMap3]
  obtain ⟨cR, qR, hcR, hRemEq⟩ := hRemId
  refine ⟨by rw [hDoneMap4, hPbNVal]; exact vkAlgPrsIdealInv_step hPrsInv hcR hRemEq,
    fun hne => by
      rw [hDoneMap4]
      exact hPbCont (fun h0 => hne (List.eq_nil_of_length_eq_zero (by rw [hDoneFull, h0]; rfl))),
    fun hne => by
      rw [hPbNVal]; exact vkAlgPoly1PrimPart_content_one (by rw [← hPbNVal]; simp [hne])⟩

private theorem vk_st_mul_comm_eq {a b c : List Int}
    (h : vkAlgPoly1Eq (vkAlgPoly1Mul a b) c) : vkAlgPoly1Eq (vkAlgPoly1Mul b a) c := by
  rw [vkAlgPoly1Eq_iff_evalReal] at h ⊢; intro x
  rw [vkAlgEvalPoly1Real_mul, CReal.mul_comm, ← vkAlgEvalPoly1Real_mul]; exact h x

private theorem vk_st_call_prim_part_ret {Γ : Env}
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    {arenaPtr pPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      outCs.map (vkAlgNumVal st'.limbs) = vkAlgPoly1PrimPart (poly.toIntList st.limbs) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_prim_part"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hPrim; dsimp only [vals, Arg.val, brepVkAlgPoly1PrimPartSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, st, poly, outCap, R, hIn, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨outCs, hVal, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' outCs m' hWf' hExt' hVal hm'

private theorem vk_st_call_prim_part_buf_ret {Γ : Env}
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    {arenaPtr pPtr pCPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64} {pCap outCap : Nat}
    {st : VkAlgArenaState} {pCs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R) m)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      outCs.map (vkAlgNumVal st'.limbs) = vkAlgPoly1PrimPart (pCs.map (vkAlgNumVal st.limbs)) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_prim_part"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf := vk_st_wf_of_prefix12 (fperm% hm)
  obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
    (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap) ⋆ (VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R)) m)
  obtain ⟨_, _, hPIn, _, _, _, _, pad, _, hPRo⟩ := vk_st_poly1BufAt_ro hRest
  apply vk_st_call_prim_part_ret (hPrim := hPrim) (poly := ⟨pCs, pCap, pad⟩) (R := Eq mRest) hPIn
    (fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩)) (fun mF hmF => by subst hmF; exact hPRo)
  · intro rc st' m' hRc hNe hWf' hExt' hmE
    have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hmE : (_ ⋆ Eq mRest) m')
    exact hErr rc st' m' hRc hNe hWf' hExt'
      (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))
  · intro st' outCs m' hWf' hExt' hVal hmOk
    have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hmOk : (_ ⋆ Eq mRest) m')
    exact hOk st' outCs m' hWf' hExt' hVal
      (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))

private theorem vk_st_call_deriv_buf_ret {Γ : Env}
    (hDeriv : Γ.Has "brep_vkalg_poly1_deriv" brepVkAlgPoly1DerivSpec)
    {arenaPtr pPtr pCPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64} {pCap outCap : Nat}
    {st : VkAlgArenaState} {pCs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R) m)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      outCs.map (vkAlgNumVal st'.limbs) = vkAlgPoly1Deriv (pCs.map (vkAlgNumVal st.limbs)) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_deriv"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf := vk_st_wf_of_prefix12 (fperm% hm)
  apply wp_call_of_spec; apply hDeriv; dsimp only [vals, Arg.val, brepVkAlgPoly1DerivSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ outPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hPP : pPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hOP : outPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr h))
    obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
      (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap) ⋆ (VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R)) m)
    obtain ⟨_, _, hPIn, _, _, _, _, pad, _, hPRo⟩ := vk_st_poly1BufAt_ro hRest
    refine ⟨hAP, hPP, hOP, limbsPtr, tmpPtr, outCPtr, st, ⟨pCs, pCap, pad⟩, outCap, Eq mRest,
      hPIn, fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by subst hmF; exact hPRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
        exact hErr rc st' m' (vkAlg_statusOk_of_1356 hRc) hNe hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨dp, hDVal, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        rw [h1]; exact hOk st' dp m' hWf' hExt' hDVal
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))

private theorem vk_st_call_pseudo_rem_buf_ret {Γ : Env}
    (hPrem : Γ.Has "brep_vkalg_poly1_pseudo_rem" brepVkAlgPoly1PseudoRemSpec)
    {arenaPtr aPtr aCPtr bPtr bCPtr outPtr outCPtr scrPtr limbsPtr tmpPtr
      numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {aCap bCap outCap nCap pCap bCapS rCap : Nat}
    {st : VkAlgArenaState} {aCs bCs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
      VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st bCs ⋆ R) m)
    (hSRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCapS rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
       VkAlgPoly1BufAt aPtr aCPtr aCap st' aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st' bCs ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (∃ (c : Int) (q : List Int), 0 < c ∧
        vkAlgPoly1Eq (vkAlgPoly1Scale c (aCs.map (vkAlgNumVal st.limbs)))
          (vkAlgPoly1Add (vkAlgPoly1Mul q (bCs.map (vkAlgNumVal st.limbs)))
            (outCs.map (vkAlgNumVal st'.limbs)))) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
       VkAlgPoly1BufAt aPtr aCPtr aCap st' aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st' bCs ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_pseudo_rem"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf := vk_st_wf_of_prefix12 (fperm% hm)
  apply wp_call_of_spec; apply hPrem; dsimp only [vals, Arg.val, brepVkAlgPoly1PseudoRemSpec]
  by_cases hN : arenaPtr = 0#64 ∨ aPtr = 0#64 ∨ bPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hApP : aPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hBP : bPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inl h)))
    have hOP : outPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hSP : scrPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr (Or.inr h))))
    obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
      (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33)) ⋆
        (VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st bCs ⋆ R)) m)
    obtain ⟨_, _, hAIn, _, _, _, _, padA, _, hARo⟩ := vk_st_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆ _) mRest)
    obtain ⟨_, _, hBIn, _, _, _, _, padB, _, hBRo⟩ := vk_st_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt bPtr bCPtr bCap st bCs ⋆ _) mRest)
    obtain ⟨mAB, mR, huR, hdjR, hAB, hRm⟩ := sep_iff.mp
      (fperm% hRest : ((VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆
        VkAlgPoly1BufAt bPtr bCPtr bCap st bCs) ⋆ R) mRest)
    have hSRoRest := vkAlgScratchHdrRoAt_lift
      (sep_iff.mpr ⟨mAB, mR, huR, hdjR, hAB, rfl⟩) (hSRo mR hRm)
    refine ⟨hAP, hApP, hBP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr,
      ratsPtr, nCap, pCap, bCapS, rCap, outCap, st, ⟨aCs, aCap, padA⟩, ⟨bCs, bCap, padB⟩,
      Eq mRest, hAIn, hBIn, fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by subst hmF; exact ⟨hARo, hBRo, hSRoRest⟩, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
        have hm2 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm1 : (VkAlgPoly1BufAt aPtr _ _ _ _ ⋆ _) m')
        have hm3 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm2 : (VkAlgPoly1BufAt bPtr _ _ _ _ ⋆ _) m')
        exact hErr rc st' m' hRc hNe hWf' hExt' (fperm% hm3)
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨outCs, _, _, _, hRemId, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        have hm2 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm1 : (VkAlgPoly1BufAt aPtr _ _ _ _ ⋆ _) m')
        have hm3 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm2 : (VkAlgPoly1BufAt bPtr _ _ _ _ ⋆ _) m')
        rw [h1]; exact hOk st' outCs m' hWf' hExt' hRemId (fperm% hm3)

private theorem vk_st_call_gcd_prs_buf_ret {Γ : Env}
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    {arenaPtr aPtr aCPtr bPtr bCPtr outPtr outCPtr scrPtr limbsPtr tmpPtr
      numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {aCap bCap outCap nCap pCap bCapS rCap : Nat}
    {st : VkAlgArenaState} {aCs bCs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆
      VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st bCs ⋆ R) m)
    (hSRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCapS rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgPoly1BufAt aPtr aCPtr aCap st' aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st' bCs ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      vkAlgPoly1IsGcdQ (aCs.map (vkAlgNumVal st.limbs)) (bCs.map (vkAlgNumVal st.limbs))
        (outCs.map (vkAlgNumVal st'.limbs)) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgPoly1BufAt aPtr aCPtr aCap st' aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st' bCs ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_gcd_prs"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf := vk_st_wf_of_prefix12 (fperm% hm)
  apply wp_call_of_spec; apply hGcd; dsimp only [vals, Arg.val, brepVkAlgPoly1GcdPrsSpec]
  by_cases hN : arenaPtr = 0#64 ∨ aPtr = 0#64 ∨ bPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hApP : aPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hBP : bPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inl h)))
    have hOP : outPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hSP : scrPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr (Or.inr h))))
    obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
      (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5)) ⋆
        (VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st bCs ⋆ R)) m)
    obtain ⟨_, _, hAIn, _, _, _, _, padA, _, hARo⟩ := vk_st_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆ _) mRest)
    obtain ⟨_, _, hBIn, _, _, _, _, padB, _, hBRo⟩ := vk_st_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt bPtr bCPtr bCap st bCs ⋆ _) mRest)
    obtain ⟨mAB, mR, huR, hdjR, hAB, hRm⟩ := sep_iff.mp
      (fperm% hRest : ((VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆
        VkAlgPoly1BufAt bPtr bCPtr bCap st bCs) ⋆ R) mRest)
    have hSRoRest := vkAlgScratchHdrRoAt_lift
      (sep_iff.mpr ⟨mAB, mR, huR, hdjR, hAB, rfl⟩) (hSRo mR hRm)
    refine ⟨hAP, hApP, hBP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr,
      ratsPtr, nCap, pCap, bCapS, rCap, outCap, st, ⟨aCs, aCap, padA⟩, ⟨bCs, bCap, padB⟩,
      Eq mRest, hAIn, hBIn, fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by subst hmF; exact ⟨hARo, hBRo, hSRoRest⟩, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
        have hm2 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm1 : (VkAlgPoly1BufAt aPtr _ _ _ _ ⋆ _) m')
        have hm3 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm2 : (VkAlgPoly1BufAt bPtr _ _ _ _ ⋆ _) m')
        exact hErr rc st' m' hRc hNe hWf' hExt' (fperm% hm3)
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨outCs, hGcdVal, _, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        have hm2 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm1 : (VkAlgPoly1BufAt aPtr _ _ _ _ ⋆ _) m')
        have hm3 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm2 : (VkAlgPoly1BufAt bPtr _ _ _ _ ⋆ _) m')
        rw [h1]; exact hOk st' outCs m' hWf' hExt' hGcdVal (fperm% hm3)

private theorem vk_st_call_squarefree_ret {Γ : Env}
    (hSf : Γ.Has "brep_vkalg_poly1_squarefree" brepVkAlgPoly1SquarefreeSpec)
    {arenaPtr pPtr outPtr outCPtr scrPtr limbsPtr tmpPtr
      numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {outCap nCap pCap bCap rCap : Nat} {st : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_squarefree"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf := vk_st_wf_of_prefix12 (fperm% hm)
  apply wp_call_of_spec; apply hSf; dsimp only [vals, Arg.val, brepVkAlgPoly1SquarefreeSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hPP : pPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hOP : outPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inl h)))
    have hSP : scrPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr h)))
    refine ⟨hAP, hPP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, outCap, st, poly, R, hIn, hm, hRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨outCs, _, hm'⟩ := h1Ok h1
        rw [h1]; exact hOk st' outCs m' hWf' hExt' hm'

private theorem vk_st_call_eval_rat_sgn_buf_ret {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    {arenaPtr pPtr pCPtr xPtr sgnPtr limbsPtr tmpPtr oldSgn : BitVec 64} {pCap : Nat}
    {st : VkAlgArenaState} {pCs : List VkAlgNumModel} {qx : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInXN : VkAlgNumInArena st qx.num) (hInXD : VkAlgNumInArena st qx.den)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 sgnPtr oldSgn ⋆
      VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R) m)
    (hXRo : ∀ mR, R mR → VkAlgRatRoAt xPtr qx mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 sgnPtr oldSgn ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (s : BitVec 64) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 sgnPtr s ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_eval_rat_sgn"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var xPtr, Arg.var sgnPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf := vk_st_wf_of_prefix12 (fperm% hm)
  apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ xPtr = 0#64 ∨ sgnPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hPP : pPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hXP : xPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inl h)))
    have hSP : sgnPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
      (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 sgnPtr oldSgn) ⋆
        (VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R)) m)
    obtain ⟨_, _, hPIn, _, _, _, _, padP, _, hPRo⟩ := vk_st_poly1BufAt_ro hRest
    obtain ⟨mP, mR, huR, hdjR, hP, hRm⟩ := sep_iff.mp hRest
    have hXRoRest := vkAlgRatRoAt_lift (sep_iff.mpr ⟨mP, mR, huR, hdjR, hP, rfl⟩) (hXRo mR hRm)
    refine ⟨hAP, hPP, hXP, hSP, limbsPtr, tmpPtr, st, ⟨pCs, pCap, padP⟩, qx, oldSgn, Eq mRest,
      hPIn, hInXN, hInXD, fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by subst hmF; exact ⟨hPRo, hXRoRest⟩, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
        exact hErr rc st' m' (vkAlg_statusOk_of_1356 hRc) hNe hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨_, _, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        rw [h1]; exact hOk st' _ m' hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))

/-! ## 2. Function 12: `brep_vkalg_poly1_gcd_prs_wp` -/

private theorem vk_gcd_scr_split {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 1056#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 2112#64) (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 3168#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 4224#64) (4 * 33) ⋆ VkAlgWordSlots polysPtr 8 ⋆
     VkAlgWordSlots (polysPtr + 64#64) 4 ⋆ VkAlgWordSlots (polysPtr + 96#64) 4 ⋆
     VkAlgWordSlots (polysPtr + 128#64) 4 ⋆ R) m := by
  have n1 := vkAlgWordSlots_split_sep (n := 4 * 165) (4 * 33) (by decide)
    (fperm% hm : (VkAlgWordSlots numsPtr (4 * 165) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * (4 * 33)) = 1056#64 from rfl,
    show 4 * 165 - 4 * 33 = 4 * 132 by decide] at n1
  have n2 := vkAlgWordSlots_split_sep (n := 4 * 132) (4 * 33) (by decide)
    (fperm% n1 : (VkAlgWordSlots (numsPtr + 1056#64) (4 * 132) ⋆ _) m)
  rw [BitVec.add_assoc, show 1056#64 + BitVec.ofNat 64 (8 * (4 * 33)) = 2112#64 from rfl,
    show 4 * 132 - 4 * 33 = 4 * 99 by decide] at n2
  have n3 := vkAlgWordSlots_split_sep (n := 4 * 99) (4 * 33) (by decide)
    (fperm% n2 : (VkAlgWordSlots (numsPtr + 2112#64) (4 * 99) ⋆ _) m)
  rw [BitVec.add_assoc, show 2112#64 + BitVec.ofNat 64 (8 * (4 * 33)) = 3168#64 from rfl,
    show 4 * 99 - 4 * 33 = 4 * 66 by decide] at n3
  have n4 := vkAlgWordSlots_split_sep (n := 4 * 66) (4 * 33) (by decide)
    (fperm% n3 : (VkAlgWordSlots (numsPtr + 3168#64) (4 * 66) ⋆ _) m)
  rw [BitVec.add_assoc, show 3168#64 + BitVec.ofNat 64 (8 * (4 * 33)) = 4224#64 from rfl,
    show 4 * 66 - 4 * 33 = 4 * 33 by decide] at n4
  have p1 := vkAlgWordSlots_split_sep (n := 4 * 5) 8 (by decide)
    (fperm% n4 : (VkAlgWordSlots polysPtr (4 * 5) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, show 4 * 5 - 8 = 12 by decide] at p1
  have p2 := vkAlgWordSlots_split_sep (n := 12) 4 (by decide)
    (fperm% p1 : (VkAlgWordSlots (polysPtr + 64#64) 12 ⋆ _) m)
  rw [BitVec.add_assoc, show 64#64 + BitVec.ofNat 64 (8 * 4) = 96#64 from rfl,
    show 12 - 4 = 8 by decide] at p2
  have p3 := vkAlgWordSlots_split_sep (n := 8) 4 (by decide)
    (fperm% p2 : (VkAlgWordSlots (polysPtr + 96#64) 8 ⋆ _) m)
  rw [BitVec.add_assoc, show 96#64 + BitVec.ofNat 64 (8 * 4) = 128#64 from rfl,
    show 8 - 4 = 4 by decide] at p3
  exact fperm% p3

private theorem vk_gcd_scr_join {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 1056#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 2112#64) (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 3168#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 4224#64) (4 * 33) ⋆ VkAlgWordSlots polysPtr 8 ⋆
     VkAlgWordSlots (polysPtr + 64#64) 4 ⋆ VkAlgWordSlots (polysPtr + 96#64) 4 ⋆
     VkAlgWordSlots (polysPtr + 128#64) 4 ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m := by
  have p3 := vkAlgWordSlots_join_sep (base := polysPtr + 96#64) (n := 8) 4 (by decide)
    (by rw [show polysPtr + 96#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 128#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% hm)
  have p2 := vkAlgWordSlots_join_sep (base := polysPtr + 64#64) (n := 12) 4 (by decide)
    (by rw [show polysPtr + 64#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 96#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% p3)
  have p1 := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * 5) 8 (by decide)
    (by rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl]; exact fperm% p2)
  have n4 := vkAlgWordSlots_join_sep (base := numsPtr + 3168#64) (n := 4 * 66) (4 * 33) (by decide)
    (by rw [show numsPtr + 3168#64 + BitVec.ofNat 64 (8 * (4 * 33)) = numsPtr + 4224#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% p1)
  have n3 := vkAlgWordSlots_join_sep (base := numsPtr + 2112#64) (n := 4 * 99) (4 * 33) (by decide)
    (by rw [show numsPtr + 2112#64 + BitVec.ofNat 64 (8 * (4 * 33)) = numsPtr + 3168#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% n4)
  have n2 := vkAlgWordSlots_join_sep (base := numsPtr + 1056#64) (n := 4 * 132) (4 * 33) (by decide)
    (by rw [show numsPtr + 1056#64 + BitVec.ofNat 64 (8 * (4 * 33)) = numsPtr + 2112#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% n3)
  have n1 := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 165) (4 * 33) (by decide)
    (by rw [show BitVec.ofNat 64 (8 * (4 * 33)) = 1056#64 from rfl]; exact fperm% n2)
  exact fperm% n1

private theorem vk_gcd_close_3slots {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot (polysPtr + 64#64) (numsPtr + 2112#64) 33 ⋆
     VkAlgPoly1BufSlot (polysPtr + 96#64) (numsPtr + 3168#64) 33 ⋆
     VkAlgPoly1BufSlot (polysPtr + 128#64) (numsPtr + 4224#64) 33 ⋆
     VkAlgWordSlots numsPtr (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 1056#64) (4 * 33) ⋆
     VkAlgWordSlots polysPtr 8 ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m := by
  have w1 := vkAlgPoly1BufSlot_to_words
    (fperm% hm : (VkAlgPoly1BufSlot (polysPtr + 64#64) _ _ ⋆ _) m)
  have w2 := vkAlgPoly1BufSlot_to_words
    (fperm% w1 : (VkAlgPoly1BufSlot (polysPtr + 96#64) _ _ ⋆ _) m)
  have w3 := vkAlgPoly1BufSlot_to_words
    (fperm% w2 : (VkAlgPoly1BufSlot (polysPtr + 128#64) _ _ ⋆ _) m)
  exact vk_gcd_scr_join (fperm% w3)

private theorem vk_gcd_write_flip_prep {outPtr outCPtr paPtr paCPtr : BitVec 64}
    {outCap k : Nat} {oldOLen oPad flip : BitVec 64} {st : VkAlgArenaState}
    {done paL : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hLt : k < outCap) (hKLt : k < paL.length) (hDoneLen : done.length = k)
    (hm : (array64 outPtr [outCPtr, oldOLen, BitVec.ofNat 64 outCap, oPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length)) (4 * (outCap - done.length)) ⋆
      VkAlgPoly1BufAt paPtr paCPtr 33 st paL ⋆ F) m) :
    let src := paL[k]'hKLt
    let dst := outCPtr + BitVec.ofNat 64 (32 * k)
    let negN := if src.len = 0 then 0 else (BitVec.ofNat 64 src.neg ^^^ flip).toNat
    let nv : VkAlgNumModel := ⟨src.off, src.len, negN, 0⟩
    let m1 := storeMem m i64 dst (BitVec.ofNat 64 src.off)
    let m2 := storeMem m1 i64 (dst + 8#64) (BitVec.ofNat 64 src.len)
    let m3 := storeMem m2 i64 (dst + 16#64) (BitVec.ofNat 64 negN)
    let m4 := storeMem m3 i64 (dst + 24#64) 0#64
    loadVal m i64 outPtr = some outCPtr ∧ loadVal m i64 paPtr = some paCPtr ∧
    loadVal m i64 (paCPtr + BitVec.ofNat 64 (32 * k)) = some (BitVec.ofNat 64 src.off) ∧
    storeOk m i64 dst ∧
    loadVal m1 i64 outPtr = some outCPtr ∧ loadVal m1 i64 paPtr = some paCPtr ∧
    loadVal m1 i64 (paCPtr + BitVec.ofNat 64 (32 * k) + 8#64) = some (BitVec.ofNat 64 src.len) ∧
    storeOk m1 i64 (dst + 8#64) ∧
    loadVal m2 i64 paPtr = some paCPtr ∧
    loadVal m2 i64 (paCPtr + BitVec.ofNat 64 (32 * k) + 8#64) = some (BitVec.ofNat 64 src.len) ∧
    loadVal m2 i64 outPtr = some outCPtr ∧
    loadVal m2 i64 (paCPtr + BitVec.ofNat 64 (32 * k) + 16#64) = some (BitVec.ofNat 64 src.neg) ∧
    storeOk m2 i64 (dst + 16#64) ∧
    (src.len ≠ 0 → BitVec.ofNat 64 negN = BitVec.ofNat 64 src.neg ^^^ flip) ∧
    (src.len = 0 → BitVec.ofNat 64 negN = 0#64) ∧
    loadVal m3 i64 outPtr = some outCPtr ∧ storeOk m3 i64 (dst + 24#64) ∧
    (array64 outPtr [outCPtr, oldOLen, BitVec.ofNat 64 outCap, oPad] ⋆
     VkAlgNumArrayAt outCPtr (done ++ [nv]) ⋆
     VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (done ++ [nv]).length))
       (4 * (outCap - (done ++ [nv]).length)) ⋆
     VkAlgPoly1BufAt paPtr paCPtr 33 st paL ⋆ F) m4 := by
  obtain ⟨_, _, _, _, hLdPa0, _, hPaArr0, _⟩ := vk_st_poly1BufAt_ro
    (fperm% hm : (VkAlgPoly1BufAt paPtr paCPtr 33 st paL ⋆ _) m)
  have hSrc0 := hPaArr0 k hKLt
  have hSp := vk_st_split_slot hLt (by rw [← hDoneLen]; exact fperm% hm :
    (VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * k)) (4 * (outCap - k)) ⋆ _) m)
  let src := paL[k]'hKLt
  let negN := if src.len = 0 then 0 else (BitVec.ofNat 64 src.neg ^^^ flip).toNat
  have hNegLt : negN < 2 ^ 64 := by
    change (if src.len = 0 then 0 else (BitVec.ofNat 64 src.neg ^^^ flip).toNat) < 2 ^ 64
    split
    · decide
    · exact BitVec.isLt _
  obtain ⟨o0, o1, o2, o3, ⟨_, hm1⟩, ⟨_, hm2⟩, ⟨_, hm3⟩, hm4⟩ := vkAlgNumSlot_store_steps
    ⟨src.off, src.len, negN, 0⟩ hSrc0.1 hSrc0.2.1 hNegLt (show (0 : Nat) < 2 ^ 64 by decide)
    (fperm% hSp)
  obtain ⟨_, _, _, _, hLdPa1, _, hPaArr1, _⟩ := vk_st_poly1BufAt_ro
    (fperm% hm1 : (VkAlgPoly1BufAt paPtr paCPtr 33 st paL ⋆ _) _)
  obtain ⟨_, _, _, _, hLdPa2, _, hPaArr2, _⟩ := vk_st_poly1BufAt_ro
    (fperm% hm2 : (VkAlgPoly1BufAt paPtr paCPtr 33 st paL ⋆ _) _)
  have hSnoc := vkAlgNumArrayAt_snoc (xs := done) (x := ⟨src.off, src.len, negN, 0⟩)
    (by rw [hDoneLen]; exact fperm% hm4 :
      (VkAlgNumArrayAt outCPtr done ⋆
       VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * done.length)) ⟨src.off, src.len, negN, 0⟩ ⋆ _) _)
  refine ⟨by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm : (array64 outPtr _ ⋆ _) m),
    hLdPa0, hSrc0.2.2.2.2.1, o0,
    by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm1 : (array64 outPtr _ ⋆ _) _),
    hLdPa1, (hPaArr1 k hKLt).2.2.2.2.2.1, o1, hLdPa2, (hPaArr2 k hKLt).2.2.2.2.2.1,
    by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm2 : (array64 outPtr _ ⋆ _) _),
    (hPaArr2 k hKLt).2.2.2.2.2.2.1, o2,
    fun hne => by
      simp only [hne, ↓reduceIte]
      exact BitVec.eq_of_toNat_eq (vkAlg_bv64_ofNat_toNat (BitVec.isLt _)),
    fun hz => by simp only [hz, ↓reduceIte],
    by have hL := loadVal_array64 (i := 0) (by simp) (fperm% hm3 : (array64 outPtr _ ⋆ _) _)
       simpa [negN] using hL, o3,
    by rw [List.length_append, List.length_singleton, hDoneLen]; exact fperm% hSnoc⟩

public theorem brep_vkalg_poly1_gcd_prs_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    (hPrem : Γ.Has "brep_vkalg_poly1_pseudo_rem" brepVkAlgPoly1PseudoRemSpec) :
    ∀ xs m Q X, brepVkAlgPoly1GcdPrsSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly1_gcd_prs.body xs m Q X := by
  dsimp [brep_vkalg_poly1_gcd_prs]
  rintro ⟨arenaPtr, aPtr, bPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly1_gcd_prs_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hApP, hBP, hOP, hSP, limbsPtr, tmpPtr, outCPtr,
      numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, outCap, st, pa, pb, R,
      hPaIn, hPbIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  have hWf := vk_st_wf_of_prefix12 (fperm% hm0)
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5)) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hARoR, hBRoR, hSRoR⟩ := hRoR mR hRm
  have hSRo := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hSRoR
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hmHide0 : VkAlgHide _ := ⟨hmEq0⟩; clear hmEq0 hm0
  have hP2 := vkAlg_bv64_idx32_k (k := 2#64) (c := 64#64)
  have hP3 := vkAlg_bv64_idx32_k (k := 3#64) (c := 96#64)
  have hP4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
  have hN66 := vkAlg_bv64_idx32_k (k := 66#64) (c := 2112#64)
  have hN99 := vkAlg_bv64_idx32_k (k := 99#64) (c := 3168#64)
  have hN132 := vkAlg_bv64_idx32_k (k := 132#64) (c := 4224#64)
  sym =>
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.1
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic => apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic =>
    have hSp := vk_gcd_scr_split (fperm% hmHide0.val)
    obtain ⟨oa0, oa1, oa2, oa3, hSa⟩ := vkAlgPoly1BufSlot_init4_steps (cap := 33) (by decide)
      (fperm% hSp : (VkAlgWordSlots (polysPtr + 64#64) 4 ⋆
        VkAlgWordSlots (numsPtr + 2112#64) (4 * 33) ⋆ _) m)
    obtain ⟨ob0, ob1, ob2, ob3, hSb⟩ := vkAlgPoly1BufSlot_init4_steps (cap := 33) (by decide)
      (fperm% hSa : (VkAlgWordSlots (polysPtr + 96#64) 4 ⋆
        VkAlgWordSlots (numsPtr + 3168#64) (4 * 33) ⋆ _) _)
    obtain ⟨or0, or1, or2, or3, hSr⟩ := vkAlgPoly1BufSlot_init4_steps (cap := 33) (by decide)
      (fperm% hSb : (VkAlgWordSlots (polysPtr + 128#64) 4 ⋆
        VkAlgWordSlots (numsPtr + 4224#64) (4 * 33) ⋆ _) _)
    have hLdP0 := hSRo.2.2.2.2.2.2.2.2.2.2.1; have hLdN0 := hSRo.2.2.2.2.2.2.2.2.1
    have hLdN1 := (vkAlgScratchHdrRoAt_lift (fperm% hSa : (_ ⋆ Eq mR) _) hSRoR).2.2.2.2.2.2.2.2.1
    have hLdN2 := (vkAlgScratchHdrRoAt_lift (fperm% hSb : (_ ⋆ Eq mR) _) hSRoR).2.2.2.2.2.2.2.2.1
    have hSrHide : VkAlgHide _ := ⟨hSr⟩; clear hSp hSa hSb hSr hmHide0
    apply vkAlg_wp_load64 hLdP0
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP0
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP0
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN0
  fsteps_nogrp; ftactic => (try dsimp only); rw [hP2, hP3, hP4, hN66]; apply vkAlg_wp_store64 oa0
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm oa1
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm oa2
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm oa3
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN1
  fsteps_nogrp; ftactic => (try dsimp only); rw [hN99]; apply vkAlg_wp_store64 ob0
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm ob1
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm ob2
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm ob3
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN2
  fsteps_nogrp; ftactic => (try dsimp only); rw [hN132]; apply vkAlg_wp_store64 or0
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm or1
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm or2
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm or3
  fsteps_nogrp; ftactic =>
    apply vk_st_call_prim_part_ret (hPrim := hPrim) (poly := pa) (hIn := hPaIn)
    · exact fperm% hSrHide.val
    · exact fun mF hmF => vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hARoR
    · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hmE
      exact hQ rc1 st1 m1 hRc1 hWf1 hExt1 (fun h => absurd h hNe1) (fun _ =>
        fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_gcd_close_3slots (fperm% hmE)))))
    intro st1 pa0 m1 hWf1 hExt1 hPa0Val hm1; clear hSrHide
    have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
  fsteps_nogrp; ftactic =>
    obtain ⟨hPbIn1, _⟩ := vkAlgListNumInArena_extends hWf hWf1 hExt1 hPbIn
    apply vk_st_call_prim_part_ret (hPrim := hPrim) (poly := pb) (hIn := hPbIn1)
    · exact fperm% hm1Hide.val
    · exact fun mF hmF => vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hBRoR
    · intro rc2 st2 m2 hRc2 hNe2 hWf2 hExt2 hmE
      have sA := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hmE : (VkAlgPoly1BufAt (polysPtr + 64#64) _ _ _ _ ⋆ _) m2)
      exact hQ rc2 st2 m2 hRc2 hWf2 (vkAlgArenaExtends_trans hExt1 hExt2) (fun h => absurd h hNe2)
        (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_gcd_close_3slots (fperm% sA)))))
    intro st2 pb0 m2 hWf2 hExt2 hPb0Val hm2; clear hm1Hide
    have hm2Hide : VkAlgHide _ := ⟨hm2⟩; clear hm2
  fsteps_nogrp; ftactic =>
    have hPa0In1 := (vk_st_poly1BufAt_ro
      (fperm% hm2Hide.val : (VkAlgPoly1BufAt (polysPtr + 64#64) _ _ _ _ ⋆ _) m2)).2.2.1
    have hPa0Ext := vkAlgNumVal_map_extends hWf1 hWf2 hExt2 hPa0In1
    have hPbExt1 := vkAlgNumVal_map_extends hWf hWf1 hExt1 hPbIn
    have hPb0Val0 :
        pb0.map (vkAlgNumVal st2.limbs) = vkAlgPoly1PrimPart (pb.toIntList st.limbs) := by
      unfold VkAlgPoly1Model.toIntList at hPb0Val ⊢; rw [hPbExt1] at hPb0Val; exact hPb0Val
    have hPa0Val0 :
        pa0.map (vkAlgNumVal st2.limbs) = vkAlgPoly1PrimPart (pa.toIntList st.limbs) := by
      rw [hPa0Ext, hPa0Val]
    floop_inv
      (inv := fun (_rc, iter, ()) ml => iter.toNat ≤ 64 ∧
        ∃ (stL : VkAlgArenaState) (paL pbL : List VkAlgNumModel),
          stL.Wf ∧ st.Extends stL ∧
          VkAlgPrsIdealInv (pa.toIntList st.limbs) (pb.toIntList st.limbs)
            (paL.map (vkAlgNumVal stL.limbs)) (pbL.map (vkAlgNumVal stL.limbs)) ∧
          (paL ≠ [] → vkAlgPoly1Content (paL.map (vkAlgNumVal stL.limbs)) = 1) ∧
          (pbL ≠ [] → vkAlgPoly1Content (pbL.map (vkAlgNumVal stL.limbs)) = 1) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stL 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgPoly1BufAt (polysPtr + 64#64) (numsPtr + 2112#64) 33 stL paL ⋆
           VkAlgPoly1BufAt (polysPtr + 96#64) (numsPtr + 3168#64) 33 stL pbL ⋆
           VkAlgPoly1BufSlot (polysPtr + 128#64) (numsPtr + 4224#64) 33 ⋆
           VkAlgWordSlots numsPtr (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 1056#64) (4 * 33) ⋆
           VkAlgWordSlots polysPtr 8 ⋆ Eq mR) ml)
      (μ := fun (_, iter, ()) => 64 - iter.toNat)
    · fjump
      refine ⟨Nat.zero_le _, st2, pa0, pb0, hWf2, vkAlgArenaExtends_trans hExt1 hExt2,
        by rw [hPa0Val0, hPb0Val0]; exact vkAlgPrsIdealInv_init _ _,
        fun hne => by
          rw [hPa0Val0]; exact vkAlgPoly1PrimPart_content_one (by rw [← hPa0Val0]; simp [hne]),
        fun hne => by
          rw [hPb0Val0]; exact vkAlgPoly1PrimPart_content_one (by rw [← hPb0Val0]; simp [hne]),
        fperm% (vkAlgPoly1BufAt_extends hWf1 hWf2 hExt2 (fperm% hm2Hide.val))⟩
    rename_i ml ihL hItLe stL paL pbL hWfL hExtL hPrsInv hPaCont hPbCont hmL
    have hmLHide : VkAlgHide _ := ⟨hmL⟩; have hPrsInvH : VkAlgHide _ := ⟨hPrsInv⟩
    clear hmL hPrsInv
    obtain ⟨hPbLLe, _, hPbLIn, hPbLNorm, _, hLdPbLen, _, _⟩ := vk_st_poly1BufAt_ro
      (fperm% hmLHide.val : (VkAlgPoly1BufAt (polysPtr + 96#64) _ _ _ _ ⋆ _) ml)
    apply vkAlg_wp_load64 hLdPbLen
  fsteps_nogrp
  · ftactic =>
      have sA := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hmLHide.val : (VkAlgPoly1BufAt (polysPtr + 64#64) _ _ _ _ ⋆ _) ml)
      have sB := vkAlgPoly1BufAt_to_slot_sep
        (fperm% sA : (VkAlgPoly1BufAt (polysPtr + 96#64) _ _ _ _ ⋆ _) ml)
      exact hQ 2#64 stL ml vkAlg_statusOk_2 hWfL hExtL (fun h => absurd h (by decide))
        (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_gcd_close_3slots (fperm% sB)))))
  · ftactic =>
      have hBPos : 0 < pbL.length := by
        have : (0 : BitVec 64).toNat = 0 := rfl
        have hM := Nat.mod_eq_of_lt (a := pbL.length) (b := 2 ^ 64) (by omega); omega
      have hItLt : iter.toNat < 64 := by
        have : BitVec.toNat (64 : BitVec 64) = 64 := rfl; omega
      have hIt1 : (iter + 1).toNat = iter.toNat + 1 := by
        change (iter + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := iter) (by omega)
      apply vk_st_call_pseudo_rem_buf_ret (hPrem := hPrem) (numsPtr := numsPtr)
      · exact fperm% hmLHide.val
      · exact fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR
      · intro rc3 st3 m3 hRc3 hNe3 hWf3 hExt3 hmE
        have sA := vkAlgPoly1BufAt_to_slot_sep
          (fperm% hmE : (VkAlgPoly1BufAt (polysPtr + 64#64) _ _ _ _ ⋆ _) m3)
        have sB := vkAlgPoly1BufAt_to_slot_sep
          (fperm% sA : (VkAlgPoly1BufAt (polysPtr + 96#64) _ _ _ _ ⋆ _) m3)
        exact hQ rc3 st3 m3 hRc3 hWf3 (vkAlgArenaExtends_trans hExtL hExt3) (fun h => absurd h hNe3)
          (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_gcd_close_3slots (fperm% sB)))))
      intro st3 prL m3 hWf3 hExt3 hRemId hm3; clear hmLHide
      have hRemIdH : VkAlgHide _ := ⟨hRemId⟩; clear hRemId
      have sA := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hm3 : (VkAlgPoly1BufAt (polysPtr + 64#64) _ _ _ _ ⋆ _) m3)
      obtain ⟨_, oldALen, aPad, _, _, hAOpen⟩ := vk_st_buf_slot_open
        (fperm% sA : (VkAlgPoly1BufSlot (polysPtr + 64#64) (numsPtr + 2112#64) 33 ⋆ _) m3)
      have hAOpenHide : VkAlgHide _ := ⟨hAOpen⟩; clear hm3 sA hAOpen
      obtain ⟨hPbIn3, _⟩ := vkAlgListNumInArena_extends hWfL hWf3 hExt3 hPbLIn
    fsteps_nogrp; ftactic =>
      floop_inv
        (inv := fun (j, ()) mlJ => j.toNat ≤ pbL.length ∧
          ∃ done : List VkAlgNumModel, done.length = j.toNat ∧
            (∀ k (hk : k < done.length) (hkb : k < pbL.length),
              (done[k]'hk).len = (pbL[k]'hkb).len) ∧
            done.map (vkAlgNumVal st3.limbs) = (pbL.take j.toNat).map (vkAlgNumVal st3.limbs) ∧
            (∀ n ∈ done, VkAlgNumInArena st3 n) ∧
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st3 12 ⋆
             VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
             array64 (polysPtr + 64#64) [numsPtr + 2112#64, oldALen, BitVec.ofNat 64 33, aPad] ⋆
             VkAlgNumArrayAt (numsPtr + 2112#64) done ⋆
             VkAlgWordSlots ((numsPtr + 2112#64) + BitVec.ofNat 64 (32 * done.length))
               (4 * (33 - done.length)) ⋆
             VkAlgPoly1BufAt (polysPtr + 96#64) (numsPtr + 3168#64) 33 st3 pbL ⋆
             VkAlgPoly1BufAt (polysPtr + 128#64) (numsPtr + 4224#64) 33 st3 prL ⋆
             VkAlgWordSlots numsPtr (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 1056#64) (4 * 33) ⋆
             VkAlgWordSlots polysPtr 8 ⋆ Eq mR) mlJ)
        (μ := fun (j, ()) => pbL.length - j.toNat)
      · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h _ => by simp at h, rfl,
          fun _ h => by simp at h,
          fperm% (vk_st_nil_buf (numsPtr + 2112#64) 33 (fperm% hAOpenHide.val))⟩
      rename_i mlJ ihJ hJLe done hDoneLen hDoneLens hDoneVal hDoneIn hmJ
      have hmJHide : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
      obtain ⟨_, _, _, _, hLdPbC, hLdPbLenJ, _, _⟩ := vk_st_poly1BufAt_ro
        (fperm% hmJHide.val : (VkAlgPoly1BufAt (polysPtr + 96#64) _ _ _ _ ⋆ _) mlJ)
      apply vkAlg_wp_load64 hLdPbLenJ
    fsteps_nogrp
    · ftactic =>
        have hJLt : j.toNat < pbL.length := by
          have hM := Nat.mod_eq_of_lt (a := pbL.length) (b := 2 ^ 64) (by omega); omega
        have hJ1 : (j + 1).toNat = j.toNat + 1 := by
          change (j + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := j) (by omega)
        have hLdPaC : loadVal mlJ i64 (polysPtr + 64#64) = some (numsPtr + 2112#64) := by
          simpa using loadVal_array64 (i := 0) (by simp)
            (fperm% hmJHide.val : (array64 (polysPtr + 64#64) _ ⋆ _) mlJ)
        apply vkAlg_wp_load64 hLdPaC
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPbC
      fsteps_nogrp; ftactic =>
        have hSp := vk_st_split_slot (cap := 33) (by omega)
          (fperm% hmJHide.val : (VkAlgWordSlots _ (4 * (33 - done.length)) ⋆ _) mlJ)
        rw [vkAlg_bv64_mul32, ← hDoneLen]
        apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
        refine ⟨pbL[j.toNat]'hJLt, _, fperm% hSp, fun mF hmF => by
          rw [vkAlg_bv64_mul32]
          exact (vk_st_poly1BufAt_ro
            (fperm% hmF : (VkAlgPoly1BufAt (polysPtr + 96#64) _ _ _ _ ⋆ _) mF)).2.2.2.2.2.2.1
            j.toNat hJLt, ?_⟩
        intro m4 hm4
      fsteps_nogrp
      · ftactic => rw [hJ1]; omega
      · ftactic =>
        have hSnoc := vkAlgNumArrayAt_snoc (xs := done) (x := { pbL[j.toNat]'hJLt with pad := 0 })
          (fperm% hm4 : (VkAlgNumArrayAt (numsPtr + 2112#64) done ⋆
            VkAlgNumAt ((numsPtr + 2112#64) + BitVec.ofNat 64 (32 * done.length)) _ ⋆ _) m4)
        exact ⟨by rw [hJ1]; omega, done ++ [{ pbL[j.toNat]'hJLt with pad := 0 }],
          by rw [hJ1]; simp [hDoneLen], vk_st_snoc_lens hDoneLen hJLt rfl hDoneLens,
          vk_st_copy_val_snoc hJLt hJ1 hDoneVal, vk_st_snoc_in_arena hDoneIn
            (vkAlgNumInArena_zeroPad (hPbIn3 (pbL[j.toNat]'hJLt) (List.getElem_mem hJLt))),
          by rw [List.length_append, List.length_singleton]; exact fperm% hSnoc⟩
    ftactic =>
      have hDoneFull : done.length = pbL.length := by
        have hM := Nat.mod_eq_of_lt (a := pbL.length) (b := 2 ^ 64) (by omega); omega
      have hDoneMap3 : done.map (vkAlgNumVal st3.limbs) = pbL.map (vkAlgNumVal stL.limbs) := by
        rw [hDoneVal, List.take_of_length_le (by omega),
          vkAlgNumVal_map_extends hWfL hWf3 hExt3 hPbLIn]
      obtain ⟨okALen, hmAPack⟩ := vk_st_store_len_pack (by decide) (by omega) hDoneIn
        (fun hp => by
          rw [hDoneLens (done.length - 1) (by omega) (by omega)]
          have hN := hPbLNorm (by omega); simpa [hDoneFull] using hN)
        (fperm% hmJHide.val)
      have sB := vkAlgPoly1BufAt_to_slot_sep (fperm% hmAPack :
        (VkAlgPoly1BufAt (polysPtr + 96#64) _ _ _ _ ⋆ _) _)
      have sBHide : VkAlgHide _ := ⟨sB⟩; clear hmJHide hmAPack sB
      apply vkAlg_wp_load64 hLdPbLenJ
    fsteps_nogrp; ftactic => rw [← hDoneFull]; apply vkAlg_wp_store64 okALen
    fsteps_nogrp; ftactic =>
      apply vk_st_call_prim_part_buf_ret (hPrim := hPrim)
      · exact fperm% sBHide.val
      · intro rc4 st4 m4 hRc4 hNe4 hWf4 hExt4 hmE
        have sA := vkAlgPoly1BufAt_to_slot_sep
          (fperm% hmE : (VkAlgPoly1BufAt (polysPtr + 64#64) _ _ _ _ ⋆ _) m4)
        have sR := vkAlgPoly1BufAt_to_slot_sep
          (fperm% sA : (VkAlgPoly1BufAt (polysPtr + 128#64) _ _ _ _ ⋆ _) m4)
        exact hQ rc4 st4 m4 hRc4 hWf4
          (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExtL hExt3) hExt4)
          (fun h => absurd h hNe4)
          (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_gcd_close_3slots (fperm% sR)))))
      intro st4 pbN m4 hWf4 hExt4 hPbNVal hm4; clear sBHide
      have sR := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hm4 : (VkAlgPoly1BufAt (polysPtr + 128#64) _ _ _ _ ⋆ _) m4)
      have hm4A := vkAlgPoly1BufAt_extends hWf3 hWf4 hExt4
        (fperm% sR : (VkAlgPoly1BufAt (polysPtr + 64#64) _ _ _ _ ⋆ _) m4)
      have hm4Hide : VkAlgHide _ := ⟨hm4A⟩; clear hm4 sR hm4A
    fsteps_nogrp
    · ftactic => rw [hIt1]; omega
    · ftactic =>
      obtain ⟨hInv4, hC1, hC2⟩ := vk_st_gcd_step_inv hWf3 hWf4 hExt4 hDoneIn hDoneFull hDoneMap3
        hPrsInvH.val hPbCont hRemIdH.val hPbNVal
      exact ⟨by rw [hIt1]; omega, st4, done, pbN, hWf4,
        vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExtL hExt3) hExt4,
        hInv4, hC1, hC2, fperm% hm4Hide.val⟩
  ftactic =>
    have hPbNil : pbL = [] := List.eq_nil_of_length_eq_zero (by
      have hM := Nat.mod_eq_of_lt (a := pbL.length) (b := 2 ^ 64) (by omega)
      have : (0 : BitVec 64).toNat = 0 := rfl; omega)
    subst hPbNil
    obtain ⟨hPaLLe, _, hPaLIn, hPaLNorm, hLdPaC, hLdPaLen, hPaLArr, _⟩ := vk_st_poly1BufAt_ro
      (fperm% hmLHide.val : (VkAlgPoly1BufAt (polysPtr + 64#64) _ _ _ _ ⋆ _) ml)
    obtain ⟨hOutCapLe, oldOLen, oPad, hLdOC, hLdOCap, hmOOpen⟩ := vk_st_buf_slot_open
      (fperm% hmLHide.val : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) ml)
    have hmOOpenHide : VkAlgHide _ := ⟨hmOOpen⟩; clear hmOOpen
    apply vkAlg_wp_load64 hLdPaLen
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdOCap
  fsteps_nogrp
  · ftactic =>
      have sA := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hmLHide.val : (VkAlgPoly1BufAt (polysPtr + 64#64) _ _ _ _ ⋆ _) ml)
      have sB := vkAlgPoly1BufAt_to_slot_sep
        (fperm% sA : (VkAlgPoly1BufAt (polysPtr + 96#64) _ _ _ _ ⋆ _) ml)
      exact hQ 5#64 stL ml vkAlg_statusOk_5 hWfL hExtL (fun h => absurd h (by decide))
        (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_gcd_close_3slots (fperm% sB)))))
  ftactic =>
    have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hPaLeOut : paL.length ≤ outCap := by
      have hM1 := Nat.mod_eq_of_lt (a := paL.length) (b := 2 ^ 64) (by omega)
      have hM2 := Nat.mod_eq_of_lt (a := outCap) (b := 2 ^ 64) (by omega); omega
    clear hmLHide
    apply wp_join_group (ts := [i64]) (P := fun (flip, ()) mF =>
      ml = mF ∧ (flip = 0#64 ∨ flip = 1#64) ∧
      (paL ≠ [] → (flip = 1#64 → vkAlgPoly1Lc (paL.map (vkAlgNumVal stL.limbs)) < 0) ∧
        (flip = 0#64 → 0 < vkAlgPoly1Lc (paL.map (vkAlgNumVal stL.limbs)))))
    · rintro _Jf ⟨flip, ⟨⟩⟩ mF ⟨rfl, hFlip, hLcFlip⟩
      sym =>
      fsteps_nogrp; ftactic =>
        floop_inv
          (inv := fun (k, ()) mlK => k.toNat ≤ paL.length ∧
            ∃ done : List VkAlgNumModel, done.length = k.toNat ∧
              (∀ idx (hi : idx < done.length) (hpa : idx < paL.length),
                (done[idx]'hi).len = (paL[idx]'hpa).len) ∧
              done.map (vkAlgNumVal stL.limbs) =
                vkAlgPoly1Scale (if flip = 1#64 then -1 else 1)
                  ((paL.take k.toNat).map (vkAlgNumVal stL.limbs)) ∧
              (∀ n ∈ done, VkAlgNumInArena stL n) ∧
              (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stL 12 ⋆
               array64 outPtr [outCPtr, oldOLen, BitVec.ofNat 64 outCap, oPad] ⋆
               VkAlgNumArrayAt outCPtr done ⋆
               VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
                 (4 * (outCap - done.length)) ⋆
               VkAlgPoly1BufAt (polysPtr + 64#64) (numsPtr + 2112#64) 33 stL paL ⋆
               VkAlgPoly1BufAt (polysPtr + 96#64) (numsPtr + 3168#64) 33 stL [] ⋆
               VkAlgPoly1BufSlot (polysPtr + 128#64) (numsPtr + 4224#64) 33 ⋆
               VkAlgWordSlots numsPtr (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 1056#64) (4 * 33) ⋆
               VkAlgWordSlots polysPtr 8 ⋆ Eq mR) mlK)
          (μ := fun (k, ()) => paL.length - k.toNat)
        · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h _ => by simp at h, rfl,
            fun _ h => by simp at h, fperm% (vk_st_nil_buf outCPtr outCap (fperm% hmOOpenHide.val))⟩
        rename_i mlK ihK hKLe done hDoneLen hDoneLens hDoneVal hDoneIn hmK
        have hmKHide : VkAlgHide _ := ⟨hmK⟩; clear hmK
        obtain ⟨_, _, _, _, hLdPaCK, hLdPaLenK, hPaArrK, _⟩ := vk_st_poly1BufAt_ro
          (fperm% hmKHide.val : (VkAlgPoly1BufAt (polysPtr + 64#64) _ _ _ _ ⋆ _) mlK)
        apply vkAlg_wp_load64 hLdPaLenK
      fsteps_nogrp
      · ftactic =>
          have hKLt : k.toNat < paL.length := by
            have hM := Nat.mod_eq_of_lt (a := paL.length) (b := 2 ^ 64) (by omega); omega
          have hK1 : (k + 1).toNat = k.toNat + 1 := by
            change (k + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := k) (by omega)
          let src := paL[k.toNat]'hKLt
          obtain ⟨hLdOC0, hLdPa0, hLdOff0, o0, hLdOC1, hLdPa1, hLdLen1, o1, hLdPa2, hLdLen2,
            hLdOC2, hLdNeg2, o2, hXorEq, hZeroEq, hLdOC3, o3, hm4⟩ :=
            vk_gcd_write_flip_prep (outCap := outCap) (k := k.toNat) (flip := flip)
              (by omega) hKLt hDoneLen (fperm% hmKHide.val)
          have hSrcLenLt := (hPaArrK k.toNat hKLt).2.1
          have hm4Hide : VkAlgHide _ := ⟨hm4⟩; clear hm4 hmKHide
          apply vkAlg_wp_load64 hLdOC0
        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPa0
        fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32]; apply vkAlg_wp_load64 hLdOff0
        fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32]; apply vkAlg_wp_store64 o0
        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdOC1
        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPa1
        fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32]; apply vkAlg_wp_load64 hLdLen1
        fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32]; apply vkAlg_wp_store64 o1
        fsteps_nogrp; ftactic =>
          let negN := if src.len = 0 then 0 else (BitVec.ofNat 64 src.neg ^^^ flip).toNat
          let m3 := storeMem (storeMem (storeMem mlK i64 (outCPtr + BitVec.ofNat 64 (32 * k.toNat))
            (BitVec.ofNat 64 src.off)) i64 (outCPtr + BitVec.ofNat 64 (32 * k.toNat) + 8#64)
            (BitVec.ofNat 64 src.len)) i64 (outCPtr + BitVec.ofNat 64 (32 * k.toNat) + 16#64)
            (BitVec.ofNat 64 negN)
          apply wp_join_group (ts := []) (P := fun () mJ => mJ = m3)
          · rintro _Jn ⟨⟩ mJ rfl; sym =>
            fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdOC3
            fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32]; apply vkAlg_wp_store64_imm o3
            fsteps_nogrp
            · ftactic => rw [hK1]; omega
            · ftactic =>
              exact ⟨by rw [hK1]; omega, done ++ [⟨src.off, src.len, negN, 0⟩],
                by rw [hK1]; simp [hDoneLen], vk_st_snoc_lens hDoneLen hKLt rfl hDoneLens,
                vk_st_flip_val_snoc hKLt hK1 hFlip hPaLIn hDoneVal,
                vk_st_snoc_in_arena hDoneIn
                  (vk_st_flip_in_arena (hPaLIn _ (List.getElem_mem hKLt)) hFlip),
                by dsimp only [src, negN]; exact fperm% hm4Hide.val⟩
          intro Jn hJn; apply vkAlg_wp_load64 hLdPa2
        fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32]; apply vkAlg_wp_load64 hLdLen2
        fsteps_nogrp
        · ftactic =>
            have hL0 : src.len = 0 := by
              have hB : (BitVec.ofNat 64 src.len).toNat = 0 := by
                rw [(by assumption : BitVec.ofNat 64 src.len = 0)]; rfl
              rwa [vkAlg_bv64_ofNat_toNat hSrcLenLt] at hB
            apply vkAlg_wp_load64 hLdOC2
          fsteps_nogrp; ftactic =>
            rw [vkAlg_bv64_mul32]; apply vkAlg_wp_store64_imm o2
            rw [wp_jump]; apply hJn; dsimp only [m3, src, negN]; rw [hZeroEq hL0]; rfl
        · ftactic =>
            have hLNe : src.len ≠ 0 :=
              fun h0 => (by assumption : BitVec.ofNat 64 src.len ≠ 0) (by rw [h0]; rfl)
            apply vkAlg_wp_load64 hLdOC2
          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPa2
          fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32]; apply vkAlg_wp_load64 hLdNeg2
          fsteps_nogrp; ftactic =>
            rw [vkAlg_bv64_mul32]; apply vkAlg_wp_store64 o2
            rw [wp_jump]; apply hJn; dsimp only [m3, src, negN]; rw [hXorEq hLNe]
      ftactic =>
        have hDoneFull : done.length = paL.length := by
          have hM := Nat.mod_eq_of_lt (a := paL.length) (b := 2 ^ 64) (by omega); omega
        have hDoneValFull : done.map (vkAlgNumVal stL.limbs) =
            vkAlgPoly1Scale (if flip = 1#64 then -1 else 1) (paL.map (vkAlgNumVal stL.limbs)) := by
          rw [hDoneVal, List.take_of_length_le (by omega)]
        obtain ⟨okOLen, hmOPack⟩ := vk_st_store_len_pack hOutCapLe (by omega) hDoneIn
          (fun hp => by
            rw [hDoneLens (done.length - 1) (by omega) (by omega)]
            have hN := hPaLNorm (by omega); simpa [hDoneFull] using hN)
          (fperm% hmKHide.val)
        have sA := vkAlgPoly1BufAt_to_slot_sep (fperm% hmOPack :
          (VkAlgPoly1BufAt (polysPtr + 64#64) _ _ _ _ ⋆ _) _)
        have sB := vkAlgPoly1BufAt_to_slot_sep (fperm% sA :
          (VkAlgPoly1BufAt (polysPtr + 96#64) _ _ _ _ ⋆ _) _)
        have hmFin := vkAlg_sep_eq_to_pred hRm (fperm% (vk_gcd_close_3slots (fperm% sB)))
        have hmFinHide : VkAlgHide _ := ⟨hmFin⟩; clear hmOPack sA sB hmFin hmKHide
        obtain ⟨hIsGcd0, hNormOut⟩ :=
          vk_st_gcd_finish hFlip hPrsInvH.val hPaCont hLcFlip hDoneValFull hDoneFull
        apply vkAlg_wp_load64 hLdPaLenK
      fsteps_nogrp; ftactic =>
        rw [← hDoneFull]; apply vkAlg_wp_store64 okOLen
        exact hQ 1#64 stL _ vkAlg_statusOk_1 hWfL hExtL
          (fun _ => ⟨done, hIsGcd0, hNormOut, fperm% hmFinHide.val⟩) (fun h => absurd rfl h)
    intro Jf hJf; apply vkAlg_wp_load64 hLdPaLen
  fsteps_nogrp
  · ftactic =>
      have hPaPos : 0 < paL.length := by
        have : (0 : BitVec 64).toNat = 0 := rfl
        have hM := Nat.mod_eq_of_lt (a := paL.length) (b := 2 ^ 64) (by omega); omega
      have hPm1 : (BitVec.ofNat 64 paL.length - 1).toNat = paL.length - 1 := by
        change (BitVec.ofNat 64 paL.length - 1#64).toNat = _
        rw [vkAlg_bv64_sub1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
          vkAlg_bv64_ofNat_toNat (by omega)]
      have hTopRo := hPaLArr (paL.length - 1) (by omega)
      have hLcSignH : VkAlgHide _ := ⟨vk_st_lc_pos_of_neg0 hPaLIn hPaLNorm hPaPos⟩
      apply vkAlg_wp_load64 hLdPaC
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPaLen
    fsteps_nogrp; ftactic =>
      rw [vkAlg_bv64_mul32, hPm1]; apply vkAlg_wp_load64 hTopRo.2.2.2.2.2.2.1
    fsteps_nogrp
    · ftactic => exact ⟨rfl, Or.inr rfl, fun _ => ⟨fun _ => hLcSignH.val.1
        (vkAlg_bv64_eq1_nat hTopRo.2.2.1 (by assumption : BitVec.ofNat 64 _ = 1)),
        fun h => absurd h (by decide)⟩⟩
    · ftactic => exact ⟨rfl, Or.inl rfl, fun _ => ⟨fun h => absurd h (by decide), fun _ =>
        hLcSignH.val.2 (by
          have hmem : paL[paL.length - 1]'(by omega) ∈ paL := List.getElem_mem (by omega)
          have hLe := (hPaLIn _ hmem).2.2.2.1
          have hNe : (paL[paL.length - 1]'(by omega)).neg ≠ 1 := fun h1 =>
            (by assumption : BitVec.ofNat 64 _ ≠ 1) (by rw [h1]; rfl)
          omega)⟩⟩
  · ftactic => exact ⟨rfl, Or.inl rfl, fun hne => absurd (List.eq_nil_of_length_eq_zero (by
      have hM := Nat.mod_eq_of_lt (a := paL.length) (b := 2 ^ 64) (by omega)
      have : (0 : BitVec 64).toNat = 0 := rfl; omega)) hne⟩

/-! ## 3. Function 13: `brep_vkalg_poly1_squarefree_wp` -/

private theorem vk_sf_scr_split {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots (numsPtr + 5280#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 6336#64) (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 7392#64) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 5) ⋆ VkAlgWordSlots (polysPtr + 160#64) 4 ⋆
     VkAlgWordSlots (polysPtr + 192#64) 4 ⋆ VkAlgWordSlots (polysPtr + 224#64) 4 ⋆ R) m := by
  have n1 := vkAlgWordSlots_split_sep (n := 4 * 264) (4 * 165) (by decide)
    (fperm% hm : (VkAlgWordSlots numsPtr (4 * 264) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * (4 * 165)) = 5280#64 from rfl,
    show 4 * 264 - 4 * 165 = 4 * 99 by decide] at n1
  have n2 := vkAlgWordSlots_split_sep (n := 4 * 99) (4 * 33) (by decide)
    (fperm% n1 : (VkAlgWordSlots (numsPtr + 5280#64) (4 * 99) ⋆ _) m)
  rw [BitVec.add_assoc, show 5280#64 + BitVec.ofNat 64 (8 * (4 * 33)) = 6336#64 from rfl,
    show 4 * 99 - 4 * 33 = 4 * 66 by decide] at n2
  have n3 := vkAlgWordSlots_split_sep (n := 4 * 66) (4 * 33) (by decide)
    (fperm% n2 : (VkAlgWordSlots (numsPtr + 6336#64) (4 * 66) ⋆ _) m)
  rw [BitVec.add_assoc, show 6336#64 + BitVec.ofNat 64 (8 * (4 * 33)) = 7392#64 from rfl,
    show 4 * 66 - 4 * 33 = 4 * 33 by decide] at n3
  have p1 := vkAlgWordSlots_split_sep (n := 4 * 8) (4 * 5) (by decide)
    (fperm% n3 : (VkAlgWordSlots polysPtr (4 * 8) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * (4 * 5)) = 160#64 from rfl,
    show 4 * 8 - 4 * 5 = 12 by decide] at p1
  have p2 := vkAlgWordSlots_split_sep (n := 12) 4 (by decide)
    (fperm% p1 : (VkAlgWordSlots (polysPtr + 160#64) 12 ⋆ _) m)
  rw [BitVec.add_assoc, show 160#64 + BitVec.ofNat 64 (8 * 4) = 192#64 from rfl,
    show 12 - 4 = 8 by decide] at p2
  have p3 := vkAlgWordSlots_split_sep (n := 8) 4 (by decide)
    (fperm% p2 : (VkAlgWordSlots (polysPtr + 192#64) 8 ⋆ _) m)
  rw [BitVec.add_assoc, show 192#64 + BitVec.ofNat 64 (8 * 4) = 224#64 from rfl,
    show 8 - 4 = 4 by decide] at p3
  exact fperm% p3

private theorem vk_sf_scr_join {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots (numsPtr + 5280#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 6336#64) (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 7392#64) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 5) ⋆ VkAlgWordSlots (polysPtr + 160#64) 4 ⋆
     VkAlgWordSlots (polysPtr + 192#64) 4 ⋆ VkAlgWordSlots (polysPtr + 224#64) 4 ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m := by
  have p3 := vkAlgWordSlots_join_sep (base := polysPtr + 192#64) (n := 8) 4 (by decide)
    (by rw [show polysPtr + 192#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 224#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% hm)
  have p2 := vkAlgWordSlots_join_sep (base := polysPtr + 160#64) (n := 12) 4 (by decide)
    (by rw [show polysPtr + 160#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 192#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% p3)
  have p1 := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * 8) (4 * 5) (by decide)
    (by rw [show BitVec.ofNat 64 (8 * (4 * 5)) = 160#64 from rfl]; exact fperm% p2)
  have n3 := vkAlgWordSlots_join_sep (base := numsPtr + 6336#64) (n := 4 * 66) (4 * 33) (by decide)
    (by rw [show numsPtr + 6336#64 + BitVec.ofNat 64 (8 * (4 * 33)) = numsPtr + 7392#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% p1)
  have n2 := vkAlgWordSlots_join_sep (base := numsPtr + 5280#64) (n := 4 * 99) (4 * 33) (by decide)
    (by rw [show numsPtr + 5280#64 + BitVec.ofNat 64 (8 * (4 * 33)) = numsPtr + 6336#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% n3)
  have n1 := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 264) (4 * 165) (by decide)
    (by rw [show BitVec.ofNat 64 (8 * (4 * 165)) = 5280#64 from rfl]; exact fperm% n2)
  exact fperm% n1

private theorem vk_sf_close_3slots {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot (polysPtr + 160#64) (numsPtr + 5280#64) 33 ⋆
     VkAlgPoly1BufSlot (polysPtr + 192#64) (numsPtr + 6336#64) 33 ⋆
     VkAlgPoly1BufSlot (polysPtr + 224#64) (numsPtr + 7392#64) 33 ⋆
     VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m := by
  have w1 := vkAlgPoly1BufSlot_to_words
    (fperm% hm : (VkAlgPoly1BufSlot (polysPtr + 160#64) _ _ ⋆ _) m)
  have w2 := vkAlgPoly1BufSlot_to_words
    (fperm% w1 : (VkAlgPoly1BufSlot (polysPtr + 192#64) _ _ ⋆ _) m)
  have w3 := vkAlgPoly1BufSlot_to_words
    (fperm% w2 : (VkAlgPoly1BufSlot (polysPtr + 224#64) _ _ ⋆ _) m)
  exact vk_sf_scr_join (fperm% w3)

private theorem vk_sf_empty_out {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m) :
    storeOk m i64 (outPtr + 8#64) ∧
    (VkAlgPoly1BufAt outPtr outCPtr outCap st [] ⋆ R) (storeMem m i64 (outPtr + 8#64) 0#64) := by
  obtain ⟨hCapLe, oldLen, pad, _, _, hmO⟩ := vk_st_buf_slot_open hm
  obtain ⟨okL, hmP⟩ := vk_st_store_len_pack (st := st) (done := []) hCapLe (Nat.zero_le _)
    (fun _ h => by simp at h) (fun hp => by simp at hp)
    (fperm% (vk_st_nil_buf outCPtr outCap (fperm% hmO)))
  exact ⟨okL, fperm% hmP⟩

public theorem brep_vkalg_poly1_squarefree_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hDeriv : Γ.Has "brep_vkalg_poly1_deriv" brepVkAlgPoly1DerivSpec)
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    (hDivEx : Γ.Has "brep_vkalg_poly1_div_exact" brepVkAlgPoly1DivExactSpec)
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec) :
    ∀ xs m Q X, brepVkAlgPoly1SquarefreeSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly1_squarefree.body xs m Q X := by
  dsimp [brep_vkalg_poly1_squarefree]
  rintro ⟨arenaPtr, pPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly1_squarefree_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hPP, hOP, hSP, limbsPtr, tmpPtr, outCPtr,
      numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, outCap, st, poly, R,
      hPIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  have hWf := vk_st_wf_of_prefix12 (fperm% hm0)
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8)) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hPRoR, hSRoR⟩ := hRoR mR hRm
  have hPRo := vkAlgPoly1RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hPRoR
  have hSRo := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hSRoR
  rcases hPRo with ⟨_, hPLenLe, hPCapLe, _, _, hLdPLen, _, _, _, _⟩
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hmHide0 : VkAlgHide _ := ⟨hmEq0⟩; clear hmEq0 hm0
  have hP5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
  have hP6 := vkAlg_bv64_idx32_k (k := 6#64) (c := 192#64)
  have hP7 := vkAlg_bv64_idx32_k (k := 7#64) (c := 224#64)
  have hN165 := vkAlg_bv64_idx32_k (k := 165#64) (c := 5280#64)
  have hN198 := vkAlg_bv64_idx32_k (k := 198#64) (c := 6336#64)
  have hN231 := vkAlg_bv64_idx32_k (k := 231#64) (c := 7392#64)
  sym =>
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.1
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic => apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic => apply vkAlg_wp_load64 hLdPLen
  fsteps_nogrp
  · ftactic =>
      obtain ⟨okL0, hmE0⟩ := vk_sf_empty_out (st := st) (fperm% hmHide0.val)
      have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
      have hNil : poly.coeffs = [] := List.eq_nil_of_length_eq_zero (by
        have hB : (BitVec.ofNat 64 poly.coeffs.length).toNat = 0 := by
          rw [(by assumption : BitVec.ofNat 64 poly.coeffs.length = 0)]; rfl
        rwa [vkAlg_bv64_ofNat_toNat (by omega)] at hB)
      apply vkAlg_wp_store64_imm okL0
      exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
        (fun _ => ⟨[], by
          simpa [VkAlgPoly1Model.toIntList, hNil] using
            vkAlg_squarefree_of_len_le_two (p := []) (pp := []) rfl (by decide),
          fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmE0 : (_ ⋆ Eq mR) _))⟩)
        (fun h => absurd rfl h)
  ftactic =>
    have hSp := vk_sf_scr_split (fperm% hmHide0.val)
    obtain ⟨op0, op1, op2, op3, hSp1⟩ := vkAlgPoly1BufSlot_init4_steps (cap := 33) (by decide)
      (fperm% hSp : (VkAlgWordSlots (polysPtr + 160#64) 4 ⋆
        VkAlgWordSlots (numsPtr + 5280#64) (4 * 33) ⋆ _) m)
    obtain ⟨od0, od1, od2, od3, hSp2⟩ := vkAlgPoly1BufSlot_init4_steps (cap := 33) (by decide)
      (fperm% hSp1 : (VkAlgWordSlots (polysPtr + 192#64) 4 ⋆
        VkAlgWordSlots (numsPtr + 6336#64) (4 * 33) ⋆ _) _)
    obtain ⟨og0, og1, og2, og3, hSp3⟩ := vkAlgPoly1BufSlot_init4_steps (cap := 33) (by decide)
      (fperm% hSp2 : (VkAlgWordSlots (polysPtr + 224#64) 4 ⋆
        VkAlgWordSlots (numsPtr + 7392#64) (4 * 33) ⋆ _) _)
    have hLdP0 := hSRo.2.2.2.2.2.2.2.2.2.2.1
    have hLdN0 := hSRo.2.2.2.2.2.2.2.2.1
    have hLdN1 := (vkAlgScratchHdrRoAt_lift (fperm% hSp1 : (_ ⋆ Eq mR) _) hSRoR).2.2.2.2.2.2.2.2.1
    have hLdN2 := (vkAlgScratchHdrRoAt_lift (fperm% hSp2 : (_ ⋆ Eq mR) _) hSRoR).2.2.2.2.2.2.2.2.1
    have hSp3Hide : VkAlgHide _ := ⟨hSp3⟩; clear hSp hSp1 hSp2 hSp3 hmHide0
    apply vkAlg_wp_load64 hLdP0
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP0
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP0
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN0
  fsteps_nogrp; ftactic => (try dsimp only); rw [hP5, hP6, hP7, hN165]; apply vkAlg_wp_store64 op0
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm op1
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm op2
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm op3
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN1
  fsteps_nogrp; ftactic => (try dsimp only); rw [hN198]; apply vkAlg_wp_store64 od0
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm od1
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm od2
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm od3
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN2
  fsteps_nogrp; ftactic => (try dsimp only); rw [hN231]; apply vkAlg_wp_store64 og0
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og1
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og2
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og3
  fsteps_nogrp; ftactic =>
    apply vk_st_call_prim_part_ret (hPrim := hPrim) (poly := poly) (hIn := hPIn)
    · exact fperm% hSp3Hide.val
    · exact fun mF hmF => vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hPRoR
    · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hmE
      exact hQ rc1 st1 m1 hRc1 hWf1 hExt1 (fun h => absurd h hNe1) (fun _ =>
        fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sf_close_3slots (fperm% hmE)))))
    intro st1 ppCs m1 hWf1 hExt1 hPpVal hm1; clear hSp3Hide
    have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
    obtain ⟨hPpLe, _, hPpIn, hPpNorm, _, hLdPpLen1, _, _⟩ := vk_st_poly1BufAt_ro
      (fperm% hm1Hide.val : (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) m1)
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPpLen1
  fsteps_nogrp
  · ftactic =>
      have hPpLenLe2 : ppCs.length ≤ 2 := by
        have hM := Nat.mod_eq_of_lt (a := ppCs.length) (b := 2 ^ 64) (by omega)
        have : (2 : BitVec 64).toNat = 2 := rfl; omega
      obtain ⟨hOutCapLe, oldOLen, oPad, _, hLdOCap, hmOOpen⟩ := vk_st_buf_slot_open
        (fperm% hm1Hide.val : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m1)
      have hmOOpenHide : VkAlgHide _ := ⟨hmOOpen⟩; clear hmOOpen
      apply vkAlg_wp_load64 hLdPpLen1
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdOCap
    fsteps_nogrp
    · ftactic =>
        have sP := vkAlgPoly1BufAt_to_slot_sep (fperm% hm1Hide.val :
          (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) m1)
        exact hQ 5#64 st1 m1 vkAlg_statusOk_5 hWf1 hExt1 (fun h => absurd h (by decide))
          (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sf_close_3slots (fperm% sP)))))
    ftactic =>
      have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
      have hPpLeOut : ppCs.length ≤ outCap := by
        have hM1 := Nat.mod_eq_of_lt (a := ppCs.length) (b := 2 ^ 64) (by omega)
        have hM2 := Nat.mod_eq_of_lt (a := outCap) (b := 2 ^ 64) (by omega); omega
      clear hm1Hide
      floop_inv
        (inv := fun (i, ()) ml => i.toNat ≤ ppCs.length ∧
          ∃ done : List VkAlgNumModel, done.length = i.toNat ∧
            (∀ k (hk : k < done.length) (hp : k < ppCs.length),
              (done[k]'hk).len = (ppCs[k]'hp).len) ∧
            done.map (vkAlgNumVal st1.limbs) = (ppCs.take i.toNat).map (vkAlgNumVal st1.limbs) ∧
            (∀ n ∈ done, VkAlgNumInArena st1 n) ∧
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 12 ⋆
             array64 outPtr [outCPtr, oldOLen, BitVec.ofNat 64 outCap, oPad] ⋆
             VkAlgNumArrayAt outCPtr done ⋆
             VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
               (4 * (outCap - done.length)) ⋆
             VkAlgPoly1BufAt (polysPtr + 160#64) (numsPtr + 5280#64) 33 st1 ppCs ⋆
             VkAlgPoly1BufSlot (polysPtr + 192#64) (numsPtr + 6336#64) 33 ⋆
             VkAlgPoly1BufSlot (polysPtr + 224#64) (numsPtr + 7392#64) 33 ⋆
             VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ Eq mR) ml)
        (μ := fun (i, ()) => ppCs.length - i.toNat)
      · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h _ => by simp at h, rfl,
          fun _ h => by simp at h, fperm% (vk_st_nil_buf outCPtr outCap (fperm% hmOOpenHide.val))⟩
      rename_i ml ihC hILe done hDoneLen hDoneLens hDoneVal hDoneIn hmL
      have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
      obtain ⟨_, _, _, _, hLdPpCL, hLdPpLenL, _, _⟩ := vk_st_poly1BufAt_ro
        (fperm% hmLHide.val : (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) ml)
      apply vkAlg_wp_load64 hLdPpLenL
    fsteps_nogrp
    · ftactic =>
        have hILt : i.toNat < ppCs.length := by
          have hM := Nat.mod_eq_of_lt (a := ppCs.length) (b := 2 ^ 64) (by omega); omega
        have hI1 : (i + 1).toNat = i.toNat + 1 := by
          change (i + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := i) (by omega)
        have hLdOC : loadVal ml i64 outPtr = some outCPtr := by
          simpa using loadVal_array64 (i := 0) (by simp)
            (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
        apply vkAlg_wp_load64 hLdOC
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPpCL
      fsteps_nogrp; ftactic =>
        have hSp := vk_st_split_slot (cap := outCap) (by omega)
          (fperm% hmLHide.val : (VkAlgWordSlots _ (4 * (outCap - done.length)) ⋆ _) ml)
        rw [vkAlg_bv64_mul32, ← hDoneLen]
        apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
        refine ⟨ppCs[i.toNat]'hILt, _, fperm% hSp, fun mF hmF => by
          rw [vkAlg_bv64_mul32]
          exact (vk_st_poly1BufAt_ro (fperm% hmF :
            (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) mF)).2.2.2.2.2.2.1 i.toNat hILt, ?_⟩
        intro m2 hm2
      fsteps_nogrp
      · ftactic => rw [hI1]; omega
      · ftactic =>
        have hSnoc := vkAlgNumArrayAt_snoc (xs := done) (x := { ppCs[i.toNat]'hILt with pad := 0 })
          (fperm% hm2 : (VkAlgNumArrayAt outCPtr done ⋆
            VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * done.length)) _ ⋆ _) m2)
        exact ⟨by rw [hI1]; omega, done ++ [{ ppCs[i.toNat]'hILt with pad := 0 }],
          by rw [hI1]; simp [hDoneLen], vk_st_snoc_lens hDoneLen hILt rfl hDoneLens,
          vk_st_copy_val_snoc hILt hI1 hDoneVal, vk_st_snoc_in_arena hDoneIn
            (vkAlgNumInArena_zeroPad (hPpIn (ppCs[i.toNat]'hILt) (List.getElem_mem hILt))),
          by rw [List.length_append, List.length_singleton]; exact fperm% hSnoc⟩
    ftactic =>
      have hDoneFull : done.length = ppCs.length := by
        have hM := Nat.mod_eq_of_lt (a := ppCs.length) (b := 2 ^ 64) (by omega); omega
      have hDoneEq :
          done.map (vkAlgNumVal st1.limbs) = vkAlgPoly1PrimPart (poly.toIntList st.limbs) := by
        rw [hDoneVal, List.take_of_length_le (by omega), hPpVal]
      obtain ⟨okOLen, hmOPack⟩ := vk_st_store_len_pack hOutCapLe (by omega) hDoneIn
        (fun hp => by
          rw [hDoneLens (done.length - 1) (by omega) (by omega)]
          have hN := hPpNorm (by omega); simpa [hDoneFull] using hN)
        (fperm% hmLHide.val)
      have sP := vkAlgPoly1BufAt_to_slot_sep (fperm% hmOPack :
        (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) _)
      have hmFin := vkAlg_sep_eq_to_pred hRm (fperm% (vk_sf_close_3slots (fperm% sP)))
      have hmFinHide : VkAlgHide _ := ⟨hmFin⟩; clear hmOPack sP hmFin hmLHide
      apply vkAlg_wp_load64 hLdPpLenL
    fsteps_nogrp; ftactic =>
      rw [← hDoneFull]; apply vkAlg_wp_store64 okOLen
      exact hQ 1#64 st1 _ vkAlg_statusOk_1 hWf1 hExt1
        (fun _ => ⟨done, vkAlg_squarefree_of_len_le_two hDoneEq (by simp [hDoneFull, hPpLenLe2]),
          fperm% hmFinHide.val⟩) (fun h => absurd rfl h)
  ftactic =>
    have hPpLenGt2 : 2 < ppCs.length := by
      have hM := Nat.mod_eq_of_lt (a := ppCs.length) (b := 2 ^ 64) (by omega)
      have : (2 : BitVec 64).toNat = 2 := rfl; omega
    apply vk_st_call_deriv_buf_ret (hDeriv := hDeriv)
    · exact fperm% hm1Hide.val
    · intro rc2 st2 m2 hRc2 hNe2 hWf2 hExt2 hmE
      have sP := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hmE : (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) m2)
      exact hQ rc2 st2 m2 hRc2 hWf2 (vkAlgArenaExtends_trans hExt1 hExt2) (fun h => absurd h hNe2)
        (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sf_close_3slots (fperm% sP)))))
    intro st2 dpCs m2 hWf2 hExt2 hDpVal hm2; clear hm1Hide
    have hm2Hide : VkAlgHide _ := ⟨hm2⟩; clear hm2
  fsteps_nogrp; ftactic =>
    apply vk_st_call_gcd_prs_buf_ret (hGcd := hGcd)
    · exact fperm% hm2Hide.val
    · exact fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR
    · intro rc3 st3 m3 hRc3 hNe3 hWf3 hExt3 hmE
      have sP := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hmE : (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) m3)
      have sD := vkAlgPoly1BufAt_to_slot_sep
        (fperm% sP : (VkAlgPoly1BufAt (polysPtr + 192#64) _ _ _ _ ⋆ _) m3)
      exact hQ rc3 st3 m3 hRc3 hWf3
        (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt1 hExt2) hExt3)
        (fun h => absurd h hNe3)
        (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sf_close_3slots (fperm% sD)))))
    intro st3 ggCs m3 hWf3 hExt3 hGgGcd hm3; clear hm2Hide
    have sD := vkAlgPoly1BufAt_to_slot_sep
      (fperm% hm3 : (VkAlgPoly1BufAt (polysPtr + 192#64) _ _ _ _ ⋆ _) m3)
    have hm3Hide : VkAlgHide _ := ⟨sD⟩; clear hm3 sD
    obtain ⟨hGgLe, _, hGgIn3, hGgNorm3, _, hLdGgLen, _, _⟩ := vk_st_poly1BufAt_ro
      (fperm% hm3Hide.val : (VkAlgPoly1BufAt (polysPtr + 224#64) _ _ _ _ ⋆ _) m3)
    have hExt03 := vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt1 hExt2) hExt3
    have hPpExt2 := vkAlgNumVal_map_extends hWf1 hWf2 hExt2 hPpIn
    have hPpExt3 := vkAlgNumVal_map_extends hWf1 hWf3 (vkAlgArenaExtends_trans hExt2 hExt3) hPpIn
    have hPpVal3 :
        ppCs.map (vkAlgNumVal st3.limbs) = vkAlgPoly1PrimPart (poly.toIntList st.limbs) := by
      rw [hPpExt3, hPpVal]
    have hGgGcd3 : vkAlgPoly1IsGcdQ (ppCs.map (vkAlgNumVal st3.limbs))
        (vkAlgPoly1Deriv (ppCs.map (vkAlgNumVal st3.limbs)))
        (ggCs.map (vkAlgNumVal st3.limbs)) := by
      rwa [hPpExt2, hDpVal, ← hPpExt3] at hGgGcd
    have hPpNe : ppCs.map (vkAlgNumVal st3.limbs) ≠ [] := by
      intro h0; have := congrArg List.length h0
      simp only [List.length_map, List.length_nil] at this; omega
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdGgLen
  fsteps_nogrp
  · ftactic =>
      have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
      have hGgLenLe1 : ggCs.length ≤ 1 := by
        have hM := Nat.mod_eq_of_lt (a := ggCs.length) (b := 2 ^ 64) (by omega)
        have : (1 : BitVec 64).toNat = 1 := rfl; omega
      obtain ⟨_, _, hPpIn3, hPpNorm3, _, hLdPpLen3, _, _⟩ := vk_st_poly1BufAt_ro
        (fperm% hm3Hide.val : (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) m3)
      obtain ⟨hOutCapLe, oldOLen, oPad, _, hLdOCap, hmOOpen⟩ := vk_st_buf_slot_open
        (fperm% hm3Hide.val : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m3)
      have hmOOpenHide : VkAlgHide _ := ⟨hmOOpen⟩; clear hmOOpen
      apply vkAlg_wp_load64 hLdPpLen3
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdOCap
    fsteps_nogrp
    · ftactic =>
        have sP := vkAlgPoly1BufAt_to_slot_sep (fperm% hm3Hide.val :
          (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) m3)
        have sG := vkAlgPoly1BufAt_to_slot_sep (fperm% sP :
          (VkAlgPoly1BufAt (polysPtr + 224#64) _ _ _ _ ⋆ _) m3)
        exact hQ 5#64 st3 m3 vkAlg_statusOk_5 hWf3 hExt03 (fun h => absurd h (by decide))
          (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sf_close_3slots (fperm% sG)))))
    ftactic =>
      have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
      have hPpLeOut : ppCs.length ≤ outCap := by
        have hM1 := Nat.mod_eq_of_lt (a := ppCs.length) (b := 2 ^ 64) (by omega)
        have hM2 := Nat.mod_eq_of_lt (a := outCap) (b := 2 ^ 64) (by omega); omega
      clear hm3Hide
      floop_inv
        (inv := fun (i, ()) ml => i.toNat ≤ ppCs.length ∧
          ∃ done : List VkAlgNumModel, done.length = i.toNat ∧
            (∀ k (hk : k < done.length) (hp : k < ppCs.length),
              (done[k]'hk).len = (ppCs[k]'hp).len) ∧
            done.map (vkAlgNumVal st3.limbs) = (ppCs.take i.toNat).map (vkAlgNumVal st3.limbs) ∧
            (∀ n ∈ done, VkAlgNumInArena st3 n) ∧
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st3 12 ⋆
             array64 outPtr [outCPtr, oldOLen, BitVec.ofNat 64 outCap, oPad] ⋆
             VkAlgNumArrayAt outCPtr done ⋆
             VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
               (4 * (outCap - done.length)) ⋆
             VkAlgPoly1BufAt (polysPtr + 160#64) (numsPtr + 5280#64) 33 st3 ppCs ⋆
             VkAlgPoly1BufSlot (polysPtr + 192#64) (numsPtr + 6336#64) 33 ⋆
             VkAlgPoly1BufAt (polysPtr + 224#64) (numsPtr + 7392#64) 33 st3 ggCs ⋆
             VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ Eq mR) ml)
        (μ := fun (i, ()) => ppCs.length - i.toNat)
      · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h _ => by simp at h, rfl,
          fun _ h => by simp at h, fperm% (vk_st_nil_buf outCPtr outCap (fperm% hmOOpenHide.val))⟩
      rename_i ml ihC hILe done hDoneLen hDoneLens hDoneVal hDoneIn hmL
      have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
      obtain ⟨_, _, _, _, hLdPpCL, hLdPpLenL, _, _⟩ := vk_st_poly1BufAt_ro
        (fperm% hmLHide.val : (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) ml)
      apply vkAlg_wp_load64 hLdPpLenL
    fsteps_nogrp
    · ftactic =>
        have hILt : i.toNat < ppCs.length := by
          have hM := Nat.mod_eq_of_lt (a := ppCs.length) (b := 2 ^ 64) (by omega); omega
        have hI1 : (i + 1).toNat = i.toNat + 1 := by
          change (i + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := i) (by omega)
        have hLdOC : loadVal ml i64 outPtr = some outCPtr := by
          simpa using loadVal_array64 (i := 0) (by simp)
            (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
        apply vkAlg_wp_load64 hLdOC
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPpCL
      fsteps_nogrp; ftactic =>
        have hSp := vk_st_split_slot (cap := outCap) (by omega)
          (fperm% hmLHide.val : (VkAlgWordSlots _ (4 * (outCap - done.length)) ⋆ _) ml)
        rw [vkAlg_bv64_mul32, ← hDoneLen]
        apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
        refine ⟨ppCs[i.toNat]'hILt, _, fperm% hSp, fun mF hmF => by
          rw [vkAlg_bv64_mul32]
          exact (vk_st_poly1BufAt_ro (fperm% hmF :
            (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) mF)).2.2.2.2.2.2.1 i.toNat hILt, ?_⟩
        intro m2 hm2
      fsteps_nogrp
      · ftactic => rw [hI1]; omega
      · ftactic =>
        have hSnoc := vkAlgNumArrayAt_snoc (xs := done) (x := { ppCs[i.toNat]'hILt with pad := 0 })
          (fperm% hm2 : (VkAlgNumArrayAt outCPtr done ⋆
            VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * done.length)) _ ⋆ _) m2)
        exact ⟨by rw [hI1]; omega, done ++ [{ ppCs[i.toNat]'hILt with pad := 0 }],
          by rw [hI1]; simp [hDoneLen], vk_st_snoc_lens hDoneLen hILt rfl hDoneLens,
          vk_st_copy_val_snoc hILt hI1 hDoneVal, vk_st_snoc_in_arena hDoneIn
            (vkAlgNumInArena_zeroPad (hPpIn3 (ppCs[i.toNat]'hILt) (List.getElem_mem hILt))),
          by rw [List.length_append, List.length_singleton]; exact fperm% hSnoc⟩
    ftactic =>
      have hDoneFull : done.length = ppCs.length := by
        have hM := Nat.mod_eq_of_lt (a := ppCs.length) (b := 2 ^ 64) (by omega); omega
      have hDoneEq : done.map (vkAlgNumVal st3.limbs) = ppCs.map (vkAlgNumVal st3.limbs) := by
        rw [hDoneVal, List.take_of_length_le (by omega)]
      obtain ⟨okOLen, hmOPack⟩ := vk_st_store_len_pack hOutCapLe (by omega) hDoneIn
        (fun hp => by
          rw [hDoneLens (done.length - 1) (by omega) (by omega)]
          have hN := hPpNorm3 (by omega); simpa [hDoneFull] using hN)
        (fperm% hmLHide.val)
      have sP := vkAlgPoly1BufAt_to_slot_sep (fperm% hmOPack :
        (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) _)
      have sG := vkAlgPoly1BufAt_to_slot_sep (fperm% sP :
        (VkAlgPoly1BufAt (polysPtr + 224#64) _ _ _ _ ⋆ _) _)
      have hmFin := vkAlg_sep_eq_to_pred hRm (fperm% (vk_sf_close_3slots (fperm% sG)))
      have hmFinHide : VkAlgHide _ := ⟨hmFin⟩; clear hmOPack sP sG hmFin hmLHide
      apply vkAlg_wp_load64 hLdPpLenL
    fsteps_nogrp; ftactic =>
      rw [← hDoneFull]; apply vkAlg_wp_store64 okOLen
      exact hQ 1#64 st3 _ vkAlg_statusOk_1 hWf3 hExt03
        (fun _ => ⟨done, by
          rw [hDoneEq]
          exact vkAlg_squarefree_of_gcd_len_le_one hPpVal3 hPpNe hGgGcd3
            (vk_st_norm_of_buf hGgIn3 hGgNorm3) (by simp [hGgLenLe1]),
          fperm% hmFinHide.val⟩) (fun h => absurd rfl h)
  ftactic =>
    have hSpN := vkAlgWordSlots_split_sep (n := 4 * 165) (4 * 33) (by decide)
      (fperm% hm3Hide.val : (VkAlgWordSlots numsPtr (4 * 165) ⋆ _) m3)
    obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
      (fperm% hSpN : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st3 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33)) ⋆
        (VkAlgPoly1BufAt (polysPtr + 160#64) (numsPtr + 5280#64) 33 st3 ppCs ⋆
         VkAlgPoly1BufAt (polysPtr + 224#64) (numsPtr + 7392#64) 33 st3 ggCs ⋆
         VkAlgPoly1BufSlot (polysPtr + 192#64) (numsPtr + 6336#64) 33 ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 33))) (4 * 165 - 4 * 33) ⋆
         VkAlgWordSlots polysPtr (4 * 5) ⋆ Eq mR)) m3)
    obtain ⟨_, _, hPpIn3, _, _, _, _, padP, _, hPpRo⟩ := vk_st_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) mRest)
    obtain ⟨_, _, hGgIn3, _, _, _, _, padG, _, hGgRo⟩ := vk_st_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt (polysPtr + 224#64) _ _ _ _ ⋆ _) mRest)
    have hSRoRest := vkAlgScratchHdrRoAt_lift (fperm% hRest : (_ ⋆ Eq mR) mRest) hSRoR
    apply wp_call_of_spec; apply hDivEx; dsimp only [vals, Arg.val, brepVkAlgPoly1DivExactSpec]
    refine ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap,
      rCap, outCap, st3, ⟨ppCs, 33, padP⟩, ⟨ggCs, 33, padG⟩, Eq mRest, hPpIn3, hGgIn3,
      fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by subst hmF; exact ⟨hPpRo, hGgRo, hSRoRest⟩, ?_⟩
    intro rc4 st4 m4 hRc4 hWf4 hExt4 h4Ok h4Err
    have hPackRest : ∀ {P : Mem 64 → Prop},
        (P ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mRest) m4 →
        (P ⋆ VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m4 := by
      intro P hmP
      have h1 := vkAlg_sep_eq_to_pred hRest (fperm% hmP : (_ ⋆ Eq mRest) m4)
      have hJn := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 165) (4 * 33) (by decide)
        (fperm% h1)
      have sP := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hJn : (VkAlgPoly1BufAt (polysPtr + 160#64) _ _ _ _ ⋆ _) m4)
      have sG := vkAlgPoly1BufAt_to_slot_sep
        (fperm% sP : (VkAlgPoly1BufAt (polysPtr + 224#64) _ _ _ _ ⋆ _) m4)
      exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sf_close_3slots (fperm% sG))))
    exact hQ rc4 st4 m4 hRc4 hWf4 (vkAlgArenaExtends_trans hExt03 hExt4)
      (fun h1 => by
        obtain ⟨outCs, _, _, hDivEq, hm4⟩ := h4Ok h1
        obtain ⟨_, _, hOutIn, hOutNorm, _, _, _, _⟩ := vk_st_poly1BufAt_ro
          (fperm% hm4 : (VkAlgPoly1BufAt outPtr outCPtr outCap st4 outCs ⋆ _) m4)
        exact ⟨outCs, vkAlg_squarefree_of_gcd_div hPpVal3 hPpNe hGgGcd3
          (vk_st_mul_comm_eq hDivEq) (vk_st_norm_of_buf hOutIn hOutNorm),
          fperm% (hPackRest (fperm% hm4))⟩)
      (fun hne => fperm% (hPackRest (fperm% (h4Err hne))))

#assert_std3 brep_vkalg_poly1_gcd_prs_wp
#assert_std3 brep_vkalg_poly1_squarefree_wp

end LeanQbe.T.Examples.BRep.Proofs
