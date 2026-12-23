/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCycloMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRealHelpers
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Layer 4 Exact Cyclotomic `Q(cos 2pi/n)` Minimal Polynomial & Polar Frame WPs
  (`BRep/Proofs/VKernelAlgCycloWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_build_cyclo_raw_wp` (fn 24a)
2. `brep_vkalg_bisect_sqrt_bound_wp` (fn 24b)
3. `brep_vkalg_cyclo_bracket_frame_wp` (fn 24c)
4. `brep_vkalg_cyclotomic_cos_minpoly_wp` (fn 24)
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

/-! ## 1. Private Stack, Buffer, & Arena Helpers -/

private theorem vk_cyc_stack8_enter0 {p : BitVec 64} {bs : List UInt8} {P : Mem 64 → Prop}
    {m m_all : Mem 64} (hlen : bs.length = 8)
    (hm : P m) (hall : (Eq m ⋆ bytes p bs) m_all) :
    storeOk m_all i64 p ∧ (cell64 p 0#64 ⋆ P) (storeMem m_all i64 p 0#64) := by
  obtain ⟨_, m2, hu, hdj, rfl, hbs⟩ := sep_iff.mp hall
  obtain ⟨xs, hxsLen, hArr⟩ := region_to_array64 1 (by decide) ⟨bs, hlen, hbs.symm⟩
  match xs, hxsLen with
  | [v0], _ =>
    rw [array64_cons, array64_nil, sep_emp] at hArr
    have h1 : (cell64 p v0 ⋆ P) m_all := fperm% (sep_iff.mpr ⟨m, m2, hu, hdj, hm, hArr⟩)
    exact store_cell64 0#64 h1

private theorem vk_cyc_stack8_exit {p v : BitVec 64} {P Q : Mem 64 → Prop}
    {m_out : Mem 64} (hm : (cell64 p v ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  have hm' : (P ⋆ cell64 p v) m_out := by fperm hm
  obtain ⟨m1, m2, hu, hdj, hP, hc⟩ := sep_iff.mp hm'
  have hreg : region p 8 m2 :=
    array64_to_region (xs := [v]) (by simp)
      (by rw [array64_cons, array64_nil, sep_emp]; exact hc)
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, hreg⟩, hQ m1 hP⟩

private theorem vk_cyc_prefix12_to_limbs {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆ R) m := by
  unfold VkAlgArenaPrefixAt at hm; exact fperm% hm

private theorem vk_cyc_limbs_to_prefix12 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m := by
  unfold VkAlgArenaPrefixAt; exact fperm% hm

private theorem vk_cyc_fit_of_bv_ge {st : VkAlgArenaState} {need : Nat} (hWf : st.Wf)
    (hGe : need ≤ (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat) :
    need ≤ st.cap - st.len := by
  have h1 := hWf.1; have h2 := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  rw [BitVec.toNat_sub, vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega),
    show 2 ^ 64 - st.len + st.cap = (st.cap - st.len) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hGe
  exact hGe

private theorem vk_cyc_numInArena_zero {st : VkAlgArenaState} {off : Nat}
    (hWf : st.Wf) (hOff : off ≤ st.len) :
    VkAlgNumInArena st ⟨off, 0, 0, 0⟩ := by
  have h1 := hWf.1; have h3 := hWf.2.2.1
  exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
    fun _ => rfl, fun k hk => by dsimp at hk; omega, fun h => by dsimp at h; omega⟩

private theorem vk_cyc_add0_eq {a b : Int} :
    (if (0 : BitVec 64).toNat % 2 = 1 then a - b else a + b) = a + b := by
  split
  · rename_i h; exact absurd h (by decide)
  · rfl

private theorem vk_cyc_rat_double_den {st st' : VkAlgArenaState} {d d2 : VkAlgNumModel}
    (hDIn : VkAlgNumInArena st d) (hDPos : 0 < d.len) (hDNeg : d.neg = 0)
    (hD2In : VkAlgNumInArena st' d2)
    (hVal : vkAlgNumVal st'.limbs d2 =
      if (0 : BitVec 64).toNat % 2 = 1 then vkAlgNumVal st.limbs d - vkAlgNumVal st.limbs d
      else vkAlgNumVal st.limbs d + vkAlgNumVal st.limbs d) :
    0 < d2.len ∧ d2.neg = 0 := by
  rw [vk_cyc_add0_eq] at hVal
  have hPos : 0 < vkAlgNumVal st.limbs d := (vkAlgNumVal_gt_zero_iff hDIn.2).mpr ⟨hDPos, hDNeg⟩
  exact (vkAlgNumVal_gt_zero_iff hD2In.2).mp (by omega)

private theorem vk_cyc_numBuf_to_words {p : BitVec 64} {xs : List VkAlgNumModel} {cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hle : xs.length ≤ cap)
    (hm : (VkAlgNumArrayAt p xs ⋆
           VkAlgWordSlots (p + BitVec.ofNat 64 (32 * xs.length)) (4 * (cap - xs.length)) ⋆ F) m) :
    (VkAlgWordSlots p (4 * cap) ⋆ F) m := by
  have h1 := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt p xs ⋆ _) m)
  have h2 : (VkAlgWordSlots p (4 * xs.length) ⋆
      VkAlgWordSlots (p + BitVec.ofNat 64 (8 * (4 * xs.length))) (4 * cap - 4 * xs.length) ⋆
      F) m := by
    rw [show 8 * (4 * xs.length) = 32 * xs.length by omega,
      show 4 * cap - 4 * xs.length = 4 * (cap - xs.length) by omega]
    exact fperm% h1
  exact vkAlgWordSlots_join_sep (n := 4 * cap) (4 * xs.length) (by omega) h2

private theorem vk_cyc_words_to_nilBuf {p : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots p (4 * cap) ⋆ F) m) :
    (VkAlgNumArrayAt p [] ⋆
     VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 0)) (4 * (cap - 0)) ⋆ F) m := by
  rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero, emp_sep]
  exact hm

private theorem vk_cyc_buf_carve_next {p : BitVec 64} {k cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hk : k < cap)
    (hm : (VkAlgWordSlots (p + BitVec.ofNat 64 (32 * k)) (4 * (cap - k)) ⋆ F) m) :
    (VkAlgNumSlot (p + BitVec.ofNat 64 (32 * k)) ⋆
     VkAlgWordSlots (p + BitVec.ofNat 64 (32 * (k + 1))) (4 * (cap - (k + 1))) ⋆ F) m := by
  have hSp := vkAlgWordSlots_split_sep (n := 4 * (cap - k)) 4 (by omega) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * k + 8 * 4 = 32 * (k + 1) by omega,
    show 4 * (cap - k) - 4 = 4 * (cap - (k + 1)) by omega] at hSp
  exact hSp

private theorem vk_cyc_numSlot_store_keep {p : BitVec 64} (n : VkAlgNumModel)
    (hoff : n.off < 2 ^ 64) (hlen : n.len < 2 ^ 64)
    (hneg : n.neg < 2 ^ 64) (hpad : n.pad < 2 ^ 64)
    {P F : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgNumSlot p ⋆ (P ⋆ F)) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 n.off)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 n.len)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 n.neg)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 n.pad)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (∃ Q1, (P ⋆ Q1) m1) ∧ (∃ Q2, (P ⋆ Q2) m2) ∧ (∃ Q3, (P ⋆ Q3) m3) ∧
    (VkAlgNumAt p n ⋆ P ⋆ F) m4 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hws, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [vkAlg_array64_four_eq] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) ⋆ (P ⋆ F)) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofNat 64 n.off) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofNat 64 n.len)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofNat 64 n.neg)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofNat 64 n.pad)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ⟨_, fperm% m1⟩, ⟨_, fperm% m2⟩, ⟨_, fperm% m3⟩, ?_⟩
    have hmA : (array64 p (vkAlgNumWords n) ⋆ (P ⋆ F))
        (storeMem (storeMem (storeMem (storeMem m i64 p (BitVec.ofNat 64 n.off))
          i64 (p + 8#64) (BitVec.ofNat 64 n.len))
          i64 (p + 16#64) (BitVec.ofNat 64 n.neg))
          i64 (p + 24#64) (BitVec.ofNat 64 n.pad)) := by
      unfold vkAlgNumWords; rw [vkAlg_array64_four_eq]; exact fperm% m4
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hmA
    exact fperm% (sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hoff, hlen, hneg, hpad, hA'⟩, hB'⟩ :
      (VkAlgNumAt p n ⋆ (P ⋆ F)) _)

private theorem vk_cyc_hdr_init2_steps {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgWordSlots hdrPtr 4 ⋆ R) m) :
    ∃ (oldLen oldPad : BitVec 64),
      let m1 := storeMem m i64 hdrPtr bufPtr
      let m2 := storeMem m1 i64 (hdrPtr + 16#64) (BitVec.ofNat 64 cap)
      storeOk m i64 hdrPtr ∧ storeOk m1 i64 (hdrPtr + 16#64) ∧
      (array64 hdrPtr [bufPtr, oldLen, BitVec.ofNat 64 cap, oldPad] ⋆ R) m2 := by
  obtain ⟨mL, mR, hu, hdj, ⟨ws, hLen, hArr⟩, hR⟩ := sep_iff.mp hm
  match ws, hLen with
  | [w0, w1, w2, w3], _ =>
    have hm0 : (array64 hdrPtr [w0, w1, w2, w3] ⋆ R) m := sep_iff.mpr ⟨mL, mR, hu, hdj, hArr, hR⟩
    obtain ⟨o0, hm1⟩ := store_array64 bufPtr (i := 0) (by simp) hm0
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at o0 hm1
    obtain ⟨o2, hm2⟩ := store_array64 (BitVec.ofNat 64 cap) (i := 2) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm2
    exact ⟨w1, w3, o0, o2, hm2⟩

private theorem vk_cyc_hdr_to_words {hdrPtr w0 w1 w2 w3 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 hdrPtr [w0, w1, w2, w3] ⋆ R) m) :
    (VkAlgWordSlots hdrPtr 4 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hA, hR⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨[w0, w1, w2, w3], rfl, hA⟩, hR⟩

private theorem vk_cyc_poly1BufSlot_open {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m) :
    outCap ≤ vkAlgMaxPoly1Len ∧
    ∃ len pad : BitVec 64,
      (array64 outPtr [outCPtr, len, BitVec.ofNat 64 outCap, pad] ⋆
       VkAlgWordSlots outCPtr (4 * outCap) ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, ⟨hCap, len, pad, hB⟩, hR⟩ := sep_iff.mp hm
  exact ⟨hCap, len, pad, fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hB, hR⟩)⟩

private theorem vk_cyc_poly1BufSlot_close {outPtr outCPtr len pad : BitVec 64} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hCap : outCap ≤ vkAlgMaxPoly1Len)
    (hm : (array64 outPtr [outCPtr, len, BitVec.ofNat 64 outCap, pad] ⋆
           VkAlgWordSlots outCPtr (4 * outCap) ⋆ R) m) :
    (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, hB, hR⟩ := sep_iff.mp
    (fperm% hm : ((array64 outPtr _ ⋆ VkAlgWordSlots outCPtr (4 * outCap)) ⋆ R) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hdj, ⟨hCap, len, pad, hB⟩, hR⟩

private theorem vk_cyc_poly1BufAt_close {outPtr outCPtr pad : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLenLe : cs.length ≤ outCap) (hCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hIn : ∀ n ∈ cs, VkAlgNumInArena st n)
    (hTop : ∀ h : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len)
    (hm : (array64 outPtr [outCPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 outCap, pad] ⋆
           VkAlgNumArrayAt outCPtr cs ⋆
           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * cs.length))
             (4 * (outCap - cs.length)) ⋆ R) m) :
    (VkAlgPoly1BufAt outPtr outCPtr outCap st cs ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, hB, hR⟩ := sep_iff.mp
    (fperm% hm : ((array64 outPtr _ ⋆ VkAlgNumArrayAt outCPtr cs ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * cs.length))
        (4 * (outCap - cs.length))) ⋆ R) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hdj, ⟨hLenLe, hCapLe, hIn, hTop, pad, hB⟩, hR⟩

private theorem vk_cyc_ratAt_split {p : BitVec 64} {q : VkAlgRatModel} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgRatAt p q ⋆ F) m) :
    (VkAlgNumAt p q.num ⋆ VkAlgNumAt (p + 32#64) q.den ⋆ F) m := by
  unfold VkAlgRatAt at hm; exact fperm% hm

private theorem vk_cyc_ratAt_join {p : BitVec 64} {n d : VkAlgNumModel} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgNumAt p n ⋆ VkAlgNumAt (p + 32#64) d ⋆ F) m) :
    (VkAlgRatAt p ⟨n, d⟩ ⋆ F) m := by
  unfold VkAlgRatAt; exact fperm% hm

private theorem vk_cyc_arr_inArena_snoc {st : VkAlgArenaState} {xs : List VkAlgNumModel}
    {x : VkAlgNumModel} (hXs : ∀ n ∈ xs, VkAlgNumInArena st n) (hX : VkAlgNumInArena st x) :
    ∀ n ∈ xs ++ [x], VkAlgNumInArena st n := by
  intro n hn; simp only [List.mem_append, List.mem_singleton] at hn
  rcases hn with hn | rfl; exact hXs n hn; exact hX

private theorem vk_cyc_arr_inArena_set {st : VkAlgArenaState} {xs : List VkAlgNumModel}
    {i : Nat} {x : VkAlgNumModel} (hi : i < xs.length)
    (hXs : ∀ n ∈ xs, VkAlgNumInArena st n) (hX : VkAlgNumInArena st x) :
    ∀ n ∈ xs.set i x, VkAlgNumInArena st n := by
  intro n hn; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
  by_cases hji : j = i
  · subst hji; rw [List.getElem_set_self]; exact hX
  · rw [List.getElem_set_ne (Ne.symm hji)]
    exact hXs _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj))

/-! ## 2. Function 24a: `brep_vkalg_build_cyclo_raw_wp` -/

private theorem vk_cyc_raw_scr_open {numsPtr polysPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ F) m) :
    (VkAlgWordSlots (numsPtr + 88096#64) 132 ⋆ VkAlgWordSlots (numsPtr + 89152#64) 132 ⋆
     VkAlgWordSlots (numsPtr + 90208#64) 132 ⋆ VkAlgWordSlots (polysPtr + 768#64) 4 ⋆
     VkAlgWordSlots (polysPtr + 800#64) 4 ⋆ VkAlgWordSlots (polysPtr + 832#64) 4 ⋆ F) m := by
  have hn1 := vkAlgWordSlots_split_sep (n := 4 * 99) 132 (by decide)
    (fperm% hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 2753 + 8 * 132 = 89152 by decide,
    show 4 * 99 - 132 = 264 by decide] at hn1
  have hn2 := vkAlgWordSlots_split_sep (base := numsPtr + 89152#64) (n := 264) 132 (by decide)
    (fperm% hn1 : (VkAlgWordSlots (numsPtr + 89152#64) 264 ⋆ _) m)
  rw [show numsPtr + 89152#64 + BitVec.ofNat 64 (8 * 132) = numsPtr + 90208#64 by
    rw [BitVec.add_assoc]; rfl, show 264 - 132 = 132 by decide] at hn2
  have hp1 := vkAlgWordSlots_split_sep (n := 4 * 3) 4 (by decide)
    (fperm% hn2 : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 24 + 8 * 4 = 800 by decide,
    show 4 * 3 - 4 = 8 by decide] at hp1
  have hp2 := vkAlgWordSlots_split_sep (base := polysPtr + 800#64) (n := 8) 4 (by decide)
    (fperm% hp1 : (VkAlgWordSlots (polysPtr + 800#64) 8 ⋆ _) m)
  rw [show polysPtr + 800#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 832#64 by
    rw [BitVec.add_assoc]; rfl, show 8 - 4 = 4 by decide] at hp2
  exact fperm% hp2

private theorem vk_cyc_raw_scr_close {numsPtr polysPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (numsPtr + 88096#64) 132 ⋆ VkAlgWordSlots (numsPtr + 89152#64) 132 ⋆
           VkAlgWordSlots (numsPtr + 90208#64) 132 ⋆ VkAlgWordSlots (polysPtr + 768#64) 4 ⋆
           VkAlgWordSlots (polysPtr + 800#64) 4 ⋆ VkAlgWordSlots (polysPtr + 832#64) 4 ⋆ F) m) :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ F) m := by
  have jn2 := vkAlgWordSlots_join_sep (base := numsPtr + 89152#64) (n := 264) 132 (by decide)
    (by rw [show numsPtr + 89152#64 + BitVec.ofNat 64 (8 * 132) = numsPtr + 90208#64 by
          rw [BitVec.add_assoc]; rfl, show 264 - 132 = 132 by decide]; exact fperm% hm)
  have jn1 := vkAlgWordSlots_join_sep (base := numsPtr + 88096#64) (n := 396) 132 (by decide)
    (by rw [show numsPtr + 88096#64 + BitVec.ofNat 64 (8 * 132) = numsPtr + 89152#64 by
          rw [BitVec.add_assoc]; rfl, show 396 - 132 = 264 by decide]; exact fperm% jn2)
  have jp2 := vkAlgWordSlots_join_sep (base := polysPtr + 800#64) (n := 8) 4 (by decide)
    (by rw [show polysPtr + 800#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 832#64 by
          rw [BitVec.add_assoc]; rfl, show 8 - 4 = 4 by decide]; exact fperm% jn1)
  have jp1 := vkAlgWordSlots_join_sep (base := polysPtr + 768#64) (n := 12) 4 (by decide)
    (by rw [show polysPtr + 768#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 800#64 by
          rw [BitVec.add_assoc]; rfl, show 12 - 4 = 8 by decide]; exact fperm% jp2)
  exact fperm% jp1

private theorem vk_raw_close_3hdrs {numsPtr polysPtr : BitVec 64}
    {lp lc ln pp pc pn : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 (polysPtr + 768#64) [numsPtr + 88096#64, lp, 33#64, pp] ⋆
           array64 (polysPtr + 800#64) [numsPtr + 89152#64, lc, 33#64, pc] ⋆
           array64 (polysPtr + 832#64) [numsPtr + 90208#64, ln, 33#64, pn] ⋆
           VkAlgWordSlots (numsPtr + 88096#64) 132 ⋆ VkAlgWordSlots (numsPtr + 89152#64) 132 ⋆
           VkAlgWordSlots (numsPtr + 90208#64) 132 ⋆ F) m) :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ F) m := by
  have w1 := vk_cyc_hdr_to_words (fperm% hm : (array64 (polysPtr + 768#64) _ ⋆ _) m)
  have w2 := vk_cyc_hdr_to_words (fperm% w1 : (array64 (polysPtr + 800#64) _ ⋆ _) m)
  have w3 := vk_cyc_hdr_to_words (fperm% w2 : (array64 (polysPtr + 832#64) _ ⋆ _) m)
  exact vk_cyc_raw_scr_close (fperm% w3)

private theorem vk_raw_target_even {dBv : BitVec 64} (h3 : 3 ≤ dBv.toNat) (h32 : dBv.toNat ≤ 32)
    (hEv : dBv &&& 1#64 = 0#64) :
    1 ≤ ((dBv >>> 1#64) - 1#64).toNat ∧ ((dBv >>> 1#64) - 1#64).toNat ≤ 15 ∧
    ((dBv >>> 1#64) - 1#64).toNat =
      if dBv.toNat % 2 = 0 then dBv.toNat / 2 - 1 else dBv.toNat / 2 := by
  have hMod : dBv.toNat % 2 = 0 := by
    have h := congrArg BitVec.toNat hEv; rw [BitVec.toNat_and] at h
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1, Nat.and_one_is_mod] at h; exact h
  have hSh : (dBv >>> 1#64).toNat = dBv.toNat / 2 := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hSub := vkAlg_bv64_sub1_toNat (x := dBv >>> 1#64) (by omega)
  simp only [hMod, ↓reduceIte]; omega

private theorem vk_raw_target_odd {dBv : BitVec 64} (h3 : 3 ≤ dBv.toNat) (h32 : dBv.toNat ≤ 32)
    (hOd : dBv &&& 1#64 ≠ 0#64) :
    1 ≤ (dBv >>> 1#64).toNat ∧ (dBv >>> 1#64).toNat ≤ 15 ∧
    (dBv >>> 1#64).toNat = if dBv.toNat % 2 = 0 then dBv.toNat / 2 - 1 else dBv.toNat / 2 := by
  have hMod : dBv.toNat % 2 = 1 := by
    by_cases h0 : dBv.toNat % 2 = 0
    · exfalso; apply hOd; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod, h0]
      rfl
    · omega
  have hSh : (dBv >>> 1#64).toNat = dBv.toNat / 2 := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  simp only [hMod, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega

private theorem vk_raw_even_mod {dBv : BitVec 64} (hEv : dBv &&& 1#64 = 0#64) :
    dBv.toNat % 2 = 0 := by
  have h := congrArg BitVec.toNat hEv; rw [BitVec.toNat_and] at h
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1, Nat.and_one_is_mod] at h; exact h

private theorem vk_raw_odd_mod {dBv : BitVec 64} (hOd : dBv &&& 1#64 ≠ 0#64) :
    dBv.toNat % 2 = 1 := by
  by_cases h0 : dBv.toNat % 2 = 0
  · exfalso; apply hOd; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod, h0]
    rfl
  · omega

private theorem vk_raw_addsub_eq {a b c : List Int} {flip : Bool}
    (hbLt : b.length < a.length) (hcLen : c.length = a.length)
    (hAt : ∀ j (hj : j < a.length),
      c[j]'(by omega) = if hj' : j < b.length then
        (if flip then a[j]'hj - b[j]'hj' else a[j]'hj + b[j]'hj')
      else a[j]'hj) :
    c = if flip then vkAlgPoly1Sub a b else vkAlgPoly1Add a b := by
  have hNil : ∀ xs : List Int, vkAlgPoly1Add xs [] = xs ∧ vkAlgPoly1Sub xs [] = xs := fun xs => by
    cases xs <;> exact ⟨rfl, rfl⟩
  have hAux : ∀ (a b c : List Int) (_hbl : b.length ≤ a.length) (hcl : c.length = a.length),
      (∀ j (hj : j < a.length), c[j]'(by omega) = if hj' : j < b.length then
        (if flip then a[j]'hj - b[j]'hj' else a[j]'hj + b[j]'hj') else a[j]'hj) →
      c = if flip then vkAlgPoly1Sub a b else vkAlgPoly1Add a b := by
    intro a; induction a with
    | nil =>
      intro b c hbl hcl _; cases b with
      | nil => cases c with | nil => cases flip <;> rfl | cons _ _ => simp at hcl
      | cons _ _ => simp at hbl
    | cons x xs ih =>
      intro b c hbl hcl hat
      cases c with
      | nil => simp at hcl
      | cons z zs =>
        cases b with
        | nil =>
          have h0 := hat 0 (by simp); simp at h0
          have hRest := ih [] zs (by simp) (by simp at hcl; omega) (fun j hj => by
            have h1 := hat (j + 1) (by simp; omega)
            simpa only [List.getElem_cons_succ, List.length_nil, Nat.not_lt_zero,
              dite_false] using h1)
          cases flip <;>
            simp [vkAlgPoly1Sub, vkAlgPoly1Add, h0, (hNil xs).1, (hNil xs).2] at hRest ⊢ <;>
            exact hRest
        | cons y ys =>
          have h0 := hat 0 (by simp); simp at h0
          have hRest := ih ys zs (by simp at hbl; omega) (by simp at hcl; omega) (fun j hj => by
            have h1 := hat (j + 1) (by simp; omega)
            simpa only [List.getElem_cons_succ, List.length_cons,
              Nat.add_lt_add_iff_right] using h1)
          cases flip <;> simp [vkAlgPoly1Sub, vkAlgPoly1Add, h0] at hRest ⊢ <;> exact hRest
  exact hAux a b c (by omega) hcLen hAt

private theorem vk_raw_cheb_finish {d t : Nat} {sp sc : List Int} (hd3 : 3 ≤ d)
    (ht : t = if d % 2 = 0 then d / 2 - 1 else d / 2)
    (hPair : (sp, sc) = vkAlgChebSPair (t - 1)) (ht1 : 1 ≤ t) :
    (d % 2 = 0 → sc = vkAlgCycloRawPoly d) ∧
    (d % 2 = 1 → vkAlgPoly1Add sc sp = vkAlgCycloRawPoly d) := by
  have hS : sc = vkAlgChebS t ∧ sp = vkAlgChebS (t - 1) := by
    have hSp : sp = (vkAlgChebSPair (t - 1)).1 := congrArg Prod.fst hPair
    have hSc : sc = (vkAlgChebSPair (t - 1)).2 := congrArg Prod.snd hPair
    have hNext : (vkAlgChebSPair t).1 = (vkAlgChebSPair (t - 1)).2 := by
      rw [show t = (t - 1) + 1 by omega]; rfl
    exact ⟨hSc.trans hNext.symm, hSp⟩
  refine ⟨fun hEv => ?_, fun hOd => ?_⟩
  · unfold vkAlgCycloRawPoly
    rw [ite_eq_right (by omega), ite_eq_left hEv, hS.1, ht, ite_eq_left hEv]
  · unfold vkAlgCycloRawPoly
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hS.1, hS.2, ht, ite_eq_right (by omega)]

private theorem vk_raw_zero_val {limbs : List Nat} {off : Nat} :
    vkAlgNumVal limbs ⟨off, 0, 0, 0⟩ = 0 := by
  unfold vkAlgNumVal vkAlgNumSlice; simp [vkAlgLimbsVal]

private theorem vk_raw_one_val {st : VkAlgArenaState} (hLen : st.len < st.limbs.length) :
    vkAlgNumVal (st.limbs.set st.len 1) ⟨st.len, 1, 0, 0⟩ = 1 := by
  unfold vkAlgNumVal vkAlgNumSlice
  simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
  have hSl : List.take 1 (List.drop st.len (st.limbs.set st.len 1)) = [1] := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2; have hi : i = 0 := by simp at h2; omega
    subst hi; simp [List.getElem_drop, List.getElem_set_self]
  rw [hSl]; rfl

private theorem vk_cyc_num_to_arr1 {p : BitVec 64} {x : VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgNumAt p x ⋆ R) m) :
    (VkAlgNumArrayAt p [x] ⋆ R) m := by
  have h := vkAlgNumArrayAt_snoc (xs := []) (x := x)
    (by simp only [vkAlgNumArrayAt_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero, emp_sep]
        exact hm)
  simpa using h

private abbrev VkCycRawHeap (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr : BitVec 64)
    (outCap : Nat) (oldOutLen outPad pp0 pc0 pn0 oln : BitVec 64) (st : VkAlgArenaState)
    (sp sc : List VkAlgNumModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆
  VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
  VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
  array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
  VkAlgWordSlots outCPtr (4 * outCap) ⋆
  array64 (polysPtr + 768#64) [numsPtr + 88096#64, BitVec.ofNat 64 sp.length, 33#64, pp0] ⋆
  VkAlgNumArrayAt (numsPtr + 88096#64) sp ⋆
  VkAlgWordSlots (numsPtr + 88096#64 + BitVec.ofNat 64 (32 * sp.length))
    (4 * (33 - sp.length)) ⋆
  array64 (polysPtr + 800#64) [numsPtr + 89152#64, BitVec.ofNat 64 sc.length, 33#64, pc0] ⋆
  VkAlgNumArrayAt (numsPtr + 89152#64) sc ⋆
  VkAlgWordSlots (numsPtr + 89152#64 + BitVec.ofNat 64 (32 * sc.length))
    (4 * (33 - sc.length)) ⋆
  array64 (polysPtr + 832#64) [numsPtr + 90208#64, oln, 33#64, pn0] ⋆
  VkAlgWordSlots (numsPtr + 90208#64) 132 ⋆ Eq mR

private theorem vk_cyc_shift_loop_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {srcHdrPtr srcBufPtr dstHdrPtr dstBufPtr : BitVec 64} {srcCap dstCap : Nat}
    {st : VkAlgArenaState} {srcCs : List VkAlgNumModel} {zeroN : VkAlgNumModel}
    {srcPad dstLenOld dstPad : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kNext : Expr Val Cont [i64]} {hc : _}
    (hSrcPos : 0 < srcCs.length) (hFit : srcCs.length + 1 ≤ dstCap) (hCap : dstCap ≤ 33)
    (hSrcIn : ∀ n ∈ srcCs, VkAlgNumInArena st n)
    (hSrcTop : ∀ _h : 0 < srcCs.length, 0 < (srcCs[srcCs.length - 1]'(by omega)).len)
    (hZIn : VkAlgNumInArena st zeroN)
    (hm : (array64 srcHdrPtr [srcBufPtr, BitVec.ofNat 64 srcCs.length,
        BitVec.ofNat 64 srcCap, srcPad] ⋆
      VkAlgNumArrayAt srcBufPtr srcCs ⋆
      array64 dstHdrPtr [dstBufPtr, dstLenOld, BitVec.ofNat 64 dstCap, dstPad] ⋆
      VkAlgNumArrayAt dstBufPtr [zeroN] ⋆
      VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * 1)) (4 * (dstCap - 1)) ⋆ R) m)
    (hCont : ∀ (dstCs : List VkAlgNumModel) (m' : Mem 64),
      dstCs.length = srcCs.length + 1 → (∀ n ∈ dstCs, VkAlgNumInArena st n) →
      (∀ h : 0 < dstCs.length, 0 < (dstCs[dstCs.length - 1]'(by omega)).len) →
      dstCs.map (vkAlgNumVal st.limbs) =
        vkAlgNumVal st.limbs zeroN :: srcCs.map (vkAlgNumVal st.limbs) →
      (array64 srcHdrPtr [srcBufPtr, BitVec.ofNat 64 srcCs.length,
          BitVec.ofNat 64 srcCap, srcPad] ⋆
       VkAlgNumArrayAt srcBufPtr srcCs ⋆
       array64 dstHdrPtr [dstBufPtr, BitVec.ofNat 64 dstCs.length,
          BitVec.ofNat 64 dstCap, dstPad] ⋆
       VkAlgNumArrayAt dstBufPtr dstCs ⋆
       VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * dstCs.length))
         (4 * (dstCap - dstCs.length)) ⋆ R) m' →
      wp Γ Q X kNext m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js =>
        Blocks.cons (fun i =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var srcHdrPtr) (Arg.imm 8)) fun p1 =>
          Expr.load i64 (Arg.var p1.fst) fun ldL =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var i.fst) (Arg.var ldL))
            fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.load i64 (Arg.var dstHdrPtr) fun ldDC =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var i.fst) (Arg.imm 1)) fun p2 =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var p2.fst) (Arg.imm 32)) fun p3 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldDC) (Arg.var p3.fst)) fun p4 =>
             Expr.load i64 (Arg.var srcHdrPtr) fun ldSC =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var i.fst) (Arg.imm 32)) fun p5 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldSC) (Arg.var p5.fst)) fun p6 =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
               (Arg.var p4.fst, Arg.var p6.fst, ()) fun _ =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var i.fst) (Arg.imm 1)) fun i1 =>
             Expr.jump Js.fst (Arg.var i1.fst, ()))
            (Expr.let_ (op2 (OpCode.add i64) (Arg.var srcHdrPtr) (Arg.imm 8)) fun p7 =>
             Expr.load i64 (Arg.var p7.fst) fun ldL2 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldL2) (Arg.imm 1)) fun p8 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var dstHdrPtr) (Arg.imm 8)) fun p9 =>
             Expr.store (Arg.var p8.fst) (Arg.var p9.fst) kNext)) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m := by
  have hmHide : VkAlgHide _ := ⟨hm⟩; clear hm
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ srcCs.length ∧
      ∃ sn : List VkAlgNumModel, sn.length = i.toNat + 1 ∧
        (∀ n ∈ sn, VkAlgNumInArena st n) ∧
        (∀ (h1 : 0 < sn.length) (h2 : i.toNat - 1 < srcCs.length),
          0 < i.toNat → (sn[sn.length - 1]'(by omega)).len = (srcCs[i.toNat - 1]'h2).len) ∧
        VkAlgHide (sn.map (vkAlgNumVal st.limbs) =
          vkAlgNumVal st.limbs zeroN :: (srcCs.take i.toNat).map (vkAlgNumVal st.limbs)) ∧
        (array64 srcHdrPtr [srcBufPtr, BitVec.ofNat 64 srcCs.length,
            BitVec.ofNat 64 srcCap, srcPad] ⋆
         VkAlgNumArrayAt srcBufPtr srcCs ⋆
         array64 dstHdrPtr [dstBufPtr, dstLenOld, BitVec.ofNat 64 dstCap, dstPad] ⋆
         VkAlgNumArrayAt dstBufPtr sn ⋆
         VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * sn.length))
           (4 * (dstCap - sn.length)) ⋆ R) ml)
    (μ := fun (i, ()) => srcCs.length - i.toNat)
  · fjump
    exact ⟨Nat.zero_le _, [zeroN], rfl, fun n hn => by simp at hn; subst hn; exact hZIn,
      fun _ _ h => absurd h (by decide), ⟨rfl⟩, fperm% hmHide.val⟩
  rename_i ml ih1 hI1Le sn hSnLen hSnIn hSnTop hSnValH hmL1
  have hLdScL1 := loadVal_array64 (i := 1) (by simp) (fperm% hmL1 : (array64 srcHdrPtr _ ⋆ _) ml)
  have hLdScC1 := loadVal_array64 (i := 0) (by simp) (fperm% hmL1 : (array64 srcHdrPtr _ ⋆ _) ml)
  have hLdSnC1 := loadVal_array64 (i := 0) (by simp) (fperm% hmL1 : (array64 dstHdrPtr _ ⋆ _) ml)
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at hLdScL1 hLdScC1 hLdSnC1
  have hmL1Hide : VkAlgHide _ := ⟨hmL1⟩; clear hmL1
  fsteps_straight; apply vkAlg_wp_load64 hLdScL1; fguard => hI1LtBv _
  · have hI1Lt : i.toNat < srcCs.length := by
      have := vkAlg_bv64_ofNat_toNat (n := srcCs.length) (by omega); omega
    have hI1Add : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
    have hCarve := vk_cyc_buf_carve_next (p := dstBufPtr) (k := sn.length) (cap := dstCap)
      (by omega) (fperm% hmL1Hide.val)
    fsteps_straight; apply vkAlg_wp_load64 hLdSnC1
    fsteps_straight; apply vkAlg_wp_load64 hLdScC1
    fsteps_straight; rw [vkAlg_bv64_mul32, hI1Add, ← hSnLen]
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨srcCs[i.toNat]'hI1Lt, _, fperm% hCarve, fun mF hmF => by
      rw [vkAlg_bv64_mul32]
      exact (vkAlgNumArrayAt_to_ro (by omega)
        (fperm% hmF : (VkAlgNumArrayAt srcBufPtr srcCs ⋆ _) mF)).2 i.toNat hI1Lt, ?_⟩
    intro m1' hm1'
    have hSnoc := vkAlgNumArrayAt_snoc (xs := sn) (x := { srcCs[i.toNat]'hI1Lt with pad := 0 })
      (fperm% hm1' : (VkAlgNumArrayAt dstBufPtr sn ⋆
        VkAlgNumAt (dstBufPtr + BitVec.ofNat 64 (32 * sn.length)) _ ⋆ _) m1')
    fsteps_straight
    refine ih1 (i + (1 : BitVec 64), ()) m1'
      (by change srcCs.length - (i + (1 : BitVec 64)).toNat < _; omega)
      ⟨by change (i + (1 : BitVec 64)).toNat ≤ _; omega,
        sn ++ [{ srcCs[i.toNat]'hI1Lt with pad := 0 }], by simp [hSnLen]; omega,
        vk_cyc_arr_inArena_snoc hSnIn
          (vkAlgNumInArena_zeroPad (hSrcIn (srcCs[i.toNat]'hI1Lt) (List.getElem_mem hI1Lt))),
        fun _ _ _ => by
          simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
            List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton,
            show (i + (1 : BitVec 64), ()).fst.toNat = i.toNat + 1 from hI1Add],
        ⟨by
          rw [show (i + (1 : BitVec 64), ()).fst.toNat = i.toNat + 1 from hI1Add,
            List.take_add_one, List.getElem?_eq_getElem hI1Lt, Option.toList_some,
            List.map_append, List.map_append, List.map_singleton, List.map_singleton,
            hSnValH.val, List.cons_append, vkAlgNumVal_zeroPad]⟩,
        by rw [List.length_append, List.length_singleton]; exact fperm% hSnoc⟩
  have hI1Eq : i.toNat = srcCs.length := by
    have := vkAlg_bv64_ofNat_toNat (n := srcCs.length) (by omega); omega
  have hSnFull : sn.length = srcCs.length + 1 := by omega
  have hSnTopPos : 0 < (sn[sn.length - 1]'(by omega)).len := by
    rw [hSnTop (by omega) (by omega) (by omega)]
    simp only [hI1Eq]; exact hSrcTop (by omega)
  have hAddSnLen : BitVec.ofNat 64 srcCs.length + 1 = BitVec.ofNat 64 sn.length :=
    BitVec.eq_of_toNat_eq (by
      change (BitVec.ofNat 64 srcCs.length + 1#64).toNat = _
      rw [vkAlg_bv64_add1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
        vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega), hSnFull])
  obtain ⟨okSnLen, hmSnLen⟩ := store_array64 (BitVec.ofNat 64 sn.length) (i := 1) (by simp)
    (fperm% hmL1Hide.val : (array64 dstHdrPtr _ ⋆ _) ml)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmSnLen
  fsteps_straight; apply vkAlg_wp_load64 hLdScL1
  fsteps_straight; rw [hAddSnLen]; apply vkAlg_wp_store64 okSnLen
  exact hCont sn _ hSnFull hSnIn (fun _ => hSnTopPos)
    (by have hv := hSnValH.val; rw [hI1Eq, List.take_length] at hv; exact hv) (fperm% hmSnLen)

private theorem vk_cyc_copy_poly_loop_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {srcHdrPtr srcBufPtr dstHdrPtr dstBufPtr : BitVec 64} {srcCap dstCap : Nat}
    {st : VkAlgArenaState} {srcCs : List VkAlgNumModel}
    {srcPad dstLenOld dstPad : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kNext : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hFit : srcCs.length ≤ dstCap) (hSrcLe : srcCs.length ≤ 33)
    (hSrcIn : ∀ n ∈ srcCs, VkAlgNumInArena st n)
    (hSrcTop : ∀ h : 0 < srcCs.length, 0 < (srcCs[srcCs.length - 1]'(by omega)).len)
    (hm : (array64 srcHdrPtr [srcBufPtr, BitVec.ofNat 64 srcCs.length,
        BitVec.ofNat 64 srcCap, srcPad] ⋆
      VkAlgNumArrayAt srcBufPtr srcCs ⋆
      array64 dstHdrPtr [dstBufPtr, dstLenOld, BitVec.ofNat 64 dstCap, dstPad] ⋆
      VkAlgWordSlots dstBufPtr (4 * dstCap) ⋆ R) m)
    (hCont : ∀ (dstCs : List VkAlgNumModel) (iFin : BitVec 64) (m' : Mem 64),
      dstCs.length = srcCs.length → (∀ n ∈ dstCs, VkAlgNumInArena st n) →
      (∀ h : 0 < dstCs.length, 0 < (dstCs[dstCs.length - 1]'(by omega)).len) →
      dstCs.map (vkAlgNumVal st.limbs) = srcCs.map (vkAlgNumVal st.limbs) →
      (array64 srcHdrPtr [srcBufPtr, BitVec.ofNat 64 srcCs.length,
          BitVec.ofNat 64 srcCap, srcPad] ⋆
       VkAlgNumArrayAt srcBufPtr srcCs ⋆
       array64 dstHdrPtr [dstBufPtr, BitVec.ofNat 64 dstCs.length,
          BitVec.ofNat 64 dstCap, dstPad] ⋆
       VkAlgNumArrayAt dstBufPtr dstCs ⋆
       VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * dstCs.length))
         (4 * (dstCap - dstCs.length)) ⋆ R) m' →
      wp Γ Q X (kNext (iFin, ())) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js =>
        Blocks.cons (fun i =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var srcHdrPtr) (Arg.imm 8)) fun p1 =>
          Expr.load i64 (Arg.var p1.fst) fun ldL =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var i.fst) (Arg.var ldL))
            fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.load i64 (Arg.var dstHdrPtr) fun ldDC =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var i.fst) (Arg.imm 32)) fun p2 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldDC) (Arg.var p2.fst)) fun p3 =>
             Expr.load i64 (Arg.var srcHdrPtr) fun ldSC =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var i.fst) (Arg.imm 32)) fun p4 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldSC) (Arg.var p4.fst)) fun p5 =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
               (Arg.var p3.fst, Arg.var p5.fst, ()) fun _ =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var i.fst) (Arg.imm 1)) fun i1 =>
             Expr.jump Js.fst (Arg.var i1.fst, ()))
            (Expr.let_ (op2 (OpCode.add i64) (Arg.var srcHdrPtr) (Arg.imm 8)) fun p6 =>
             Expr.load i64 (Arg.var p6.fst) fun ldL2 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var dstHdrPtr) (Arg.imm 8)) fun p7 =>
             Expr.store (Arg.var ldL2) (Arg.var p7.fst) (kNext i))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m := by
  have hNil := vk_cyc_words_to_nilBuf (p := dstBufPtr) (cap := dstCap)
    (fperm% hm : (VkAlgWordSlots dstBufPtr (4 * dstCap) ⋆ _) m)
  have hmHide : VkAlgHide _ := ⟨hNil⟩; clear hm hNil
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ srcCs.length ∧
      ∃ acc : List VkAlgNumModel, acc.length = i.toNat ∧
        (∀ n ∈ acc, VkAlgNumInArena st n) ∧
        (∀ (h1 : 0 < acc.length) (h2 : i.toNat - 1 < srcCs.length),
          0 < i.toNat → (acc[acc.length - 1]'(by omega)).len = (srcCs[i.toNat - 1]'h2).len) ∧
        VkAlgHide (acc.map (vkAlgNumVal st.limbs) =
          (srcCs.take i.toNat).map (vkAlgNumVal st.limbs)) ∧
        (array64 srcHdrPtr [srcBufPtr, BitVec.ofNat 64 srcCs.length,
            BitVec.ofNat 64 srcCap, srcPad] ⋆
         VkAlgNumArrayAt srcBufPtr srcCs ⋆
         array64 dstHdrPtr [dstBufPtr, dstLenOld, BitVec.ofNat 64 dstCap, dstPad] ⋆
         VkAlgNumArrayAt dstBufPtr acc ⋆
         VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * acc.length))
           (4 * (dstCap - acc.length)) ⋆ R) ml)
    (μ := fun (i, ()) => srcCs.length - i.toNat)
  · fjump
    exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, fun _ _ h => absurd h (by decide),
      ⟨rfl⟩, fperm% hmHide.val⟩
  rename_i ml ih hILe acc hAccLen hAccIn hAccTop hAccValH hmL
  have hLdSL := loadVal_array64 (i := 1) (by simp) (fperm% hmL : (array64 srcHdrPtr _ ⋆ _) ml)
  have hLdSC := loadVal_array64 (i := 0) (by simp) (fperm% hmL : (array64 srcHdrPtr _ ⋆ _) ml)
  have hLdDC := loadVal_array64 (i := 0) (by simp) (fperm% hmL : (array64 dstHdrPtr _ ⋆ _) ml)
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at hLdSL hLdSC hLdDC
  have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fsteps_straight; apply vkAlg_wp_load64 hLdSL; fguard => hILtBv _
  · have hILt : i.toNat < srcCs.length := by
      have := vkAlg_bv64_ofNat_toNat (n := srcCs.length) (by omega); omega
    have hIAdd : (i + 1#64).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
    have hCarve := vk_cyc_buf_carve_next (p := dstBufPtr) (k := acc.length) (cap := dstCap)
      (by omega) (fperm% hmLHide.val)
    fsteps_straight; apply vkAlg_wp_load64 hLdDC
    fsteps_straight; apply vkAlg_wp_load64 hLdSC
    fsteps_straight; rw [vkAlg_bv64_mul32, ← hAccLen]
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨srcCs[i.toNat]'hILt, _, fperm% hCarve, fun mF hmF => by
      rw [vkAlg_bv64_mul32]
      exact (vkAlgNumArrayAt_to_ro (by omega)
        (fperm% hmF : (VkAlgNumArrayAt srcBufPtr srcCs ⋆ _) mF)).2 i.toNat hILt, ?_⟩
    intro m' hm'
    have hSnoc := vkAlgNumArrayAt_snoc (xs := acc) (x := { srcCs[i.toNat]'hILt with pad := 0 })
      (fperm% hm' : (VkAlgNumArrayAt dstBufPtr acc ⋆
        VkAlgNumAt (dstBufPtr + BitVec.ofNat 64 (32 * acc.length)) _ ⋆ _) m')
    fsteps_straight
    refine ih (i + 1#64, ()) m' (by change srcCs.length - (i + 1#64).toNat < _; omega)
      ⟨by change (i + 1#64).toNat ≤ _; omega, acc ++ [{ srcCs[i.toNat]'hILt with pad := 0 }],
        by simp [hAccLen, hIAdd],
        vk_cyc_arr_inArena_snoc hAccIn
          (vkAlgNumInArena_zeroPad (hSrcIn (srcCs[i.toNat]'hILt) (List.getElem_mem hILt))),
        fun _ _ _ => by
          simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
            List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton,
            hIAdd],
        ⟨by
          rw [hIAdd, List.take_add_one, List.getElem?_eq_getElem hILt, Option.toList_some,
            List.map_append, List.map_append, List.map_singleton, List.map_singleton,
            hAccValH.val, vkAlgNumVal_zeroPad]⟩,
        by rw [List.length_append, List.length_singleton]; exact fperm% hSnoc⟩
  have hAccFull : acc.length = srcCs.length := by
    have := vkAlg_bv64_ofNat_toNat (n := srcCs.length) (by omega); omega
  obtain ⟨okLen, hmLen⟩ := store_array64 (BitVec.ofNat 64 srcCs.length) (i := 1) (by simp)
    (fperm% hmLHide.val : (array64 dstHdrPtr _ ⋆ _) ml)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmLen
  have hmLen' : (array64 srcHdrPtr [srcBufPtr, BitVec.ofNat 64 srcCs.length,
        BitVec.ofNat 64 srcCap, srcPad] ⋆
      VkAlgNumArrayAt srcBufPtr srcCs ⋆
      array64 dstHdrPtr [dstBufPtr, BitVec.ofNat 64 acc.length,
        BitVec.ofNat 64 dstCap, dstPad] ⋆
      VkAlgNumArrayAt dstBufPtr acc ⋆
      VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * acc.length))
        (4 * (dstCap - acc.length)) ⋆ R)
      (storeMem ml i64 (dstHdrPtr + 8#64) (BitVec.ofNat 64 srcCs.length)) := by
    have hE : BitVec.ofNat 64 acc.length = BitVec.ofNat 64 srcCs.length := by rw [hAccFull]
    rw [hE]; exact fperm% hmLen
  fsteps_straight; apply vkAlg_wp_load64 hLdSL
  fsteps_straight; apply vkAlg_wp_store64 okLen
  exact hCont acc i _ hAccFull hAccIn
    (fun h => by
      have hPos : 0 < srcCs.length := by omega
      have hIEq : i.toNat = srcCs.length := by omega
      rw [hAccTop h (by omega) (by omega)]
      simp only [hIEq]; exact hSrcTop hPos)
    (by have hv := hAccValH.val; rw [show i.toNat = srcCs.length by omega, List.take_length] at hv
        exact hv)
    hmLen'

private theorem vk_cyc_addsub_poly_loop_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr srcHdrPtr srcBufPtr dstHdrPtr dstBufPtr : BitVec 64}
    {flipBv : BitVec 64} {srcCap dstCap : Nat}
    {st0 : VkAlgArenaState} {srcCs dstCs0 : List VkAlgNumModel}
    {srcPad dstPad : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kNext : Tup Val [i64] → Expr Val Cont [i64]} {hc1 hc2 : _}
    (hWf0 : st0.Wf) (hLtLen : srcCs.length < dstCs0.length) (hDstLe : dstCs0.length ≤ 33)
    (hSrcIn0 : ∀ n ∈ srcCs, VkAlgNumInArena st0 n)
    (hDstIn0 : ∀ n ∈ dstCs0, VkAlgNumInArena st0 n)
    (hDstTop0 : ∀ h : 0 < dstCs0.length, 0 < (dstCs0[dstCs0.length - 1]'(by omega)).len)
    (hErr : ∀ (rc : BitVec 64) (stE : VkAlgArenaState) (dstCsE : List VkAlgNumModel)
      (mE : Mem 64),
      (rc = 1#64 ∨ rc = 5#64) → rc ≠ 1#64 → stE.Wf → st0.Extends stE →
      dstCsE.length = dstCs0.length →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgNumSlot (tmpPtr + 384#64) ⋆
       array64 srcHdrPtr [srcBufPtr, BitVec.ofNat 64 srcCs.length,
         BitVec.ofNat 64 srcCap, srcPad] ⋆
       VkAlgNumArrayAt srcBufPtr srcCs ⋆
       array64 dstHdrPtr [dstBufPtr, BitVec.ofNat 64 dstCsE.length,
         BitVec.ofNat 64 dstCap, dstPad] ⋆
       VkAlgNumArrayAt dstBufPtr dstCsE ⋆ R) mE →
      Q (rc, ()) mE)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st0 ⋆ VkAlgNumSlot (tmpPtr + 384#64) ⋆
      array64 srcHdrPtr [srcBufPtr, BitVec.ofNat 64 srcCs.length,
        BitVec.ofNat 64 srcCap, srcPad] ⋆
      VkAlgNumArrayAt srcBufPtr srcCs ⋆
      array64 dstHdrPtr [dstBufPtr, BitVec.ofNat 64 dstCs0.length,
        BitVec.ofNat 64 dstCap, dstPad] ⋆
      VkAlgNumArrayAt dstBufPtr dstCs0 ⋆ R) m)
    (hCont : ∀ (stF : VkAlgArenaState) (dstCsF : List VkAlgNumModel) (iFin : BitVec 64)
      (mF : Mem 64),
      stF.Wf → st0.Extends stF → dstCsF.length = dstCs0.length →
      (∀ n ∈ dstCsF, VkAlgNumInArena stF n) →
      (∀ h : 0 < dstCsF.length, 0 < (dstCsF[dstCsF.length - 1]'(by omega)).len) →
      dstCsF.map (vkAlgNumVal stF.limbs) =
        (if flipBv.toNat % 2 = 1 then
          vkAlgPoly1Sub (dstCs0.map (vkAlgNumVal st0.limbs)) (srcCs.map (vkAlgNumVal st0.limbs))
        else
          vkAlgPoly1Add (dstCs0.map (vkAlgNumVal st0.limbs)) (srcCs.map (vkAlgNumVal st0.limbs))) →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stF ⋆ VkAlgNumSlot (tmpPtr + 384#64) ⋆
       array64 srcHdrPtr [srcBufPtr, BitVec.ofNat 64 srcCs.length,
         BitVec.ofNat 64 srcCap, srcPad] ⋆
       VkAlgNumArrayAt srcBufPtr srcCs ⋆
       array64 dstHdrPtr [dstBufPtr, BitVec.ofNat 64 dstCsF.length,
         BitVec.ofNat 64 dstCap, dstPad] ⋆
       VkAlgNumArrayAt dstBufPtr dstCsF ⋆ R) mF →
      wp Γ Q X (kNext (iFin, ())) mF) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js =>
        Blocks.cons (fun i =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var srcHdrPtr) (Arg.imm 8)) fun p1 =>
          Expr.load i64 (Arg.var p1.fst) fun ldL =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var i.fst) (Arg.var ldL))
            fun c1 =>
          Expr.jnz (Arg.var c1.fst)
            (Expr.load i64 (Arg.var dstHdrPtr) fun ldDC =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var i.fst) (Arg.imm 32)) fun p2 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldDC) (Arg.var p2.fst)) fun p3 =>
             Expr.load i64 (Arg.var srcHdrPtr) fun ldSC =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var i.fst) (Arg.imm 32)) fun p4 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldSC) (Arg.var p4.fst)) fun p5 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var arenaPtr) (Arg.imm 24)) fun p6 =>
             Expr.load i64 (Arg.var p6.fst) fun ldTmp =>
             Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p7 =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var p7.fst) (Arg.imm 32)) fun p8 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldTmp) (Arg.var p8.fst)) fun p9 =>
             Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
               (Arg.var arenaPtr, Arg.var p3.fst, Arg.var p5.fst, Arg.imm flipBv,
                Arg.var p9.fst, ()) fun rc =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var rc.fst) (Arg.imm 1))
               fun c2 =>
             Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.var rc.fst, ()))
               (Expr.load i64 (Arg.var dstHdrPtr) fun ldDC2 =>
                Expr.let_ (op2 (OpCode.mul i64) (Arg.var i.fst) (Arg.imm 32)) fun q1 =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var ldDC2) (Arg.var q1.fst)) fun q2 =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var arenaPtr) (Arg.imm 24)) fun q3 =>
                Expr.load i64 (Arg.var q3.fst) fun ldTmp2 =>
                Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun q4 =>
                Expr.let_ (op2 (OpCode.mul i64) (Arg.var q4.fst) (Arg.imm 32)) fun q5 =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var ldTmp2) (Arg.var q5.fst)) fun q6 =>
                Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                  (Arg.var q2.fst, Arg.var q6.fst, ()) fun _ =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var i.fst) (Arg.imm 1)) fun i1 =>
                Expr.jump Js.fst (Arg.var i1.fst, ())))
            (kNext i)) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m := by
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hmHide : VkAlgHide _ := ⟨hm⟩; clear hm
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ srcCs.length ∧
      ∃ (stL : VkAlgArenaState) (dstCs : List VkAlgNumModel),
        stL.Wf ∧ st0.Extends stL ∧ dstCs.length = dstCs0.length ∧
        (∀ n ∈ dstCs, VkAlgNumInArena stL n) ∧
        (∀ h : 0 < dstCs.length, 0 < (dstCs[dstCs.length - 1]'(by omega)).len) ∧
        VkAlgHide (∀ j (hj : j < dstCs.length),
          vkAlgNumVal stL.limbs (dstCs[j]'hj) =
            if j < i.toNat then
              if flipBv.toNat % 2 = 1 then
                vkAlgNumVal st0.limbs (dstCs0.getD j default) -
                  vkAlgNumVal st0.limbs (srcCs.getD j default)
              else
                vkAlgNumVal st0.limbs (dstCs0.getD j default) +
                  vkAlgNumVal st0.limbs (srcCs.getD j default)
            else vkAlgNumVal st0.limbs (dstCs0.getD j default)) ∧
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stL ⋆ VkAlgNumSlot (tmpPtr + 384#64) ⋆
         array64 srcHdrPtr [srcBufPtr, BitVec.ofNat 64 srcCs.length,
           BitVec.ofNat 64 srcCap, srcPad] ⋆
         VkAlgNumArrayAt srcBufPtr srcCs ⋆
         array64 dstHdrPtr [dstBufPtr, BitVec.ofNat 64 dstCs.length,
           BitVec.ofNat 64 dstCap, dstPad] ⋆
         VkAlgNumArrayAt dstBufPtr dstCs ⋆ R) ml)
    (μ := fun (i, ()) => srcCs.length - i.toNat)
  · fjump
    exact ⟨Nat.zero_le _, st0, dstCs0, hWf0, vkAlgArenaExtends_refl st0, rfl, hDstIn0, hDstTop0,
      ⟨fun j hj => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]⟩, fperm% hmHide.val⟩
  rename_i ml ih hILe stL dstCs hWfL hExt0L hDstLen hDstIn hDstTop hDstValH hmL
  have hLdSL := loadVal_array64 (i := 1) (by simp) (fperm% hmL : (array64 srcHdrPtr _ ⋆ _) ml)
  have hLdSC := loadVal_array64 (i := 0) (by simp) (fperm% hmL : (array64 srcHdrPtr _ ⋆ _) ml)
  have hLdDC := loadVal_array64 (i := 0) (by simp) (fperm% hmL : (array64 dstHdrPtr _ ⋆ _) ml)
  obtain ⟨_, hmArL⟩ := vkAlgArenaLimbsAt_open
    (fperm% hmL : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stL ⋆ _) ml)
  obtain ⟨_, _, _, hLdTmpL⟩ := vkAlg_arena_hdr_loads (fperm% hmArL : (array64 arenaPtr _ ⋆ _) ml)
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at hLdSL hLdSC hLdDC
  have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL hmArL
  fsteps_straight; apply vkAlg_wp_load64 hLdSL; fguard => hILtBv _
  · have hILt : i.toNat < srcCs.length := by
      have := vkAlg_bv64_ofNat_toNat (n := srcCs.length) (by omega); omega
    have hIDst : i.toNat < dstCs.length := by omega
    have hIAdd : (i + 1#64).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
    obtain ⟨hSrcInL, _⟩ := vkAlgListNumInArena_extends hWf0 hWfL hExt0L hSrcIn0
    fsteps_straight; apply vkAlg_wp_load64 hLdDC
    fsteps_straight; apply vkAlg_wp_load64 hLdSC
    fsteps_straight; apply vkAlg_wp_load64 hLdTmpL
    fsteps_straight; rw [hI12]
    apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
    refine ⟨limbsPtr, tmpPtr, stL, dstCs[i.toNat]'hIDst, srcCs[i.toNat]'hILt, _,
      hDstIn _ (List.getElem_mem hIDst), hSrcInL _ (List.getElem_mem hILt), fperm% hmLHide.val,
      fun mF hmF => ⟨by rw [vkAlg_bv64_mul32]; exact (vkAlgNumArrayAt_to_ro (by omega)
          (fperm% hmF : (VkAlgNumArrayAt dstBufPtr dstCs ⋆ _) mF)).2 i.toNat hIDst,
        by rw [vkAlg_bv64_mul32]; exact (vkAlgNumArrayAt_to_ro (by omega)
          (fperm% hmF : (VkAlgNumArrayAt srcBufPtr srcCs ⋆ _) mF)).2 i.toNat hILt⟩, ?_⟩
    intro rcB stB mB hRcB hWfB hExtLB hBOk hBErr
    have hExt0B := vkAlgArenaExtends_trans hExt0L hExtLB
    fguard => hNeB hEqB
    · fsteps_straight
      exact hErr rcB stB dstCs mB hRcB hNeB hWfB hExt0B hDstLen
        (fperm% (hBErr (vkAlg_bv64_rc5_of_15 hRcB hNeB)))
    obtain ⟨resB, hInResB, hValResB, hmB⟩ := hBOk hEqB
    have hLdDCB := loadVal_array64 (i := 0) (by simp) (fperm% hmB : (array64 dstHdrPtr _ ⋆ _) mB)
    obtain ⟨_, hmArB⟩ := vkAlgArenaLimbsAt_open
      (fperm% hmB : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stB ⋆ _) mB)
    obtain ⟨_, _, _, hLdTmpB⟩ := vkAlg_arena_hdr_loads (fperm% hmArB : (array64 arenaPtr _ ⋆ _) mB)
    simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdDCB
    have hSpEl := vkAlgNumArrayAt_split_elem hIDst
      (fperm% hmB : (VkAlgNumArrayAt dstBufPtr dstCs ⋆ _) mB)
    have hElSl := vkAlgNumAt_to_slot_sep
      (fperm% hSpEl : (VkAlgNumAt (dstBufPtr + BitVec.ofNat 64 (32 * i.toNat)) _ ⋆ _) mB)
    fsteps_straight; apply vkAlg_wp_load64 hLdDCB
    fsteps_straight; apply vkAlg_wp_load64 hLdTmpB
    fsteps_straight; rw [vkAlg_bv64_mul32, hI12]
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨resB, _, fperm% hElSl, fun mF hmF => vkAlgNumAt_to_ro
      (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) resB ⋆ _) mF), ?_⟩
    intro mB' hmB'
    have hJoin := vkAlgNumArrayAt_join_elem hIDst { resB with pad := 0 }
      (fperm% hmB' : (VkAlgNumAt (dstBufPtr + BitVec.ofNat 64 (32 * i.toNat)) _ ⋆
        VkAlgNumArrayAt dstBufPtr (dstCs.take i.toNat) ⋆
        VkAlgNumArrayAt (dstBufPtr + BitVec.ofNat 64 (32 * (i.toNat + 1)))
          (dstCs.drop (i.toNat + 1)) ⋆ _) mB')
    have hT12Sl := vkAlgNumAt_to_slot_sep
      (fperm% hJoin : (VkAlgNumAt (tmpPtr + 384#64) resB ⋆ _) mB')
    obtain ⟨hDstInB, _⟩ := vkAlgListNumInArena_extends hWfL hWfB hExtLB hDstIn
    fsteps_straight
    refine ih (i + 1#64, ()) mB' (by change srcCs.length - (i + 1#64).toNat < _; omega)
      ⟨by change (i + 1#64).toNat ≤ _; omega, stB, dstCs.set i.toNat { resB with pad := 0 },
        hWfB, hExt0B, by simp [hDstLen],
        vk_cyc_arr_inArena_set hIDst hDstInB (vkAlgNumInArena_zeroPad hInResB),
        fun _ => by
          simp only [List.length_set, List.getElem_set_ne (by omega : i.toNat ≠ dstCs.length - 1)]
          exact hDstTop (by omega),
        ⟨fun j hj => by
          have hI1 : (i + 1#64).toNat = i.toNat + 1 := hIAdd
          have hjD : j < dstCs.length := by simp at hj; exact hj
          by_cases hji : j = i.toNat
          · subst hji
            simp only [List.getElem_set_self, vkAlgNumVal_zeroPad, hI1,
              ite_eq_left (by omega : i.toNat < i.toNat + 1)]
            rw [hValResB,
              (vkAlgNumInArena_extends hWf0 hWfL hExt0L
                (hSrcIn0 _ (List.getElem_mem hILt))).2,
              hDstValH.val i.toNat hIDst, ite_eq_right (by omega : ¬ i.toNat < i.toNat),
              List.getD_eq_getElem?_getD (l := srcCs), List.getElem?_eq_getElem hILt,
              Option.getD_some]
          · simp only [List.getElem_set_ne (Ne.symm hji), hI1]
            rw [(vkAlgNumInArena_extends hWfL hWfB hExtLB
              (hDstIn _ (List.getElem_mem hjD))).2, hDstValH.val j hjD]
            by_cases hjlt : j < i.toNat
            · rw [ite_eq_left hjlt, ite_eq_left (by omega : j < i.toNat + 1)]
            · rw [ite_eq_right hjlt, ite_eq_right (by omega : ¬ j < i.toNat + 1)]⟩,
        by simp only [List.length_set]; exact fperm% hT12Sl⟩
  have hIEq : i.toNat = srcCs.length := by
    have := vkAlg_bv64_ofNat_toNat (n := srcCs.length) (by omega); omega
  have hResVal : dstCs.map (vkAlgNumVal stL.limbs) =
      if flipBv.toNat % 2 = 1 then
        vkAlgPoly1Sub (dstCs0.map (vkAlgNumVal st0.limbs)) (srcCs.map (vkAlgNumVal st0.limbs))
      else
        vkAlgPoly1Add (dstCs0.map (vkAlgNumVal st0.limbs)) (srcCs.map (vkAlgNumVal st0.limbs)) := by
    have hE := vk_raw_addsub_eq (a := dstCs0.map (vkAlgNumVal st0.limbs))
      (b := srcCs.map (vkAlgNumVal st0.limbs)) (c := dstCs.map (vkAlgNumVal stL.limbs))
      (flip := decide (flipBv.toNat % 2 = 1)) (by simp [hLtLen]) (by simp [hDstLen])
      (fun j hj => by
        have hj0 : j < dstCs0.length := by simpa using hj
        simp only [List.getElem_map, List.length_map, decide_eq_true_eq]
        rw [hDstValH.val j (by omega), hIEq,
          List.getD_eq_getElem?_getD (l := dstCs0), List.getElem?_eq_getElem hj0, Option.getD_some]
        by_cases hjs : j < srcCs.length
        · rw [ite_eq_left hjs, dite_eq_left hjs, List.getD_eq_getElem?_getD (l := srcCs),
            List.getElem?_eq_getElem hjs, Option.getD_some]
        · rw [ite_eq_right hjs, dite_eq_right hjs])
    simpa [decide_eq_true_eq] using hE
  exact hCont stL dstCs i ml hWfL hExt0L hDstLen hDstIn hDstTop hResVal hmLHide.val

private theorem vk_raw_init_arrs {p1 p2 : BitVec 64} {zeroN oneN : VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumAt p1 oneN ⋆ VkAlgNumAt p2 zeroN ⋆ VkAlgNumAt (p2 + 32#64) oneN ⋆ F) m) :
    (VkAlgNumArrayAt p1 [oneN] ⋆ VkAlgNumArrayAt p2 [zeroN, oneN] ⋆ F) m := by
  have h1 := vkAlgNumArrayAt_snoc (p := p1) (xs := []) (x := oneN)
    (by simp only [vkAlgNumArrayAt_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero, emp_sep]
        exact fperm% hm)
  have h2 := vkAlgNumArrayAt_snoc (p := p2) (xs := []) (x := zeroN)
    (by simp only [vkAlgNumArrayAt_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero, emp_sep]
        exact fperm% h1)
  have h3 := vkAlgNumArrayAt_snoc (p := p2) (xs := [zeroN]) (x := oneN) (fperm% h2)
  simpa using (fperm% h3 : (VkAlgNumArrayAt p1 _ ⋆ VkAlgNumArrayAt p2 _ ⋆ F) m)

public theorem brep_vkalg_build_cyclo_raw_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec) :
    ∀ xs m Q X, brepVkAlgBuildCycloRawSpec xs m Q X →
      Func.wp Γ brep_vkalg_build_cyclo_raw.body xs m Q X := by
  dsimp [brep_vkalg_build_cyclo_raw]
  rintro ⟨arenaPtr, dBv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, outCap, st, R, hdGe3, hdLe32, hOutCapGe, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3)) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hScrRoR := hRoR mR hRm
  have hScrRo := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hScrRoR
  have hP12 := vkAlg_prefix16_open12 (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  obtain ⟨hOutCapLe, oldOutLen, outPad, hmOut0⟩ :=
    vk_cyc_poly1BufSlot_open (fperm% hP12 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m)
  have hmScr := vk_cyc_raw_scr_open (fperm% hmOut0)
  have hLimbs0 := vk_cyc_prefix12_to_limbs (fperm% hmScr : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, _⟩ := vkAlgArenaLimbsAt_open
    (fperm% hLimbs0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨lp0, pp0, op0, op2, hmH0⟩ := vk_cyc_hdr_init2_steps (bufPtr := numsPtr + 88096#64)
    (cap := 33) (fperm% hLimbs0 : (VkAlgWordSlots (polysPtr + 768#64) 4 ⋆ _) m)
  obtain ⟨lc0, pc0, oc0, oc2, hmH1⟩ := vk_cyc_hdr_init2_steps (bufPtr := numsPtr + 89152#64)
    (cap := 33) (fperm% hmH0 : (VkAlgWordSlots (polysPtr + 800#64) 4 ⋆ _) _)
  obtain ⟨ln0, pn0, on0, on2, hmH2⟩ := vk_cyc_hdr_init2_steps (bufPtr := numsPtr + 90208#64)
    (cap := 33) (fperm% hmH1 : (VkAlgWordSlots (polysPtr + 832#64) 4 ⋆ _) _)
  have hScrRoH0 := vkAlgScratchHdrRoAt_lift (fperm% hmH0 : (_ ⋆ Eq mR) _) hScrRoR
  have hScrRoH1 := vkAlgScratchHdrRoAt_lift (fperm% hmH1 : (_ ⋆ Eq mR) _) hScrRoR
  obtain ⟨_, hmAr2⟩ := vkAlgArenaLimbsAt_open
    (fperm% hmH2 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) _)
  obtain ⟨hLdLP2, hLdLen2, hLdCap2, _⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr2 : (array64 arenaPtr _ ⋆ _) _)
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl; have hMaxC : vkAlgMaxCycN = 32 := rfl
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hP24 := vkAlg_bv64_idx32_k (k := 24#64) (c := 768#64)
  have hP25 := vkAlg_bv64_idx32_k (k := 25#64) (c := 800#64)
  have hP26 := vkAlg_bv64_idx32_k (k := 26#64) (c := 832#64)
  have hN2753 := vkAlg_bv64_idx32_k (k := 2753#64) (c := 88096#64)
  have hN2786 := vkAlg_bv64_idx32_k (k := 2786#64) (c := 89152#64)
  have hN2819 := vkAlg_bv64_idx32_k (k := 2819#64) (c := 90208#64)
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI1 := vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)
  have hCloseErr : ∀ {stE : VkAlgArenaState} {olp olc oln : BitVec 64} {mE : Mem 64},
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 48 ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
       VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
       array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
       VkAlgWordSlots outCPtr (4 * outCap) ⋆
       array64 (polysPtr + 768#64) [numsPtr + 88096#64, olp, 33#64, pp0] ⋆
       array64 (polysPtr + 800#64) [numsPtr + 89152#64, olc, 33#64, pc0] ⋆
       array64 (polysPtr + 832#64) [numsPtr + 90208#64, oln, 33#64, pn0] ⋆
       VkAlgWordSlots (numsPtr + 88096#64) 132 ⋆ VkAlgWordSlots (numsPtr + 89152#64) 132 ⋆
       VkAlgWordSlots (numsPtr + 90208#64) 132 ⋆ Eq mR) mE →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ R) mE := fun hmE => by
    have hW := vk_raw_close_3hdrs (fperm% hmE)
    have hOut := vk_cyc_poly1BufSlot_close hOutCapLe
      (fperm% hW : (array64 outPtr _ ⋆ VkAlgWordSlots outCPtr (4 * outCap) ⋆ _) _)
    have hP16 := vkAlg_prefix16_close12 (fperm% (vk_cyc_limbs_to_prefix12 (fperm% hOut)))
    exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hP16 : (_ ⋆ Eq mR) _))
  have hmH2Hide : VkAlgHide _ := ⟨hmH2⟩
  clear hm0 hmEq0 hP12 hmOut0 hmScr hLimbs0 hmH0 hmH1 hmH2 hmAr2
  unfold Func.wp brep_vkalg_build_cyclo_raw_body
  fsteps_straight; apply vkAlg_wp_load64 hScrRo.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hN2753, hP24]; apply vkAlg_wp_store64 op0
  fsteps_straight; apply vkAlg_wp_store64_imm op2
  fsteps_straight; apply vkAlg_wp_load64 hScrRoH0.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hN2786, hP25]; apply vkAlg_wp_store64 oc0
  fsteps_straight; apply vkAlg_wp_store64_imm oc2
  fsteps_straight; apply vkAlg_wp_load64 hScrRoH1.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hN2819, hP26]; apply vkAlg_wp_store64 on0
  fsteps_straight; apply vkAlg_wp_store64_imm on2
  fsteps_straight; apply vkAlg_wp_load64 hLdLen2
  fsteps_straight; apply vkAlg_wp_load64 hLdCap2; fguard => _ hNotUlt
  · fsteps_straight
    exact hQ 5#64 st _ vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hCloseErr (fperm% hmH2Hide.val))
  have hFit1 := vk_cyc_fit_of_bv_ge hWf hNotUlt
  obtain ⟨hWf1, hExt1, hInOne, hAdd1, okL1, okLen1, hm1⟩ :=
    vkAlg_arena_store1_steps (v := 1) hWf hFit1 (by decide) (by decide)
      (fperm% hmH2Hide.val : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) _)
  have hLen0 := hWf.1; have hCap0 := hWf.2.1
  let oneN : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
  let zeroN : VkAlgNumModel := ⟨st.len, 0, 0, 0⟩
  have hInZero : VkAlgNumInArena ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩ zeroN :=
    vk_cyc_numInArena_zero hWf1 (by dsimp [zeroN]; omega)
  have hSpP := vk_cyc_buf_carve_next (p := numsPtr + 88096#64) (k := 0) (cap := 33) (by decide)
    (by rw [show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero]; exact fperm% hm1)
  rw [show 32 * 0 = 0 by rfl, BitVec.add_zero] at hSpP
  obtain ⟨op00, op01, op02, op03, ⟨_, hKP1⟩, ⟨_, hKP2⟩, ⟨_, hKP3⟩, hmP0⟩ :=
    vk_cyc_numSlot_store_keep (p := numsPtr + 88096#64)
      (P := array64 (polysPtr + 768#64) [numsPtr + 88096#64, lp0, 33#64, pp0]) oneN
      (by dsimp [oneN]; omega) (by dsimp [oneN]; decide) (by dsimp [oneN]; decide)
      (by dsimp [oneN]; decide) (fperm% hSpP)
  have hLdPC0 :=
    loadVal_array64 (i := 0) (by simp) (fperm% hm1 : (array64 (polysPtr + 768#64) _ ⋆ _) _)
  have hLdPC1 := loadVal_array64 (i := 0) (by simp) hKP1
  have hLdPC2 := loadVal_array64 (i := 0) (by simp) hKP2
  have hLdPC3 := loadVal_array64 (i := 0) (by simp) hKP3
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdPC0 hLdPC1 hLdPC2 hLdPC3
  obtain ⟨okPLen, hmPLen⟩ := store_array64 1#64 (i := 1) (by simp)
    (fperm% hmP0 : (array64 (polysPtr + 768#64) _ ⋆ _) _)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmPLen
  have hSpC0 := vk_cyc_buf_carve_next (p := numsPtr + 89152#64) (k := 0) (cap := 33) (by decide)
    (by rw [show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero]; exact fperm% hmPLen)
  rw [show 32 * 0 = 0 by rfl, BitVec.add_zero] at hSpC0
  have hSpC1 := vk_cyc_buf_carve_next (p := numsPtr + 89152#64) (k := 1) (cap := 33) (by decide)
    (fperm% hSpC0 : (VkAlgWordSlots (numsPtr + 89152#64 + BitVec.ofNat 64 (32 * 1)) _ ⋆ _) _)
  obtain ⟨oc00, oc01, oc02, oc03, ⟨_, hKC1⟩, ⟨_, hKC2⟩, ⟨_, hKC3⟩, hmC0⟩ :=
    vk_cyc_numSlot_store_keep (p := numsPtr + 89152#64)
      (P := array64 (polysPtr + 800#64) [numsPtr + 89152#64, lc0, 33#64, pc0]) zeroN
      (by dsimp [zeroN]; omega) (by dsimp [zeroN]; decide) (by dsimp [zeroN]; decide)
      (by dsimp [zeroN]; decide) (fperm% hSpC1)
  have hLdCC0 :=
    loadVal_array64 (i := 0) (by simp) (fperm% hmPLen : (array64 (polysPtr + 800#64) _ ⋆ _) _)
  have hLdCC1 := loadVal_array64 (i := 0) (by simp) hKC1
  have hLdCC2 := loadVal_array64 (i := 0) (by simp) hKC2
  have hLdCC3 := loadVal_array64 (i := 0) (by simp) hKC3
  obtain ⟨oc10, oc11, oc12, oc13, ⟨_, hKD1⟩, ⟨_, hKD2⟩, ⟨_, hKD3⟩, hmC1⟩ :=
    vk_cyc_numSlot_store_keep (p := numsPtr + 89152#64 + 32#64)
      (P := array64 (polysPtr + 800#64) [numsPtr + 89152#64, lc0, 33#64, pc0]) oneN
      (by dsimp [oneN]; omega) (by dsimp [oneN]; decide) (by dsimp [oneN]; decide)
      (by dsimp [oneN]; decide) (fperm% hmC0)
  have hLdCD0 :=
    loadVal_array64 (i := 0) (by simp) (fperm% hmC0 : (array64 (polysPtr + 800#64) _ ⋆ _) _)
  have hLdCD1 := loadVal_array64 (i := 0) (by simp) hKD1
  have hLdCD2 := loadVal_array64 (i := 0) (by simp) hKD2
  have hLdCD3 := loadVal_array64 (i := 0) (by simp) hKD3
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdCC0 hLdCC1 hLdCC2 hLdCC3
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdCD0 hLdCD1 hLdCD2 hLdCD3
  obtain ⟨okCLen, hmCLen⟩ := store_array64 2#64 (i := 1) (by simp)
    (fperm% hmC1 : (array64 (polysPtr + 800#64) _ ⋆ _) _)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmCLen
  have hmInitHide : VkAlgHide _ := ⟨vk_raw_init_arrs (p1 := numsPtr + 88096#64)
    (p2 := numsPtr + 89152#64) (fperm% hmCLen)⟩
  clear hm1 hSpP hmP0 hKP1 hKP2 hKP3 hmPLen hSpC0 hSpC1 hmC0 hKC1 hKC2 hKC3 hmC1 hKD1 hKD2 hKD3
    hmCLen hmH2Hide
  fsteps_straight; apply vkAlg_wp_load64 hLdLP2
  fsteps_straight; apply vkAlg_wp_store64_imm okL1
  fsteps_straight; rw [hAdd1]; apply vkAlg_wp_store64 okLen1
  fsteps_straight; apply vkAlg_wp_load64 hLdPC0
  fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64 op00
  fsteps_straight; apply vkAlg_wp_load64 hLdPC1
  fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm op01
  fsteps_straight; apply vkAlg_wp_load64 hLdPC2
  fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm op02
  fsteps_straight; apply vkAlg_wp_load64 hLdPC3
  fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm op03
  fsteps_straight; apply vkAlg_wp_store64_imm okPLen
  fsteps_straight; apply vkAlg_wp_load64 hLdCC0
  fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64 oc00
  fsteps_straight; apply vkAlg_wp_load64 hLdCC1
  fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm oc01
  fsteps_straight; apply vkAlg_wp_load64 hLdCC2
  fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm oc02
  fsteps_straight; apply vkAlg_wp_load64 hLdCC3
  fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm oc03
  fsteps_straight; apply vkAlg_wp_load64 hLdCD0
  fsteps_straight; rw [hI1]; apply vkAlg_wp_store64 oc10
  fsteps_straight; apply vkAlg_wp_load64 hLdCD1
  fsteps_straight; rw [hI1]; apply vkAlg_wp_store64_imm oc11
  fsteps_straight; apply vkAlg_wp_load64 hLdCD2
  fsteps_straight; rw [hI1]; apply vkAlg_wp_store64_imm oc12
  fsteps_straight; apply vkAlg_wp_load64 hLdCD3
  fsteps_straight; rw [hI1]; apply vkAlg_wp_store64_imm oc13
  fsteps_straight; apply vkAlg_wp_store64_imm okCLen; fsteps_straight
  apply wp_join_group (ts := [i64]) (P := fun (target, ()) mT =>
    1 ≤ target.toNat ∧ target.toNat ≤ 15 ∧
    target.toNat = (if dBv.toNat % 2 = 0 then dBv.toNat / 2 - 1 else dBv.toNat / 2) ∧
    (VkAlgNumArrayAt (numsPtr + 89152#64) [zeroN, oneN] ⋆
     VkAlgWordSlots (numsPtr + 89152#64 + BitVec.ofNat 64 (32 * 2)) (4 * (33 - 2)) ⋆
     array64 (polysPtr + 768#64) [numsPtr + 88096#64, 1#64, 33#64, pp0] ⋆
     VkAlgNumArrayAt (numsPtr + 88096#64) [oneN] ⋆
     VkAlgWordSlots (numsPtr + 88096#64 + BitVec.ofNat 64 (32 * 1)) (4 * (33 - 1)) ⋆
     array64 (polysPtr + 800#64) [numsPtr + 89152#64, 2#64, 33#64, pc0] ⋆
     array64 (polysPtr + 832#64) [numsPtr + 90208#64, ln0, 33#64, pn0] ⋆
     VkAlgWordSlots (numsPtr + 90208#64) 132 ⋆
     VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩ ⋆
     VkAlgWordSlots tmpPtr 48 ⋆ VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
     VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
     array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
     VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) mT)
  · rintro _Jt ⟨target, ⟨⟩⟩ mT ⟨hTGe1, hTLe15, hTEq, hmT⟩
    have hmTHide : VkAlgHide _ := ⟨hmT⟩; clear hmT
    fsteps_straight
    floop_inv
      (inv := fun (k, ()) ml =>
        1 ≤ k.toNat ∧ k.toNat ≤ target.toNat ∧
        ∃ (stK : VkAlgArenaState) (sp sc : List VkAlgNumModel) (oln : BitVec 64),
          stK.Wf ∧ st.Extends stK ∧ sp.length = k.toNat ∧ sc.length = k.toNat + 1 ∧
          (∀ n ∈ sp, VkAlgNumInArena stK n) ∧ (∀ n ∈ sc, VkAlgNumInArena stK n) ∧
          (∀ h : 0 < sc.length, 0 < (sc[sc.length - 1]'(by omega)).len) ∧
          VkAlgHide ((sp.map (vkAlgNumVal stK.limbs), sc.map (vkAlgNumVal stK.limbs)) =
            vkAlgChebSPair (k.toNat - 1)) ∧
          VkCycRawHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr outCap
            oldOutLen outPad pp0 pc0 pn0 oln stK sp sc mR ml)
      (μ := fun (k, ()) => target.toNat - k.toNat)
    · fjump
      refine ⟨by decide, by rw [show (1 : BitVec 64).toNat = 1 from rfl]; exact hTGe1,
        _, [oneN], [zeroN, oneN], ln0,
        hWf1, hExt1, rfl, rfl,
        fun n hn => by simp at hn; subst hn; exact hInOne,
        fun n hn => by simp at hn; rcases hn with rfl | rfl; exact hInZero; exact hInOne,
        fun _ => by dsimp [zeroN, oneN]; decide,
        ⟨by simp [oneN, zeroN, vk_raw_zero_val,
              vk_raw_one_val (st := st) (by have := hWf.2.2.1; omega), vkAlgChebSPair]⟩,
        fperm% hmTHide.val⟩
    rename_i ml ih hKGe1 hKLe stK sp sc oln hWfK hExtK hSpLen hScLen hSpIn hScIn hScTop hPairH hmL
    have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
    fguard => hKLtBv _
    · have hKLt : k.toNat < target.toNat := by omega
      have hSpN := vk_cyc_buf_carve_next (p := numsPtr + 90208#64) (k := 0) (cap := 33) (by decide)
        (by rw [show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero]; exact fperm% hmLHide.val)
      rw [show 32 * 0 = 0 by rfl, BitVec.add_zero] at hSpN
      obtain ⟨on00, on01, on02, on03, ⟨_, hKN1⟩, ⟨_, hKN2⟩, ⟨_, hKN3⟩, hmN0⟩ :=
        vk_cyc_numSlot_store_keep (p := numsPtr + 90208#64)
          (P := array64 (polysPtr + 832#64) [numsPtr + 90208#64, oln, 33#64, pn0]) zeroN
          (by dsimp [zeroN]; omega) (by dsimp [zeroN]; decide) (by dsimp [zeroN]; decide)
          (by dsimp [zeroN]; decide) (fperm% hSpN)
      have hLdNC0 := loadVal_array64 (i := 0) (by simp)
        (fperm% hmLHide.val : (array64 (polysPtr + 832#64) _ ⋆ _) ml)
      have hLdNC1 := loadVal_array64 (i := 0) (by simp) hKN1
      have hLdNC2 := loadVal_array64 (i := 0) (by simp) hKN2
      have hLdNC3 := loadVal_array64 (i := 0) (by simp) hKN3
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdNC0 hLdNC1
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdNC2 hLdNC3
      have hArrN0 := vk_cyc_num_to_arr1
        (fperm% hmN0 : (VkAlgNumAt (numsPtr + 90208#64) zeroN ⋆ _) _)
      have hZInK : VkAlgNumInArena stK zeroN :=
        vk_cyc_numInArena_zero hWfK hExtK.2.1
      have hmN0Hide : VkAlgHide _ := ⟨hArrN0⟩; clear hSpN hmN0 hKN1 hKN2 hKN3 hArrN0 hmLHide
      fsteps_straight; apply vkAlg_wp_load64 hLdNC0
      fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64 on00
      fsteps_straight; apply vkAlg_wp_load64 hLdNC1
      fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm on01
      fsteps_straight; apply vkAlg_wp_load64 hLdNC2
      fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm on02
      fsteps_straight; apply vkAlg_wp_load64 hLdNC3
      fsteps_straight; rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm on03; fsteps_straight
      -- Loop 1: copy s_cur[i] -> s_nxt[i+1]
      apply vk_cyc_shift_loop_wp hCopy (srcCap := 33) (dstCap := 33)
        (by omega) (by omega) (by decide) hScIn hScTop hZInK (fperm% hmN0Hide.val)
      intro sn ml1 hSnFull hSnIn hSnTop hSnVal hmSn
      clear hmN0Hide
      -- Loop 2: s_nxt[i] -= s_prev[i]
      apply vk_cyc_addsub_poly_loop_wp hCopy hAdd (flipBv := 1#64) (srcCap := 33) (dstCap := 33)
        hWfK (by omega) (by omega) hSpIn hSnIn hSnTop
        (fun rcA stA snE mA hRcA hNeA hWfA hExtKA hSnEL hmE => by
          have hP := vk_cyc_numBuf_to_words (cap := 33) (by omega)
            (fperm% hmE : (VkAlgNumArrayAt (numsPtr + 88096#64) sp ⋆
              VkAlgWordSlots (numsPtr + 88096#64 + BitVec.ofNat 64 (32 * sp.length))
                (4 * (33 - sp.length)) ⋆ _) mA)
          have hC := vk_cyc_numBuf_to_words (cap := 33) (by omega)
            (fperm% hP : (VkAlgNumArrayAt (numsPtr + 89152#64) sc ⋆
              VkAlgWordSlots (numsPtr + 89152#64 + BitVec.ofNat 64 (32 * sc.length))
                (4 * (33 - sc.length)) ⋆ _) mA)
          have hN := vk_cyc_numBuf_to_words (cap := 33) (by rw [hSnEL]; omega)
            (by rw [hSnEL]; exact (fperm% hC : (VkAlgNumArrayAt (numsPtr + 90208#64) snE ⋆
              VkAlgWordSlots (numsPtr + 90208#64 + BitVec.ofNat 64 (32 * sn.length))
                (4 * (33 - sn.length)) ⋆ _) mA))
          exact hQ rcA stA mA (vkAlg_statusOk_of_15 hRcA) hWfA
            (vkAlgArenaExtends_trans hExtK hExtKA) (fun h => absurd h hNeA)
            (fun _ => hCloseErr (fperm% hN)))
        (fperm% hmSn)
      intro st2 sn2 _ ml2 hWf2 hExtK2 hSn2Len hSn2In hSn2Top hSn2Val hmL2
      have hSpW := vk_cyc_numBuf_to_words (cap := 33) (by omega)
        (fperm% hmL2 : (VkAlgNumArrayAt (numsPtr + 88096#64) sp ⋆
          VkAlgWordSlots (numsPtr + 88096#64 + BitVec.ofNat 64 (32 * sp.length))
            (4 * (33 - sp.length)) ⋆ _) ml2)
      obtain ⟨hScIn2, _⟩ := vkAlgListNumInArena_extends hWfK hWf2 hExtK2 hScIn
      fsteps_straight
      -- Loop 3: copy s_cur -> s_prev
      apply vk_cyc_copy_poly_loop_wp hCopy (srcCap := 33) (dstCap := 33)
        (by omega) (by omega) hScIn2 hScTop (fperm% hSpW)
      intro sp' _ ml3 hSp'Full hSp'In _ hSp'Val hmSp'
      have hScW := vk_cyc_numBuf_to_words (cap := 33) (by omega)
        (fperm% hmSp' : (VkAlgNumArrayAt (numsPtr + 89152#64) sc ⋆
          VkAlgWordSlots (numsPtr + 89152#64 + BitVec.ofNat 64 (32 * sc.length))
            (4 * (33 - sc.length)) ⋆ _) ml3)
      fsteps_straight
      -- Loop 4: copy s_nxt -> s_cur
      apply vk_cyc_copy_poly_loop_wp hCopy (srcCap := 33) (dstCap := 33)
        (by omega) (by omega) hSn2In hSn2Top (fperm% hScW)
      intro sc' _ ml4 hSc'Full hSc'In hSc'Top hSc'Val hmSc'
      have hSnW := vk_cyc_numBuf_to_words (cap := 33) (by rw [hSn2Len]; omega)
        (by rw [hSn2Len]; exact (fperm% hmSc' : (VkAlgNumArrayAt (numsPtr + 90208#64) sn2 ⋆
          VkAlgWordSlots (numsPtr + 90208#64 + BitVec.ofNat 64 (32 * sn.length))
            (4 * (33 - sn.length)) ⋆ _) ml4))
      have hKAdd : (k + 1#64).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      fsteps_straight
      refine ih (k + 1#64, ()) _ (by change target.toNat - (k + 1#64).toNat < _; omega)
        ⟨by change 1 ≤ (k + 1#64).toNat; omega, by change (k + 1#64).toNat ≤ _; omega,
          st2, sp', sc', BitVec.ofNat 64 sn2.length, hWf2, vkAlgArenaExtends_trans hExtK hExtK2,
          by dsimp only; rw [hKAdd]; omega, by dsimp only; rw [hKAdd]; omega, hSp'In, hSc'In,
          hSc'Top, ⟨by
            rw [hKAdd, show k.toNat + 1 - 1 = (k.toNat - 1) + 1 by omega, vkAlgChebSPair,
              ← hPairH.val, hSp'Val, vkAlgNumVal_map_extends hWfK hWf2 hExtK2 hScIn, hSc'Val,
              hSn2Val, ite_eq_left (by decide), hSnVal, vk_raw_zero_val]⟩, fperm% hSnW⟩
    -- Post-loop: copy s_cur -> out_f, then if odd add s_prev
    have hKTgt : k.toNat = target.toNat := by omega
    have hFin := vk_raw_cheb_finish hdGe3 hTEq (hKTgt ▸ hPairH.val) hTGe1
    fsteps_straight; (try dsimp only)
    apply vk_cyc_copy_poly_loop_wp hCopy (srcCap := 33) (dstCap := outCap)
      (by unfold vkAlgMaxPoly1Len at hOutCapLe; omega) (by omega) hScIn hScTop
    · exact fperm% hmLHide.val
    intro oc _ ml5 hOcFull hOcIn hOcTop hOcVal hmOut
    clear hmLHide
    fsteps_straight
    apply wp_join_group (ts := [i64]) (P := fun (_, ()) mFin =>
      ∃ (stF : VkAlgArenaState) (outCs : List VkAlgNumModel),
        stF.Wf ∧ st.Extends stF ∧ outCs.length = sc.length ∧
        (∀ n ∈ outCs, VkAlgNumInArena stF n) ∧
        (∀ h : 0 < outCs.length, 0 < (outCs[outCs.length - 1]'(by omega)).len) ∧
        outCs.map (vkAlgNumVal stF.limbs) = vkAlgCycloRawPoly dBv.toNat ∧
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stF ⋆ VkAlgWordSlots tmpPtr 48 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         array64 outPtr [outCPtr, BitVec.ofNat 64 outCs.length, BitVec.ofNat 64 outCap, outPad] ⋆
         VkAlgNumArrayAt outCPtr outCs ⋆
         VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * outCs.length))
           (4 * (outCap - outCs.length)) ⋆
         array64 (polysPtr + 768#64)
           [numsPtr + 88096#64, BitVec.ofNat 64 sp.length, 33#64, pp0] ⋆
         VkAlgNumArrayAt (numsPtr + 88096#64) sp ⋆
         VkAlgWordSlots (numsPtr + 88096#64 + BitVec.ofNat 64 (32 * sp.length))
           (4 * (33 - sp.length)) ⋆
         array64 (polysPtr + 800#64)
           [numsPtr + 89152#64, BitVec.ofNat 64 sc.length, 33#64, pc0] ⋆
         VkAlgNumArrayAt (numsPtr + 89152#64) sc ⋆
         VkAlgWordSlots (numsPtr + 89152#64 + BitVec.ofNat 64 (32 * sc.length))
           (4 * (33 - sc.length)) ⋆
         array64 (polysPtr + 832#64) [numsPtr + 90208#64, oln, 33#64, pn0] ⋆
         VkAlgWordSlots (numsPtr + 90208#64) 132 ⋆ Eq mR) mFin)
    · rintro _Jf ⟨_, ⟨⟩⟩ mFin ⟨stF, outCs, hWfF, hExtF, hOutLen, hOutIn, hOutTop, hOutVal, hmFin⟩
      have hP := vk_cyc_numBuf_to_words (cap := 33) (by omega)
        (fperm% hmFin : (VkAlgNumArrayAt (numsPtr + 88096#64) sp ⋆
          VkAlgWordSlots (numsPtr + 88096#64 + BitVec.ofNat 64 (32 * sp.length))
            (4 * (33 - sp.length)) ⋆ _) mFin)
      have hC := vk_cyc_numBuf_to_words (cap := 33) (by omega)
        (fperm% hP : (VkAlgNumArrayAt (numsPtr + 89152#64) sc ⋆
          VkAlgWordSlots (numsPtr + 89152#64 + BitVec.ofNat 64 (32 * sc.length))
            (4 * (33 - sc.length)) ⋆ _) mFin)
      have hW := vk_raw_close_3hdrs (fperm% hC)
      have hOut := vk_cyc_poly1BufAt_close (by omega) hOutCapLe hOutIn hOutTop (fperm% hW)
      have hP16 := vkAlg_prefix16_close12 (fperm% (vk_cyc_limbs_to_prefix12 (fperm% hOut)))
      fsteps_straight
      exact hQ 1#64 stF mFin vkAlg_statusOk_1 hWfF hExtF
        (fun _ => ⟨outCs, hOutVal,
          fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hP16 : (_ ⋆ Eq mR) mFin))⟩)
        (fun h => absurd rfl h)
    intro Jf hJf
    fguard => hOd2 hEv2
    · fsteps_straight
      apply vk_cyc_addsub_poly_loop_wp hCopy hAdd (flipBv := 0#64) (srcCap := 33) (dstCap := outCap)
        hWfK (by omega) (by omega) hSpIn hOcIn hOcTop
        (fun rcB stB ocE mB hRcB hNeB hWfB hExtKB hOcEL hmE => by
          have hO := vk_cyc_numBuf_to_words (cap := outCap)
            (by unfold vkAlgMaxPoly1Len at hOutCapLe; rw [hOcEL]; omega)
            (by rw [hOcEL]; exact (fperm% hmE : (VkAlgNumArrayAt outCPtr ocE ⋆
              VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * oc.length))
                (4 * (outCap - oc.length)) ⋆ _) mB))
          have hP := vk_cyc_numBuf_to_words (cap := 33) (by omega)
            (fperm% hO : (VkAlgNumArrayAt (numsPtr + 88096#64) sp ⋆
              VkAlgWordSlots (numsPtr + 88096#64 + BitVec.ofNat 64 (32 * sp.length))
                (4 * (33 - sp.length)) ⋆ _) mB)
          have hC := vk_cyc_numBuf_to_words (cap := 33) (by omega)
            (fperm% hP : (VkAlgNumArrayAt (numsPtr + 89152#64) sc ⋆
              VkAlgWordSlots (numsPtr + 89152#64 + BitVec.ofNat 64 (32 * sc.length))
                (4 * (33 - sc.length)) ⋆ _) mB)
          have hW := vk_raw_close_3hdrs (fperm% hC)
          have hOut := vk_cyc_poly1BufSlot_close hOutCapLe
            (fperm% hW : (array64 outPtr _ ⋆ VkAlgWordSlots outCPtr (4 * outCap) ⋆ _) mB)
          have hP16 := vkAlg_prefix16_close12 (fperm% (vk_cyc_limbs_to_prefix12 (fperm% hOut)))
          exact hQ rcB stB mB (vkAlg_statusOk_of_15 hRcB) hWfB
            (vkAlgArenaExtends_trans hExtK hExtKB) (fun h => absurd h hNeB)
            (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hP16 : (_ ⋆ Eq mR) mB))))
        (fperm% hmOut)
      intro st6 oc6 _ ml6 hWf6 hExtK6 hOc6Len hOc6In hOc6Top hOc6Val hmL6
      have hOutOd : oc6.map (vkAlgNumVal st6.limbs) = vkAlgCycloRawPoly dBv.toNat := by
        rw [hOc6Val, ite_eq_right (by decide), hOcVal]
        exact hFin.2 (vk_raw_odd_mod (by rw [hOd2]; decide))
      fsteps_straight
      exact hJf (_, ()) ml6 ⟨st6, oc6, hWf6, vkAlgArenaExtends_trans hExtK hExtK6,
        by omega, hOc6In, hOc6Top, hOutOd, by rw [← hOc6Len] at hmL6; exact fperm% hmL6⟩
    · fsteps_straight
      have hEvMod : dBv.toNat % 2 = 0 := by
        cases h : dBv.toNat % 2 with
        | zero => rfl
        | succ k =>
          exfalso; apply hEv2; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
          omega
      exact hJf (_, ()) _ ⟨stK, oc, hWfK, hExtK, hOcFull, hOcIn, hOcTop,
        by rw [hOcVal]; exact hFin.1 hEvMod, fperm% hmOut⟩
  intro Jt hJt
  fguard => hEv hOd
  · obtain ⟨h1, h2, h3⟩ := vk_raw_target_even hdGe3 hdLe32 hEv
    fsteps_straight; exact hJt (_, ()) _ ⟨h1, h2, h3, fperm% hmInitHide.val⟩
  · obtain ⟨h1, h2, h3⟩ := vk_raw_target_odd hdGe3 hdLe32 hOd
    fsteps_straight; exact hJt (_, ()) _ ⟨h1, h2, h3, fperm% hmInitHide.val⟩

#assert_std3 brep_vkalg_build_cyclo_raw_wp

/-! ## 3. Function 24b: `brep_vkalg_bisect_sqrt_bound_wp` -/

private theorem vk_bsq_close_err {arenaPtr limbsPtr tmpPtr outPtr ratsPtr : BitVec 64}
    {st' : VkAlgArenaState} {mR m' : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
           VkAlgRatSlot outPtr ⋆
           VkAlgRatSlot (ratsPtr + 128#64) ⋆ VkAlgRatSlot (ratsPtr + 192#64) ⋆
           VkAlgRatSlot (ratsPtr + 960#64) ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatSlot outPtr ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 15)) 8 ⋆ R) m' := by
  have h16 := vkAlg_prefix16_close12 (fperm% hm)
  have hJ23 := vkAlgWordSlots_join_sep (base := ratsPtr + 128#64) (n := 16) 8 (by decide)
    (by rw [show ratsPtr + 128#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 192#64 by
          rw [BitVec.add_assoc]; rfl, show 16 - 8 = 8 by decide]
        exact fperm% [VkAlgRatSlot] h16)
  exact fperm% [VkAlgRatSlot] (vkAlg_sep_eq_to_pred hRm (fperm% hJ23 : (_ ⋆ Eq mR) m'))

private theorem vk_bsq_close_ok {arenaPtr limbsPtr tmpPtr outPtr ratsPtr : BitVec 64}
    {st' : VkAlgArenaState} {res : VkAlgRatModel} {mR m' : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
           VkAlgRatAt outPtr res ⋆
           VkAlgRatSlot (ratsPtr + 128#64) ⋆ VkAlgRatSlot (ratsPtr + 192#64) ⋆
           VkAlgRatSlot (ratsPtr + 960#64) ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatAt outPtr res ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 15)) 8 ⋆ R) m' := by
  have h16 := vkAlg_prefix16_close12 (fperm% hm)
  have hJ23 := vkAlgWordSlots_join_sep (base := ratsPtr + 128#64) (n := 16) 8 (by decide)
    (by rw [show ratsPtr + 128#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 192#64 by
          rw [BitVec.add_assoc]; rfl, show 16 - 8 = 8 by decide]
        exact fperm% [VkAlgRatSlot] h16)
  exact fperm% [VkAlgRatSlot] (vkAlg_sep_eq_to_pred hRm (fperm% hJ23 : (_ ⋆ Eq mR) m'))

private theorem vk_bsq_rat_sq {n d : Int} (hd : 0 < d) :
    vkAlgRatToReal ⟨n * n, d * d⟩ = vkAlgRatToReal ⟨n, d⟩ * vkAlgRatToReal ⟨n, d⟩ := by
  unfold vkAlgRatToReal
  rw [vkAlg_ofInt_mul, vkAlg_ofInt_mul, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  have hdNe : CReal.ofRat (d : Rat) ≠ 0 := (vkAlg_ofInt_pos hd).2.symm
  have hddNe : CReal.ofRat (d : Rat) * CReal.ofRat (d : Rat) ≠ 0 := fun h0 =>
    (CReal.mul_eq_zero_iff.mp h0).elim hdNe hdNe
  have hmul : (CReal.ofRat (d : Rat) * CReal.ofRat (d : Rat)) *
      ((CReal.ofRat (d : Rat))⁻¹ * (CReal.ofRat (d : Rat))⁻¹) = (1 : CReal) := by
    rw [CReal.mul_assoc, ← CReal.mul_assoc (CReal.ofRat (d : Rat)) (CReal.ofRat (d : Rat))⁻¹,
      CReal.mul_inv_cancel hdNe, CReal.one_mul, CReal.mul_inv_cancel hdNe]
  have hInv : (CReal.ofRat (d : Rat) * CReal.ofRat (d : Rat))⁻¹ =
      (CReal.ofRat (d : Rat))⁻¹ * (CReal.ofRat (d : Rat))⁻¹ := by
    have h1 := congrArg ((CReal.ofRat (d : Rat) * CReal.ofRat (d : Rat))⁻¹ * ·) hmul
    rw [← CReal.mul_assoc, CReal.mul_comm _ (CReal.ofRat (d : Rat) * CReal.ofRat (d : Rat)),
      CReal.mul_inv_cancel hddNe, CReal.one_mul, CReal.mul_one] at h1
    exact h1.symm
  rw [hInv]
  calc CReal.ofRat (n : Rat) * CReal.ofRat (n : Rat) *
        ((CReal.ofRat (d : Rat))⁻¹ * (CReal.ofRat (d : Rat))⁻¹)
    _ = CReal.ofRat (n : Rat) * (CReal.ofRat (n : Rat) *
        ((CReal.ofRat (d : Rat))⁻¹ * (CReal.ofRat (d : Rat))⁻¹)) := CReal.mul_assoc ..
    _ = CReal.ofRat (n : Rat) * ((CReal.ofRat (n : Rat) * (CReal.ofRat (d : Rat))⁻¹) *
        (CReal.ofRat (d : Rat))⁻¹) := by rw [CReal.mul_assoc]
    _ = CReal.ofRat (n : Rat) * (((CReal.ofRat (d : Rat))⁻¹ * CReal.ofRat (n : Rat)) *
        (CReal.ofRat (d : Rat))⁻¹) := by
          rw [CReal.mul_comm (CReal.ofRat (n : Rat)) (CReal.ofRat (d : Rat))⁻¹]
    _ = CReal.ofRat (n : Rat) * ((CReal.ofRat (d : Rat))⁻¹ *
        (CReal.ofRat (n : Rat) * (CReal.ofRat (d : Rat))⁻¹)) := by rw [CReal.mul_assoc]
    _ = (CReal.ofRat (n : Rat) * (CReal.ofRat (d : Rat))⁻¹) *
        (CReal.ofRat (n : Rat) * (CReal.ofRat (d : Rat))⁻¹) := (CReal.mul_assoc ..).symm

private def VkBsqInv (tR : CReal) (lo hi : VkAlgRat) (k : Nat) : Prop :=
  lo.den = hi.den ∧
  (0 : CReal) ≤ vkAlgRatToReal lo ∧
  vkAlgRatToReal lo ≤ vkAlgRatToReal hi ∧
  vkAlgRatToReal hi ≤ (1 : CReal) ∧
  vkAlgRatToReal hi - vkAlgRatToReal lo ≤ (1 : CReal) / vkAlgRealPow (2 : CReal) k ∧
  ((0 : CReal) ≤ tR → tR ≤ (1 : CReal) →
    vkAlgRatToReal lo * vkAlgRatToReal lo ≤ tR ∧ tR ≤ vkAlgRatToReal hi * vkAlgRatToReal hi)

private theorem vk_bsq_inv_init (tR : CReal) : VkBsqInv tR ⟨0, 1⟩ ⟨1, 1⟩ 0 := by
  have h0 : vkAlgRatToReal ⟨0, 1⟩ = (0 : CReal) := by
    unfold vkAlgRatToReal; change (0 : CReal) / (1 : CReal) = (0 : CReal)
    rw [CReal.div_eq_mul_inv, CReal.zero_mul]
  have h1 : vkAlgRatToReal ⟨1, 1⟩ = (1 : CReal) := by
    unfold vkAlgRatToReal; change (1 : CReal) / (1 : CReal) = (1 : CReal)
    rw [CReal.div_eq_mul_inv, CReal.one_mul, vkAlg_inv_one]
  refine ⟨rfl, h0 ▸ CReal.le_refl _, h0 ▸ h1 ▸ vkAlg_zero_lt_one.1, h1 ▸ CReal.le_refl _, ?_, ?_⟩
  · rw [h0, h1, CReal.sub_zero]; change (1 : CReal) ≤ (1 : CReal) / (1 : CReal)
    rw [CReal.div_eq_mul_inv, vkAlg_inv_one, CReal.mul_one]; exact CReal.le_refl _
  · intro ht0 ht1; rw [h0, h1, CReal.zero_mul, CReal.mul_one]; exact ⟨ht0, ht1⟩

private theorem vk_bsq_cmp_sq {mid tgt : VkAlgRat} (hMidV : mid.Valid) (hTgtV : tgt.Valid) :
    let d := mid.num * mid.num * tgt.den - tgt.num * (mid.den * mid.den)
    (vkAlgIntSign d = 0 → vkAlgRatToReal mid * vkAlgRatToReal mid = vkAlgRatToReal tgt) ∧
    (vkAlgIntSign d < 0 → vkAlgRatToReal mid * vkAlgRatToReal mid ≤ vkAlgRatToReal tgt) ∧
    (0 < vkAlgIntSign d → vkAlgRatToReal tgt ≤ vkAlgRatToReal mid * vkAlgRatToReal mid) := by
  intro d
  have hSqV : (⟨mid.num * mid.num, mid.den * mid.den⟩ : VkAlgRat).Valid :=
    Int.mul_pos hMidV hMidV
  have hCmp : vkAlgRatCmp ⟨mid.num * mid.num, mid.den * mid.den⟩ tgt = vkAlgIntSign d := rfl
  have hSq := vk_bsq_rat_sq (n := mid.num) hMidV
  refine ⟨fun h0 => ?_, fun hlt => ?_, fun hgt => ?_⟩
  · rw [← hSq]; exact vkReal_ratCmp_eq_real hSqV hTgtV (hCmp.trans h0)
  · have h1 : vkAlgIntSign d = -1 := by rcases vk_intSign_cases d with h | h | h <;> omega
    rw [← hSq]; exact (vkReal_ratCmp_lt_real hSqV hTgtV (hCmp.trans h1)).1
  · have h1 : vkAlgIntSign d = 1 := by rcases vk_intSign_cases d with h | h | h <;> omega
    rw [← hSq]; exact (vkReal_ratCmp_gt_real hSqV hTgtV (hCmp.trans h1)).1

private theorem vk_bsq_upd_branch_wp {Γ : Env}
    (hCopyNum : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr ratsPtr dstCopyPtr dstDblPtr : BitVec 64}
    {st6 : VkAlgArenaState} {rCopy rDbl midR : VkAlgRatModel}
    {R : Mem 64 → Prop} {m6 : Mem 64} {Q : Post [i64]} {X : XPost} {J : Cont [i64]} {hc : _}
    (hWf6 : st6.Wf) (hDblIn6 : VkAlgRatInArena st6 rDbl) (hMidIn6 : VkAlgRatInArena st6 midR)
    (hm6 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st6 ⋆ VkAlgNumSlot (tmpPtr + 384#64) ⋆
      VkAlgRatAt dstCopyPtr rCopy ⋆ VkAlgRatAt dstDblPtr rDbl ⋆
      VkAlgRatAt (ratsPtr + 960#64) midR ⋆ R) m6)
    (hErr : ∀ (st8 : VkAlgArenaState) (m8 : Mem 64),
      st8.Wf → st6.Extends st8 →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st8 ⋆ VkAlgNumSlot (tmpPtr + 384#64) ⋆
       VkAlgRatSlot dstCopyPtr ⋆ VkAlgRatSlot dstDblPtr ⋆
       VkAlgRatSlot (ratsPtr + 960#64) ⋆ R) m8 →
      Q (5#64, ()) m8)
    (hJ : ∀ (st8 : VkAlgArenaState) (rDbl' : VkAlgRatModel) (m10 : Mem 64),
      st8.Wf → st6.Extends st8 →
      VkAlgRatInArena st8 ⟨{ midR.num with pad := 0 }, { midR.den with pad := 0 }⟩ →
      VkAlgRatInArena st8 rDbl' →
      vkAlgNumVal st8.limbs rDbl'.num =
        vkAlgNumVal st6.limbs rDbl.num + vkAlgNumVal st6.limbs rDbl.num ∧
      rDbl'.den = { midR.den with pad := 0 } →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st8 ⋆ VkAlgNumSlot (tmpPtr + 384#64) ⋆
       VkAlgRatAt dstCopyPtr ⟨{ midR.num with pad := 0 }, { midR.den with pad := 0 }⟩ ⋆
       VkAlgRatAt dstDblPtr rDbl' ⋆ VkAlgRatSlot (ratsPtr + 960#64) ⋆ R) m10 →
      wp Γ Q X (Expr.jump J (Arg.var 1#64, ())) m10) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
         (Arg.var dstCopyPtr, Arg.var (ratsPtr + 960#64), ()) fun _ =>
       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p1 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.var p1.fst) (Arg.imm 32)) fun p2 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p2.fst)) fun p3 =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
         (Arg.var arenaPtr, Arg.var dstDblPtr, Arg.var dstDblPtr, Arg.imm 0, Arg.var p3.fst, ())
         fun rc8 =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc8.fst) (Arg.imm 1)) fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc8.fst, ()))
         (Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p4 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p4.fst) (Arg.imm 32)) fun p5 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p5.fst)) fun p6 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
            (Arg.var dstDblPtr, Arg.var p6.fst, ()) fun _ =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var dstDblPtr) (Arg.imm 32)) fun p7 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 960#64)) (Arg.imm 32)) fun p8 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
            (Arg.var p7.fst, Arg.var p8.fst, ()) fun _ =>
          Expr.jump J (Arg.var rc8.fst, ()))) m6 := by
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hm6Cp := vkAlgRatAt_to_slot_sep (fperm% hm6 : (VkAlgRatAt dstCopyPtr rCopy ⋆ _) m6)
  fsteps_straight
  apply wp_call_of_spec; apply hCopyRat; dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]
  refine ⟨midR, _, fperm% hm6Cp, fun mF hmF =>
    vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) mF), ?_⟩
  intro m7 hm7
  fsteps_straight; rw [hI12]
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st6, rDbl.num, rDbl.num, _, hDblIn6.1, hDblIn6.1, fperm% hm7,
    fun mF hmF => ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt dstDblPtr rDbl ⋆ _) mF)).1,
      (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt dstDblPtr rDbl ⋆ _) mF)).1⟩, ?_⟩
  intro rc8 st8 m8 hRc8 hWf8 hExt8 h8Ok h8Err
  fguard => hNe8 hEq8
  · fsteps_straight
    have h5 := vkAlg_bv64_rc5_of_15 hRc8 hNe8
    have hA := vkAlgRatAt_to_slot_sep
      (fperm% (h8Err h5) : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) m8)
    have hB := vkAlgRatAt_to_slot_sep (fperm% hA : (VkAlgRatAt dstCopyPtr _ ⋆ _) m8)
    have hC := vkAlgRatAt_to_slot_sep (fperm% hB : (VkAlgRatAt dstDblPtr rDbl ⋆ _) m8)
    rw [h5]; exact hErr st8 m8 hWf8 hExt8 (fperm% hC)
  obtain ⟨dblN', hInDblN', hValDblN', hm8⟩ := h8Ok hEq8
  have hm8Sp := vk_cyc_ratAt_split (fperm% hm8 : (VkAlgRatAt dstDblPtr rDbl ⋆ _) m8)
  have hm8S0 := vkAlgNumAt_to_slot_sep (fperm% hm8Sp : (VkAlgNumAt dstDblPtr rDbl.num ⋆ _) m8)
  fsteps_straight; rw [hI12]
  apply wp_call_of_spec; apply hCopyNum; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨dblN', _, fperm% hm8S0, fun mF hmF =>
    vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) dblN' ⋆ _) mF), ?_⟩
  intro m9 hm9
  have hm9S1 := vkAlgNumAt_to_slot_sep
    (fperm% hm9 : (VkAlgNumAt (dstDblPtr + 32#64) rDbl.den ⋆ _) m9)
  fsteps_straight
  apply wp_call_of_spec; apply hCopyNum; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨midR.den, _, fperm% hm9S1, fun mF hmF =>
    (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) mF)).2, ?_⟩
  intro m10 hm10
  have s12 := vkAlgNumAt_to_slot_sep (fperm% hm10 : (VkAlgNumAt (tmpPtr + 384#64) dblN' ⋆ _) m10)
  have hMidS := vkAlgRatAt_to_slot_sep (fperm% s12 : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) m10)
  have hDblJ := vk_cyc_ratAt_join (fperm% hMidS :
    (VkAlgNumAt dstDblPtr _ ⋆ VkAlgNumAt (dstDblPtr + 32#64) _ ⋆ _) m10)
  obtain ⟨hMidIn8, _⟩ := vkAlgRatInArena_extends hWf6 hWf8 hExt8 hMidIn6
  rw [hEq8]
  exact hJ st8 ⟨{ dblN' with pad := 0 }, { midR.den with pad := 0 }⟩ m10 hWf8 hExt8
    (vkAlgRatInArena_zeroPad hMidIn8)
    ⟨vkAlgNumInArena_zeroPad hInDblN', vkAlgNumInArena_zeroPad hMidIn8.2.1,
     hMidIn8.2.2.1, hMidIn8.2.2.2⟩
    ⟨by rw [vkAlgNumVal_zeroPad, hValDblN', vk_cyc_add0_eq], rfl⟩ (fperm% hDblJ)

private theorem vk_bsq_mid_and_diff {st stL st1 st2 st3 st4 st5 st6 : VkAlgArenaState}
    {tgt lo hi : VkAlgRatModel} {midN midD t12 t13 t14 t15 : VkAlgNumModel}
    (hWf : st.Wf) (hWfL : stL.Wf) (hWf1 : st1.Wf) (hWf2 : st2.Wf)
    (hWf3 : st3.Wf) (hWf4 : st4.Wf) (hWf5 : st5.Wf) (hWf6 : st6.Wf)
    (hExt04 : st.Extends st4) (hExt05 : st.Extends st5)
    (hExt1 : stL.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (hExt4 : st3.Extends st4) (hExt5 : st4.Extends st5) (hExt6 : st5.Extends st6)
    (hExt26 : st2.Extends st6)
    (hTgtIn : VkAlgRatInArena st tgt) (hLoIn : VkAlgRatInArena stL lo)
    (hInMidN : VkAlgNumInArena st1 midN) (hMidIn2 : VkAlgRatInArena st2 ⟨midN, midD⟩)
    (hInT12 : VkAlgNumInArena st3 t12) (hInT13 : VkAlgNumInArena st4 t13)
    (hInT14 : VkAlgNumInArena st5 t14)
    (hDenEq : vkAlgNumVal stL.limbs lo.den = vkAlgNumVal stL.limbs hi.den)
    (hValMidN : vkAlgNumVal st1.limbs midN =
      if (0 : BitVec 64).toNat % 2 = 1 then
        vkAlgNumVal stL.limbs lo.num - vkAlgNumVal stL.limbs hi.num
      else vkAlgNumVal stL.limbs lo.num + vkAlgNumVal stL.limbs hi.num)
    (hValMidD : vkAlgNumVal st2.limbs midD =
      if (0 : BitVec 64).toNat % 2 = 1 then
        vkAlgNumVal st1.limbs lo.den - vkAlgNumVal st1.limbs lo.den
      else vkAlgNumVal st1.limbs lo.den + vkAlgNumVal st1.limbs lo.den)
    (hValT12 : vkAlgNumVal st3.limbs t12 =
      vkAlgNumVal st2.limbs midN * vkAlgNumVal st2.limbs midN)
    (hValT13 : vkAlgNumVal st4.limbs t13 =
      vkAlgNumVal st3.limbs midD * vkAlgNumVal st3.limbs midD)
    (hValT14 : vkAlgNumVal st5.limbs t14 =
      vkAlgNumVal st4.limbs t12 * vkAlgNumVal st4.limbs tgt.den)
    (hValT15 : vkAlgNumVal st6.limbs t15 =
      vkAlgNumVal st5.limbs tgt.num * vkAlgNumVal st5.limbs t13) :
    vkAlgRatToReal ((⟨midN, midD⟩ : VkAlgRatModel).toRat st6.limbs) =
      (vkAlgRatToReal (lo.toRat stL.limbs) + vkAlgRatToReal (hi.toRat stL.limbs)) / (2 : CReal) ∧
    vkAlgNumVal st6.limbs t14 - vkAlgNumVal st6.limbs t15 =
      ((⟨midN, midD⟩ : VkAlgRatModel).toRat st6.limbs).num *
        ((⟨midN, midD⟩ : VkAlgRatModel).toRat st6.limbs).num * (tgt.toRat st.limbs).den -
      (tgt.toRat st.limbs).num * (((⟨midN, midD⟩ : VkAlgRatModel).toRat st6.limbs).den *
        ((⟨midN, midD⟩ : VkAlgRatModel).toRat st6.limbs).den) := by
  have hM6 := vkReal_rat_extends hWf2 hWf6 hExt26 hMidIn2
  constructor
  · rw [hM6]
    have hN2 : vkAlgNumVal st2.limbs midN =
        vkAlgNumVal stL.limbs lo.num + vkAlgNumVal stL.limbs hi.num := by
      rw [(vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInMidN).2, hValMidN, vk_cyc_add0_eq]
    have hD2 : vkAlgNumVal st2.limbs midD =
        vkAlgNumVal stL.limbs lo.den + vkAlgNumVal stL.limbs lo.den := by
      rw [hValMidD, vk_cyc_add0_eq, (vkAlgNumInArena_extends hWfL hWf1 hExt1 hLoIn.2.1).2]
    have hDPos : 0 < vkAlgNumVal stL.limbs lo.den := vkReal_rat_valid hLoIn
    have hR : (⟨midN, midD⟩ : VkAlgRatModel).toRat st2.limbs =
        ⟨vkAlgNumVal stL.limbs lo.num + vkAlgNumVal stL.limbs hi.num,
         vkAlgNumVal stL.limbs lo.den + vkAlgNumVal stL.limbs lo.den⟩ := by
      unfold VkAlgRatModel.toRat; rw [hN2, hD2]
    rw [hR, vkReal_mid_val hDPos]; unfold VkAlgRatModel.toRat; rw [hDenEq]
  · have hMD3 := (vkAlgNumInArena_extends hWf2 hWf3 hExt3 hMidIn2.2.1).2
    have h14 : vkAlgNumVal st6.limbs t14 =
        vkAlgNumVal st2.limbs midN * vkAlgNumVal st2.limbs midN *
          vkAlgNumVal st.limbs tgt.den := by
      rw [(vkAlgNumInArena_extends hWf5 hWf6 hExt6 hInT14).2, hValT14,
        (vkAlgNumInArena_extends hWf3 hWf4 hExt4 hInT12).2, hValT12,
        (vkAlgNumInArena_extends hWf hWf4 hExt04 hTgtIn.2.1).2]
    have h15 : vkAlgNumVal st6.limbs t15 =
        vkAlgNumVal st.limbs tgt.num *
          (vkAlgNumVal st2.limbs midD * vkAlgNumVal st2.limbs midD) := by
      rw [hValT15, (vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInT13).2, hValT13, hMD3,
        (vkAlgNumInArena_extends hWf hWf5 hExt05 hTgtIn.1).2]
    rw [h14, h15, hM6]; rfl

private theorem vk_bsq_dbl_rat_eq {stL st1 st2 st6 st8 : VkAlgArenaState}
    {lo q q' : VkAlgRatModel} {midD : VkAlgNumModel}
    (hWfL : stL.Wf) (hWf1 : st1.Wf) (hWf2 : st2.Wf) (hWf6 : st6.Wf) (hWf8 : st8.Wf)
    (hExt1 : stL.Extends st1) (hExtL6 : stL.Extends st6) (hExt28 : st2.Extends st8)
    (hLoIn : VkAlgRatInArena stL lo) (hQIn : VkAlgRatInArena stL q)
    (hInMidD : VkAlgNumInArena st2 midD)
    (hDenEq : vkAlgNumVal stL.limbs lo.den = vkAlgNumVal stL.limbs q.den)
    (hValMidD : vkAlgNumVal st2.limbs midD =
      if (0 : BitVec 64).toNat % 2 = 1 then
        vkAlgNumVal st1.limbs lo.den - vkAlgNumVal st1.limbs lo.den
      else vkAlgNumVal st1.limbs lo.den + vkAlgNumVal st1.limbs lo.den)
    (hDbl : vkAlgNumVal st8.limbs q'.num =
      vkAlgNumVal st6.limbs q.num + vkAlgNumVal st6.limbs q.num ∧
      q'.den = { midD with pad := 0 }) :
    vkAlgRatToReal (q'.toRat st8.limbs) = vkAlgRatToReal (q.toRat stL.limbs) := by
  have hD2 : vkAlgNumVal st8.limbs q'.den =
      vkAlgNumVal stL.limbs q.den + vkAlgNumVal stL.limbs q.den := by
    rw [hDbl.2, vkAlgNumVal_zeroPad, (vkAlgNumInArena_extends hWf2 hWf8 hExt28 hInMidD).2,
      hValMidD, vk_cyc_add0_eq, (vkAlgNumInArena_extends hWfL hWf1 hExt1 hLoIn.2.1).2, hDenEq]
  have hN2 : vkAlgNumVal st8.limbs q'.num =
      vkAlgNumVal stL.limbs q.num + vkAlgNumVal stL.limbs q.num := by
    rw [hDbl.1, (vkAlgNumInArena_extends hWfL hWf6 hExtL6 hQIn.1).2]
  unfold VkAlgRatModel.toRat; rw [hN2, hD2]; exact vkReal_rat_dbl_eq (vkReal_rat_valid hQIn)

public theorem brep_vkalg_bisect_sqrt_bound_wp (Γ : Env)
    (hCopyNum : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hCmp : Γ.Has "brep_vkalg_bi_cmp" brepVkAlgBiCmpSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec) :
    ∀ xs m Q X, brepVkAlgBisectSqrtBoundSpec xs m Q X →
      Func.wp Γ brep_vkalg_bisect_sqrt_bound.body xs m Q X := by
  dsimp [brep_vkalg_bisect_sqrt_bound]
  rintro ⟨arenaPtr, tgtPtr, upBv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
      st, tgt, R, hTgtIn, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRatSlot outPtr ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 15)) 8) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRatSlot outPtr ⋆
      VkAlgWordSlots (ratsPtr + 128#64) 16 ⋆ VkAlgRatSlot (ratsPtr + 960#64) ⋆ Eq mR) m :=
    fperm% [VkAlgRatSlot] (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hTgtRoR, hScrRoR⟩ := hRoR mR hRm
  have hP12 := vkAlg_prefix16_open12 (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  have hSp23 := vkAlgWordSlots_split_sep (base := ratsPtr + 128#64) (n := 16) 8 (by decide)
    (fperm% hP12 : (VkAlgWordSlots (ratsPtr + 128#64) 16 ⋆ _) m)
  rw [show ratsPtr + 128#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 192#64 by
    rw [BitVec.add_assoc]; rfl, show 16 - 8 = 8 by decide] at hSp23
  have hLimbs0 := vk_cyc_prefix12_to_limbs (fperm% hSp23 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hLimbs0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨hLdLP0, hLdLen0, hLdCap0, _⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hR2 := vkAlg_bv64_idx64_k (k := 2#64) (c := 128#64)
  have hR3 := vkAlg_bv64_idx64_k (k := 3#64) (c := 192#64)
  have hR15 := vkAlg_bv64_idx64_k (k := 15#64) (c := 960#64)
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hI15 := vkAlg_bv64_idx32_k (k := 15#64) (c := 480#64)
  have hm0Hide : VkAlgHide _ := ⟨hm0⟩
  have hLimbsHide : VkAlgHide _ := ⟨hLimbs0⟩
  clear hm0 hmEq0 hP12 hSp23 hLimbs0 hmAr0
  unfold Func.wp brep_vkalg_bisect_sqrt_bound_body
  fsteps_straight; apply vkAlg_wp_load64 hLdLen0
  fsteps_straight; apply vkAlg_wp_load64 hLdCap0; fguard => _ hNotUlt
  · fsteps_straight
    exact hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm0Hide.val)
  have hFit1 := vk_cyc_fit_of_bv_ge hWf hNotUlt
  obtain ⟨hWf1, hExt1, hInOne, hAdd1, okL1, okLen1, hm1⟩ :=
    vkAlg_arena_store1_steps (v := 1) hWf hFit1 (by decide) (by decide)
      (fperm% hLimbsHide.val : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hLen0 := hWf.1; have hCap0 := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  let lo0 : VkAlgRatModel := ⟨⟨st.len, 0, 0, 0⟩, ⟨st.len, 1, 0, 0⟩⟩
  let hi0 : VkAlgRatModel := ⟨⟨st.len, 1, 0, 0⟩, ⟨st.len, 1, 0, 0⟩⟩
  have hLo0In : VkAlgRatInArena ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩ lo0 :=
    ⟨vk_cyc_numInArena_zero hWf1 (by dsimp; omega), hInOne, by dsimp [lo0]; decide, rfl⟩
  have hHi0In : VkAlgRatInArena ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩ hi0 :=
    ⟨hInOne, hInOne, by dsimp [hi0]; decide, rfl⟩
  have hScrRo1 := vkAlgScratchHdrRoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) _) hScrRoR
  have hSpLo :=
    vkAlgRatSlot_split (fperm% [VkAlgRatSlot] hm1 : (VkAlgRatSlot (ratsPtr + 128#64) ⋆ _) _)
  have hSpHi :=
    vkAlgRatSlot_split (fperm% [VkAlgRatSlot] hSpLo : (VkAlgRatSlot (ratsPtr + 192#64) ⋆ _) _)
  obtain ⟨ol0, ol1, ol2, ol3, hmL0⟩ := vkAlgNumSlot_store lo0.num (by dsimp [lo0]; omega)
    (by dsimp [lo0]; decide) (by dsimp [lo0]; decide) (by dsimp [lo0]; decide)
    (fperm% hSpHi : (VkAlgNumSlot (ratsPtr + 128#64) ⋆ _) _)
  obtain ⟨old0, old1, old2, old3, hmL1⟩ := vkAlgNumSlot_store lo0.den (by dsimp [lo0]; omega)
    (by dsimp [lo0]; decide) (by dsimp [lo0]; decide) (by dsimp [lo0]; decide)
    (fperm% hmL0 : (VkAlgNumSlot (ratsPtr + 128#64 + 32#64) ⋆ _) _)
  obtain ⟨oh0, oh1, oh2, oh3, hmH0⟩ := vkAlgNumSlot_store hi0.num (by dsimp [hi0]; omega)
    (by dsimp [hi0]; decide) (by dsimp [hi0]; decide) (by dsimp [hi0]; decide)
    (fperm% hmL1 : (VkAlgNumSlot (ratsPtr + 192#64) ⋆ _) _)
  obtain ⟨ohd0, ohd1, ohd2, ohd3, hmH1⟩ := vkAlgNumSlot_store hi0.den (by dsimp [hi0]; omega)
    (by dsimp [hi0]; decide) (by dsimp [hi0]; decide) (by dsimp [hi0]; decide)
    (fperm% hmH0 : (VkAlgNumSlot (ratsPtr + 192#64 + 32#64) ⋆ _) _)
  have hmR1 := vk_cyc_ratAt_join (fperm% hmH1 :
    (VkAlgNumAt (ratsPtr + 128#64) lo0.num ⋆ VkAlgNumAt (ratsPtr + 128#64 + 32#64) lo0.den ⋆ _) _)
  have hmR2 := vk_cyc_ratAt_join (fperm% hmR1 :
    (VkAlgNumAt (ratsPtr + 192#64) hi0.num ⋆ VkAlgNumAt (ratsPtr + 192#64 + 32#64) hi0.den ⋆ _) _)
  obtain ⟨_, hmAr1⟩ := vkAlgArenaLimbsAt_open
    (fperm% hmR2 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr _ ⋆ _) _)
  obtain ⟨_, _, _, hLdTmp1⟩ := vkAlg_arena_hdr_loads (fperm% hmAr1 : (array64 arenaPtr _ ⋆ _) _)
  have hmR2Hide : VkAlgHide _ := ⟨hmR2⟩
  clear hm1 hSpLo hSpHi hmL0 hmL1 hmH0 hmH1 hmR1 hmR2 hmAr1 hLimbsHide
  fsteps_straight; apply vkAlg_wp_load64 hLdLP0
  fsteps_straight; apply vkAlg_wp_store64_imm okL1
  fsteps_straight; rw [hAdd1]; apply vkAlg_wp_store64 okLen1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hR2]; apply vkAlg_wp_store64 ol0
  fsteps_straight; apply vkAlg_wp_store64_imm ol1
  fsteps_straight; apply vkAlg_wp_store64_imm ol2
  fsteps_straight; apply vkAlg_wp_store64_imm ol3
  fsteps_straight; apply vkAlg_wp_store64 old0
  fsteps_straight; apply vkAlg_wp_store64_imm_add old1
  fsteps_straight; apply vkAlg_wp_store64_imm_add old2
  fsteps_straight; apply vkAlg_wp_store64_imm_add old3
  fsteps_straight; rw [hR3]; apply vkAlg_wp_store64 oh0
  fsteps_straight; apply vkAlg_wp_store64_imm oh1
  fsteps_straight; apply vkAlg_wp_store64_imm oh2
  fsteps_straight; apply vkAlg_wp_store64_imm oh3
  fsteps_straight; apply vkAlg_wp_store64 ohd0
  fsteps_straight; apply vkAlg_wp_store64_imm_add ohd1
  fsteps_straight; apply vkAlg_wp_store64_imm_add ohd2
  fsteps_straight; apply vkAlg_wp_store64_imm_add ohd3
  fsteps_straight; apply vkAlg_wp_load64 hLdTmp1; fsteps_straight; rw [hR15]
  floop_inv
    (inv := fun (step, ()) ml =>
      step.toNat ≤ 16 ∧
      ∃ (stL : VkAlgArenaState) (lo hi : VkAlgRatModel),
        stL.Wf ∧ st.Extends stL ∧ VkAlgRatInArena stL lo ∧ VkAlgRatInArena stL hi ∧
        VkAlgHide (VkBsqInv (vkAlgRatToReal (tgt.toRat st.limbs))
          (lo.toRat stL.limbs) (hi.toRat stL.limbs) step.toNat) ∧
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stL ⋆ VkAlgWordSlots tmpPtr 48 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         VkAlgRatSlot outPtr ⋆
         VkAlgRatAt (ratsPtr + 128#64) lo ⋆ VkAlgRatAt (ratsPtr + 192#64) hi ⋆
         VkAlgRatSlot (ratsPtr + 960#64) ⋆ Eq mR) ml)
    (μ := fun (step, ()) => 16 - step.toNat)
  · fjump
    have hLo0R : lo0.toRat (st.limbs.set st.len 1) = ⟨0, 1⟩ := by
      unfold VkAlgRatModel.toRat; dsimp only [lo0]
      rw [vk_raw_zero_val, vk_raw_one_val (by have := hWf.2.2.1; omega)]
    have hHi0R : hi0.toRat (st.limbs.set st.len 1) = ⟨1, 1⟩ := by
      unfold VkAlgRatModel.toRat; dsimp only [hi0]
      rw [vk_raw_one_val (by have := hWf.2.2.1; omega)]
    exact ⟨Nat.zero_le _, _, lo0, hi0, hWf1, hExt1, hLo0In, hHi0In,
      ⟨by rw [hLo0R, hHi0R]; exact vk_bsq_inv_init _⟩, fperm% [VkAlgRatSlot] hmR2Hide.val⟩
  rename_i ml ih hStepLe stL lo hi hWfL hExtL hLoIn hHiIn hBsqInvH hmL
  have hErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {mE : Mem 64},
      rcE = 5#64 → stE.Wf → st.Extends stE →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 48 ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
       VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
       VkAlgRatSlot outPtr ⋆
       VkAlgRatSlot (ratsPtr + 128#64) ⋆ VkAlgRatSlot (ratsPtr + 192#64) ⋆
       VkAlgRatSlot (ratsPtr + 960#64) ⋆ Eq mR) mE →
      Q (rcE, ()) mE := fun {_ stE mE} h5 hWfE hExtE hmE =>
    hQ _ stE mE (by rw [h5]; exact vkAlg_statusOk_5) hWfE hExtE
      (fun h => absurd (h5.symm.trans h) (by decide))
      (fun _ => vk_bsq_close_err hRm (fperm% (vk_cyc_limbs_to_prefix12 (fperm% hmE))))
  have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fguard => hStepLtBv _
  · have hStepLt : step.toNat < 16 := by omega
    have hSpMid :=
      vkAlgRatSlot_split (fperm% hmLHide.val : (VkAlgRatSlot (ratsPtr + 960#64) ⋆ _) ml)
    fsteps_straight
    apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
    refine ⟨limbsPtr, tmpPtr, stL, lo.num, hi.num, _, hLoIn.1, hHiIn.1, fperm% hSpMid,
      fun mF hmF => ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) mF)).1,
        (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 192#64) hi ⋆ _) mF)).1⟩, ?_⟩
    intro rc1 st1 m1 hRc1 hWf1 hExt1 h1Ok h1Err
    have hExt01 := vkAlgArenaExtends_trans hExtL hExt1
    fguard => hNe1 hEq1
    · fsteps_straight
      have h5 := vkAlg_bv64_rc5_of_15 hRc1 hNe1
      have hA := vkAlgRatSlot_join (fperm% (h1Err h5) :
        (VkAlgNumSlot (ratsPtr + 960#64) ⋆ VkAlgNumSlot (ratsPtr + 960#64 + 32#64) ⋆ _) m1)
      have hB := vkAlgRatAt_to_slot_sep (fperm% hA : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) m1)
      have hC := vkAlgRatAt_to_slot_sep (fperm% hB : (VkAlgRatAt (ratsPtr + 192#64) hi ⋆ _) m1)
      exact hErr h5 hWf1 hExt01 (fperm% hC)
    obtain ⟨midN, hInMidN, hValMidN, hm1⟩ := h1Ok hEq1
    obtain ⟨hLoIn1, _⟩ := vkAlgRatInArena_extends hWfL hWf1 hExt1 hLoIn
    obtain ⟨hHiIn1, _⟩ := vkAlgRatInArena_extends hWfL hWf1 hExt1 hHiIn
    fsteps_straight
    apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
    refine ⟨limbsPtr, tmpPtr, st1, lo.den, lo.den, _, hLoIn1.2.1, hLoIn1.2.1, fperm% hm1,
      fun mF hmF => ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) mF)).2,
        (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) mF)).2⟩, ?_⟩
    intro rc2 st2 m2 hRc2 hWf2 hExt2 h2Ok h2Err
    have hExt02 := vkAlgArenaExtends_trans hExt01 hExt2
    fguard => hNe2 hEq2
    · fsteps_straight
      have h5 := vkAlg_bv64_rc5_of_15 hRc2 hNe2
      have hN := vkAlgNumAt_to_slot_sep
        (fperm% (h2Err h5) : (VkAlgNumAt (ratsPtr + 960#64) midN ⋆ _) m2)
      have hA := vkAlgRatSlot_join (fperm% hN :
        (VkAlgNumSlot (ratsPtr + 960#64) ⋆ VkAlgNumSlot (ratsPtr + 960#64 + 32#64) ⋆ _) m2)
      have hB := vkAlgRatAt_to_slot_sep (fperm% hA : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) m2)
      have hC := vkAlgRatAt_to_slot_sep (fperm% hB : (VkAlgRatAt (ratsPtr + 192#64) hi ⋆ _) m2)
      exact hErr h5 hWf2 hExt02 (fperm% hC)
    obtain ⟨midD, hInMidD, hValMidD, hm2⟩ := h2Ok hEq2
    obtain ⟨hMidDPos, hMidDNeg⟩ :=
      vk_cyc_rat_double_den hLoIn1.2.1 hLoIn1.2.2.1 hLoIn1.2.2.2 hInMidD hValMidD
    obtain ⟨hInMidN2, _⟩ := vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInMidN
    let midR : VkAlgRatModel := ⟨midN, midD⟩
    have hMidIn2 : VkAlgRatInArena st2 midR := ⟨hInMidN2, hInMidD, hMidDPos, hMidDNeg⟩
    have hm2R := vk_cyc_ratAt_join (fperm% hm2 :
      (VkAlgNumAt (ratsPtr + 960#64) midN ⋆ VkAlgNumAt (ratsPtr + 960#64 + 32#64) midD ⋆ _) m2)
    fsteps_straight; rw [hI12]
    apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
    refine ⟨limbsPtr, tmpPtr, st2, midR.num, midR.num, _, hMidIn2.1, hMidIn2.1, fperm% hm2R,
      fun mF hmF =>
        ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) mF)).1,
        (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) mF)).1⟩, ?_⟩
    intro rc3 st3 m3 hRc3 hWf3 hExt3 h3Ok h3Err
    have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
    fguard => hNe3 hEq3
    · fsteps_straight
      have h5 := vkAlg_bv64_rc5_of_15 hRc3 hNe3
      have hA := vkAlgRatAt_to_slot_sep
        (fperm% (h3Err h5) : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) m3)
      have hB := vkAlgRatAt_to_slot_sep (fperm% hA : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) m3)
      have hC := vkAlgRatAt_to_slot_sep (fperm% hB : (VkAlgRatAt (ratsPtr + 192#64) hi ⋆ _) m3)
      exact hErr h5 hWf3 hExt03 (fperm% hC)
    obtain ⟨t12, hInT12, hValT12, hm3⟩ := h3Ok hEq3
    obtain ⟨hMidIn3, _⟩ := vkAlgRatInArena_extends hWf2 hWf3 hExt3 hMidIn2
    fsteps_straight; rw [hI13]
    apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
    refine ⟨limbsPtr, tmpPtr, st3, midR.den, midR.den, _, hMidIn3.2.1, hMidIn3.2.1, fperm% hm3,
      fun mF hmF =>
        ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) mF)).2,
        (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) mF)).2⟩, ?_⟩
    intro rc4 st4 m4 hRc4 hWf4 hExt4 h4Ok h4Err
    have hExt04 := vkAlgArenaExtends_trans hExt03 hExt4
    fguard => hNe4 hEq4
    · fsteps_straight
      have h5 := vkAlg_bv64_rc5_of_15 hRc4 hNe4
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% (h4Err h5) : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m4)
      have hA := vkAlgRatAt_to_slot_sep (fperm% s12 : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) m4)
      have hB := vkAlgRatAt_to_slot_sep (fperm% hA : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) m4)
      have hC := vkAlgRatAt_to_slot_sep (fperm% hB : (VkAlgRatAt (ratsPtr + 192#64) hi ⋆ _) m4)
      exact hErr h5 hWf4 hExt04 (fperm% hC)
    obtain ⟨t13, hInT13, hValT13, hm4⟩ := h4Ok hEq4
    obtain ⟨hInT12_4, _⟩ := vkAlgNumInArena_extends hWf3 hWf4 hExt4 hInT12
    obtain ⟨hTgtIn4, _⟩ := vkAlgRatInArena_extends hWf hWf4 hExt04 hTgtIn
    fsteps_straight; rw [hI12, hI14]
    apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
    refine ⟨limbsPtr, tmpPtr, st4, t12, tgt.den, _, hInT12_4, hTgtIn4.2.1, fperm% hm4,
      fun mF hmF => ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF),
        (vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hTgtRoR).2⟩, ?_⟩
    intro rc5 st5 m5 hRc5 hWf5 hExt5 h5Ok h5Err
    have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
    fguard => hNe5 hEq5
    · fsteps_straight
      have h5 := vkAlg_bv64_rc5_of_15 hRc5 hNe5
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% (h5Err h5) : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m5)
      have s13 := vkAlgNumAt_to_slot_sep (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m5)
      have hA := vkAlgRatAt_to_slot_sep (fperm% s13 : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) m5)
      have hB := vkAlgRatAt_to_slot_sep (fperm% hA : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) m5)
      have hC := vkAlgRatAt_to_slot_sep (fperm% hB : (VkAlgRatAt (ratsPtr + 192#64) hi ⋆ _) m5)
      exact hErr h5 hWf5 hExt05 (fperm% hC)
    obtain ⟨t14, hInT14, hValT14, hm5⟩ := h5Ok hEq5
    obtain ⟨hInT13_5, _⟩ := vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInT13
    obtain ⟨hTgtIn5, _⟩ := vkAlgRatInArena_extends hWf hWf5 hExt05 hTgtIn
    fsteps_straight; rw [hI13, hI15]
    apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
    refine ⟨limbsPtr, tmpPtr, st5, tgt.num, t13, _, hTgtIn5.1, hInT13_5, fperm% hm5,
      fun mF hmF => ⟨(vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hTgtRoR).1,
        vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) mF)⟩, ?_⟩
    intro rc6 st6 m6 hRc6 hWf6 hExt6 h6Ok h6Err
    have hExt06 := vkAlgArenaExtends_trans hExt05 hExt6
    fguard => hNe6 hEq6
    · fsteps_straight
      have h5 := vkAlg_bv64_rc5_of_15 hRc6 hNe6
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% (h6Err h5) : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m6)
      have s13 := vkAlgNumAt_to_slot_sep (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m6)
      have s14 := vkAlgNumAt_to_slot_sep (fperm% s13 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m6)
      have hA := vkAlgRatAt_to_slot_sep (fperm% s14 : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) m6)
      have hB := vkAlgRatAt_to_slot_sep (fperm% hA : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) m6)
      have hC := vkAlgRatAt_to_slot_sep (fperm% hB : (VkAlgRatAt (ratsPtr + 192#64) hi ⋆ _) m6)
      exact hErr h5 hWf6 hExt06 (fperm% hC)
    obtain ⟨t15, hInT15, hValT15, hm6⟩ := h6Ok hEq6
    obtain ⟨hInT14_6, _⟩ := vkAlgNumInArena_extends hWf5 hWf6 hExt6 hInT14
    have hExtL6 := vkAlgArenaExtends_trans hExt1 (vkAlgArenaExtends_trans hExt2
      (vkAlgArenaExtends_trans hExt3 (vkAlgArenaExtends_trans hExt4
        (vkAlgArenaExtends_trans hExt5 hExt6))))
    obtain ⟨hLoIn6, _⟩ := vkAlgRatInArena_extends hWfL hWf6 hExtL6 hLoIn
    obtain ⟨hHiIn6, _⟩ := vkAlgRatInArena_extends hWfL hWf6 hExtL6 hHiIn
    have hExt26 := vkAlgArenaExtends_trans hExt3
      (vkAlgArenaExtends_trans hExt4 (vkAlgArenaExtends_trans hExt5 hExt6))
    obtain ⟨hMidIn6, _⟩ := vkAlgRatInArena_extends hWf2 hWf6 hExt26 hMidIn2
    obtain ⟨_, hmAr6⟩ := vkAlgArenaLimbsAt_open
      (fperm% hm6 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st6 ⋆ _) m6)
    obtain ⟨hLdLP6, _, _, _⟩ := vkAlg_arena_hdr_loads (fperm% hmAr6 : (array64 arenaPtr _ ⋆ _) m6)
    have hCap6 := hWf6.2.1; have hLLen6 := hWf6.2.2.1
    have hArrRo6 := vkAlgU64ArrayAt_to_ro (by omega)
      (fperm% hmAr6 : (VkAlgU64ArrayAt limbsPtr st6.limbs ⋆ _) m6)
    have hT14Ro := vkAlgNumAt_to_ro (fperm% hm6 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m6)
    have hT15Ro := vkAlgNumAt_to_ro (fperm% hm6 : (VkAlgNumAt (tmpPtr + 480#64) t15 ⋆ _) m6)
    have s12 := vkAlgNumAt_to_slot_sep (fperm% hm6 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m6)
    have s13 := vkAlgNumAt_to_slot_sep (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m6)
    have s14 := vkAlgNumAt_to_slot_sep (fperm% s13 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m6)
    have s15 := vkAlgNumAt_to_slot_sep (fperm% s14 : (VkAlgNumAt (tmpPtr + 480#64) t15 ⋆ _) m6)
    have hm6Hide : VkAlgHide _ := ⟨s15⟩; clear hm6 hmAr6 s12 s13 s14 s15
    obtain ⟨hMidVal, hDiffEq⟩ := vk_bsq_mid_and_diff hWf hWfL hWf1 hWf2 hWf3 hWf4 hWf5 hWf6
      hExt04 hExt05 hExt1 hExt2 hExt3 hExt4 hExt5 hExt6 hExt26 hTgtIn hLoIn hInMidN hMidIn2
      hInT12 hInT13 hInT14 hBsqInvH.val.1 hValMidN hValMidD hValT12 hValT13 hValT14 hValT15
    have hCmpSq := vk_bsq_cmp_sq (vkReal_rat_valid hMidIn6) (vkReal_rat_valid hTgtIn)
    have hMidStep := vkAlg_sqrt_bisect_step (_t := vkAlgRatToReal (tgt.toRat st.limbs))
      hBsqInvH.val.2.1 hBsqInvH.val.2.2.1 hBsqInvH.val.2.2.2.1 hBsqInvH.val.2.2.2.2.1 hMidVal
    fsteps_straight; apply vkAlg_wp_load64 hLdLP6
    fsteps_straight; rw [hI14, hI15]
    apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val, brepVkAlgBiCmpSpec]
    refine ⟨st6.limbs, t14, t15, hArrRo6, hT14Ro, hT15Ro, hInT14_6.2, hInT15.2, ?_⟩
    fguard => hCmpEq0 _
    · fsteps_straight
      have hS0 : vkAlgIntSign (vkAlgNumVal st6.limbs t14 - vkAlgNumVal st6.limbs t15) = 0 :=
        (vkReal_bv_ofInt_inj (vk_intSign_cases _) (Or.inr (Or.inl rfl))).mp hCmpEq0
      have hSqEq := hCmpSq.1 (hDiffEq ▸ hS0)
      apply wp_call_of_spec; apply hCopyRat; dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]
      refine ⟨midR, _, fperm% hm6Hide.val, fun mF hmF =>
        vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) mF), ?_⟩
      intro m7 hm7
      have hA := vkAlgRatAt_to_slot_sep (fperm% hm7 : (VkAlgRatAt (ratsPtr + 960#64) midR ⋆ _) m7)
      have hB := vkAlgRatAt_to_slot_sep (fperm% hA : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) m7)
      have hC := vkAlgRatAt_to_slot_sep (fperm% hB : (VkAlgRatAt (ratsPtr + 192#64) hi ⋆ _) m7)
      fsteps_straight
      exact hQ 1#64 st6 m7 vkAlg_statusOk_1 hWf6 hExt06
        (fun _ => ⟨_, vkAlgRatInArena_zeroPad hMidIn6,
          by rw [vkReal_rat_zeroPad]
             exact vkAlg_sqrt_bound_of_exact hMidStep.1 hMidStep.2.2.2.1 hSqEq,
          vk_bsq_close_ok hRm (fperm% (vk_cyc_limbs_to_prefix12 (fperm% hC)))⟩)
        (fun h => absurd rfl h)
    have hStep1 : (step + 1#64).toNat = step.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
    fsteps_straight
    apply wp_join_group (ts := [i64]) (P := fun (_, ()) mJ =>
      ∃ (stJ : VkAlgArenaState) (lo' hi' : VkAlgRatModel),
        stJ.Wf ∧ st.Extends stJ ∧ VkAlgRatInArena stJ lo' ∧ VkAlgRatInArena stJ hi' ∧
        VkAlgHide (VkBsqInv (vkAlgRatToReal (tgt.toRat st.limbs))
          (lo'.toRat stJ.limbs) (hi'.toRat stJ.limbs) (step.toNat + 1)) ∧
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stJ ⋆ VkAlgWordSlots tmpPtr 48 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         VkAlgRatSlot outPtr ⋆
         VkAlgRatAt (ratsPtr + 128#64) lo' ⋆ VkAlgRatAt (ratsPtr + 192#64) hi' ⋆
         VkAlgRatSlot (ratsPtr + 960#64) ⋆ Eq mR) mJ)
    · rintro _J ⟨_, ⟨⟩⟩ mJ ⟨stJ, lo', hi', hWfJ, hExtJ, hLoJ, hHiJ, hInvJ, hmJ⟩
      fsteps_straight
      exact ih (step + 1#64, ()) mJ (by change 16 - (step + 1#64).toNat < _; omega)
        ⟨by change (step + 1#64).toNat ≤ 16; omega, stJ, lo', hi', hWfJ, hExtJ, hLoJ, hHiJ,
          by rw [hStep1]; exact hInvJ, hmJ⟩
    intro J hJ
    fguard => hCmpLt0 hCmpGe0
    · have hSLt : vkAlgIntSign (vkAlgNumVal st6.limbs t14 - vkAlgNumVal st6.limbs t15) < 0 :=
        (vkReal_bv_ofInt_slt0 (vk_intSign_cases _)).mp hCmpLt0
      have hSqLe := hCmpSq.2.1 (hDiffEq ▸ hSLt)
      apply vk_bsq_upd_branch_wp hCopyNum hCopyRat hAdd hWf6 hHiIn6 hMidIn6
      · exact fperm% hm6Hide.val
      · exact fun st8 m8 hWf8 hExt8 hmE =>
          hErr rfl hWf8 (vkAlgArenaExtends_trans hExt06 hExt8) (fperm% hmE)
      · exact fun st8 hi' m10 hWf8 hExt8 hMidIn8 hHiIn8 hDblHi hm10 => by
          have hMid8 : vkAlgRatToReal ((⟨{ midR.num with pad := 0 },
              { midR.den with pad := 0 }⟩ : VkAlgRatModel).toRat st8.limbs) =
              vkAlgRatToReal (midR.toRat st6.limbs) := by
            rw [vkReal_rat_zeroPad, vkReal_rat_extends hWf6 hWf8 hExt8 hMidIn6]
          have hHi8 := vk_bsq_dbl_rat_eq hWfL hWf1 hWf2 hWf6 hWf8 hExt1 hExtL6
            (vkAlgArenaExtends_trans hExt26 hExt8) hLoIn hHiIn hInMidD hBsqInvH.val.1 hValMidD
            hDblHi
          fsteps_straight; apply hJ
          exact ⟨st8, _, hi', hWf8, vkAlgArenaExtends_trans hExt06 hExt8, hMidIn8, hHiIn8,
            ⟨by refine ⟨by unfold VkAlgRatModel.toRat; rw [hDblHi.2], hMid8 ▸ hMidStep.1,
                  hMid8 ▸ hHi8 ▸ hMidStep.2.2.1, hHi8 ▸ hBsqInvH.val.2.2.2.1,
                  hMid8 ▸ hHi8 ▸ hMidStep.2.2.2.2.1,
                  fun ht0 ht1 => ⟨hMid8 ▸ hSqLe, hHi8 ▸ (hBsqInvH.val.2.2.2.2.2 ht0 ht1).2⟩⟩⟩,
            fperm% hm10⟩
    · have hSGt : 0 < vkAlgIntSign (vkAlgNumVal st6.limbs t14 - vkAlgNumVal st6.limbs t15) := by
        have hNe0 : vkAlgIntSign (vkAlgNumVal st6.limbs t14 - vkAlgNumVal st6.limbs t15) ≠ 0 :=
          fun h0 => (by assumption : BitVec.ofInt 64 _ ≠ 0#64) (by rw [h0]; rfl)
        have hNLt : ¬ (vkAlgIntSign (vkAlgNumVal st6.limbs t14 - vkAlgNumVal st6.limbs t15) < 0) :=
          fun h => by
            have ht := (vkReal_bv_ofInt_slt0 (vk_intSign_cases _)).mpr h
            rw [ht] at hCmpGe0; exact Bool.noConfusion hCmpGe0
        rcases vk_intSign_cases (vkAlgNumVal st6.limbs t14 - vkAlgNumVal st6.limbs t15) with
          h | h | h <;> omega
      have hSqGe := hCmpSq.2.2 (hDiffEq ▸ hSGt)
      apply vk_bsq_upd_branch_wp hCopyNum hCopyRat hAdd hWf6 hLoIn6 hMidIn6
      · exact fperm% hm6Hide.val
      · exact fun st8 m8 hWf8 hExt8 hmE =>
          hErr rfl hWf8 (vkAlgArenaExtends_trans hExt06 hExt8) (fperm% hmE)
      · exact fun st8 lo' m10 hWf8 hExt8 hMidIn8 hLoIn8 hDblLo hm10 => by
          have hMid8 : vkAlgRatToReal ((⟨{ midR.num with pad := 0 },
              { midR.den with pad := 0 }⟩ : VkAlgRatModel).toRat st8.limbs) =
              vkAlgRatToReal (midR.toRat st6.limbs) := by
            rw [vkReal_rat_zeroPad, vkReal_rat_extends hWf6 hWf8 hExt8 hMidIn6]
          have hLo8 := vk_bsq_dbl_rat_eq hWfL hWf1 hWf2 hWf6 hWf8 hExt1 hExtL6
            (vkAlgArenaExtends_trans hExt26 hExt8) hLoIn hLoIn hInMidD rfl hValMidD hDblLo
          fsteps_straight; apply hJ
          exact ⟨st8, lo', _, hWf8, vkAlgArenaExtends_trans hExt06 hExt8, hLoIn8, hMidIn8,
            ⟨by refine ⟨by unfold VkAlgRatModel.toRat; rw [hDblLo.2], hLo8 ▸ hBsqInvH.val.2.1,
                  hLo8 ▸ hMid8 ▸ hMidStep.2.1, hMid8 ▸ hMidStep.2.2.2.1,
                  hLo8 ▸ hMid8 ▸ hMidStep.2.2.2.2.2,
                  fun ht0 ht1 => ⟨hLo8 ▸ (hBsqInvH.val.2.2.2.2.2 ht0 ht1).1, hMid8 ▸ hSqGe⟩⟩⟩,
            fperm% hm10⟩
  have hStep16 : step.toNat = 16 := by omega
  have hFinBsq := vkAlg_sqrt_bound_of_final (wantUpper := upBv.toNat) hBsqInvH.val.2.1
    hBsqInvH.val.2.2.1 hBsqInvH.val.2.2.2.1 (hStep16 ▸ hBsqInvH.val.2.2.2.2.1)
    hBsqInvH.val.2.2.2.2.2
  fsteps_straight
  apply wp_join_group (ts := []) (P := fun () mF =>
    ∃ res : VkAlgRatModel, VkAlgRatInArena stL res ∧
      vkAlgSqrtBoundOk (vkAlgRatToReal (tgt.toRat st.limbs))
        (vkAlgRatToReal (res.toRat stL.limbs)) upBv.toNat ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stL ⋆ VkAlgWordSlots tmpPtr 48 ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
       VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
       VkAlgRatAt outPtr res ⋆
       VkAlgRatSlot (ratsPtr + 128#64) ⋆ VkAlgRatSlot (ratsPtr + 192#64) ⋆
       VkAlgRatSlot (ratsPtr + 960#64) ⋆ Eq mR) mF)
  · rintro _Jf ⟨⟩ mF ⟨res, hResIn, hBnd, hmF⟩
    fsteps_straight
    exact hQ 1#64 stL mF vkAlg_statusOk_1 hWfL hExtL
      (fun _ => ⟨res, hResIn, hBnd,
        vk_bsq_close_ok hRm (fperm% (vk_cyc_limbs_to_prefix12 (fperm% hmF)))⟩)
      (fun h => absurd rfl h)
  intro Jf hJf
  fguard => hUp0 hUpNe0
  · have hU0 : upBv.toNat = 0 := by rw [hUp0]; rfl
    fsteps_straight
    apply wp_call_of_spec; apply hCopyRat; dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]
    refine ⟨lo, _, fperm% hmLHide.val, fun mF hmF =>
      vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) mF), ?_⟩
    intro mF hmF
    have hA := vkAlgRatAt_to_slot_sep (fperm% hmF : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) mF)
    have hB := vkAlgRatAt_to_slot_sep (fperm% hA : (VkAlgRatAt (ratsPtr + 192#64) hi ⋆ _) mF)
    fsteps_straight
    exact hJf () mF ⟨_, vkAlgRatInArena_zeroPad hLoIn,
      by rw [vkReal_rat_zeroPad]; simpa [hU0] using hFinBsq, fperm% hB⟩
  · have hUNe : upBv.toNat ≠ 0 := fun h0 =>
      hUpNe0 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    fsteps_straight
    apply wp_call_of_spec; apply hCopyRat; dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]
    refine ⟨hi, _, fperm% hmLHide.val, fun mF hmF =>
      vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 192#64) hi ⋆ _) mF), ?_⟩
    intro mF hmF
    have hA := vkAlgRatAt_to_slot_sep (fperm% hmF : (VkAlgRatAt (ratsPtr + 128#64) lo ⋆ _) mF)
    have hB := vkAlgRatAt_to_slot_sep (fperm% hA : (VkAlgRatAt (ratsPtr + 192#64) hi ⋆ _) mF)
    fsteps_straight
    exact hJf () mF ⟨_, vkAlgRatInArena_zeroPad hHiIn,
      by rw [vkReal_rat_zeroPad]; simpa [hUNe] using hFinBsq, fperm% hB⟩

#assert_std3 brep_vkalg_bisect_sqrt_bound_wp

end LeanQbe.T.Examples.BRep.Proofs
