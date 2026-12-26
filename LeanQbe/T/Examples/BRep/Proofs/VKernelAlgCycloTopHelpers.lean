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
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCycloMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRealHelpers
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Grind
import Init.Grind.Ordered.Rat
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
# Helper Combinators & Math Bridges for Cyclotomic Bracket Isolation
  (`BRep/Proofs/VKernelAlgCycloTopHelpers.lean`)

Split from `VKernelAlgCycloTopWp.lean` to keep every module well below the 2,500 LOC ceiling.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Src.VKernelAlg

/-! ## 1. Shared Stack, Arena-Push, Positive-Denom, & Call Combinators -/

public theorem vk_ct_stack8_of_eq_bytes0 {p : BitVec 64} {P : Mem 64 → Prop} {m m' : Mem 64}
    (hm : P m) (hEq : (Eq m ⋆ bytes p (Int.toBytes 8 (0#64).toInt)) m') :
    (cell64 p 0#64 ⋆ P) m' := by
  obtain ⟨m1, m2, hu, hdj, rfl, hbs⟩ := sep_iff.mp hEq
  have hc : cell64 p 0#64 m2 := by rw [cell64_eq_cell]; exact hbs
  exact fperm% (sep_iff.mpr ⟨m, m2, hu, hdj, hm, hc⟩)

public theorem vk_ct_stack8_exit {p v : BitVec 64} {P Q : Mem 64 → Prop}
    {m_out : Mem 64} (hm : (cell64 p v ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  obtain ⟨m1, m2, hu, hdj, hP, hc⟩ := sep_iff.mp (fperm% hm : (P ⋆ cell64 p v) m_out)
  have hreg : region p 8 m2 :=
    array64_to_region (xs := [v]) (by simp) (by rw [array64_cons, array64_nil, sep_emp]; exact hc)
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, hreg⟩, hQ m1 hP⟩

public theorem vk_ct_wf_of_prefix16 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) : st.Wf := by
  unfold VkAlgArenaPrefixAt at hm
  exact (vkAlgArenaLimbsAt_open
    (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)).1

public theorem vk_ct_pos_dbl {limbs : List Nat} {a c : VkAlgNumModel}
    (ha : VkAlgNumWf limbs a) (hc : VkAlgNumWf limbs c)
    (haP : 0 < a.len) (haN : a.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a + vkAlgNumVal limbs a) :
    0 < c.len ∧ c.neg = 0 := by
  have hva := (vkAlgNumVal_gt_zero_iff ha).mpr ⟨haP, haN⟩
  exact (vkAlgNumVal_gt_zero_iff hc).mp (by rw [hVal]; omega)

public theorem vk_ct_pos_mul {limbs : List Nat} {a b c : VkAlgNumModel}
    (ha : VkAlgNumWf limbs a) (hb : VkAlgNumWf limbs b) (hc : VkAlgNumWf limbs c)
    (haP : 0 < a.len) (haN : a.neg = 0) (hbP : 0 < b.len) (hbN : b.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a * vkAlgNumVal limbs b) :
    0 < c.len ∧ c.neg = 0 := by
  have hva := (vkAlgNumVal_gt_zero_iff ha).mpr ⟨haP, haN⟩
  have hvb := (vkAlgNumVal_gt_zero_iff hb).mpr ⟨hbP, hbN⟩
  exact (vkAlgNumVal_gt_zero_iff hc).mp (by rw [hVal]; exact Int.mul_pos hva hvb)

public theorem vk_ct_ratAt_open {p : BitVec 64} {q : VkAlgRatModel} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgRatAt p q ⋆ R) m) : (VkAlgNumAt p q.num ⋆ VkAlgNumAt (p + 32#64) q.den ⋆ R) m := by
  unfold VkAlgRatAt at hm; exact fperm% hm

public theorem vk_ct_ratAt_close {p : BitVec 64} {n d : VkAlgNumModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgNumAt p n ⋆ VkAlgNumAt (p + 32#64) d ⋆ R) m) :
    (VkAlgRatAt p ⟨n, d⟩ ⋆ R) m := by
  unfold VkAlgRatAt; exact fperm% hm

public theorem vk_ct_ratSlot_open {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot p ⋆ R) m) : (VkAlgNumSlot p ⋆ VkAlgNumSlot (p + 32#64) ⋆ R) m := by
  unfold VkAlgRatSlot at hm
  have hSp := vkAlgWordSlots_split_sep (n := 8) 4 (by decide) hm
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl, show 8 - 4 = 4 by decide] at hSp
  unfold VkAlgNumSlot; exact fperm% hSp

public theorem vk_ct_ratSlot_close {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumSlot p ⋆ VkAlgNumSlot (p + 32#64) ⋆ R) m) : (VkAlgRatSlot p ⋆ R) m := by
  unfold VkAlgNumSlot at hm; unfold VkAlgRatSlot
  exact vkAlgWordSlots_join_sep (base := p) (n := 8) 4 (by decide)
    (by
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl, show 8 - 4 = 4 by decide]
      exact fperm% hm)

public theorem vk_ct_words8_to_ratSlot {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots p 8 ⋆ R) m) : (VkAlgRatSlot p ⋆ R) m := by
  unfold VkAlgRatSlot; exact hm

public theorem vk_ct_ratSlot_to_words8 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot p ⋆ R) m) : (VkAlgWordSlots p 8 ⋆ R) m := by
  unfold VkAlgRatSlot at hm; exact hm

public theorem vk_ct_ratAt_to_words8 {p : BitVec 64} {q : VkAlgRatModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgRatAt p q ⋆ R) m) : (VkAlgWordSlots p 8 ⋆ R) m :=
  vk_ct_ratSlot_to_words8 (vkAlgRatAt_to_slot_sep hm)

public theorem vk_ct_poly1BufAt_ro {hdrPtr bufPtr : BitVec 64} {cap : Nat}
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

public theorem vk_ct_push_1_2 {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hFit : 2 ≤ st.cap - st.len)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) :
    let limbs1 := (st.limbs.set st.len 1).set (st.len + 1) 2
    let st1 : VkAlgArenaState := ⟨limbs1, st.len + 2, st.cap⟩
    let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * 8#64) 1#64
    let m2 := storeMem m1 i64 (limbsPtr + (BitVec.ofNat 64 st.len + 1#64) * 8#64) 2#64
    let m3 := storeMem m2 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 st.len + 2#64)
    st1.Wf ∧ st.Extends st1 ∧
    VkAlgRatInArena st1 ⟨⟨st.len + 1, 1, 1, 0⟩, ⟨st.len, 1, 0, 0⟩⟩ ∧
    VkAlgRatInArena st1 ⟨⟨st.len + 1, 1, 0, 0⟩, ⟨st.len, 1, 0, 0⟩⟩ ∧
    vkAlgNumVal limbs1 ⟨st.len, 1, 0, 0⟩ = 1 ∧
    vkAlgNumVal limbs1 ⟨st.len + 1, 1, 1, 0⟩ = -2 ∧
    vkAlgNumVal limbs1 ⟨st.len + 1, 1, 0, 0⟩ = 2 ∧
    loadVal m i64 arenaPtr = some limbsPtr ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * 8#64) ∧
    loadVal m1 i64 arenaPtr = some limbsPtr ∧
    storeOk m1 i64 (limbsPtr + (BitVec.ofNat 64 st.len + 1#64) * 8#64) ∧
    storeOk m2 i64 (arenaPtr + 8#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 16 ⋆ R) m3 := by
  have hMaxC : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hBase : vkAlgLimbBase = 2 ^ 32 := rfl
  unfold VkAlgArenaPrefixAt at hm
  obtain ⟨hWf, hmAr⟩ := vkAlgArenaLimbsAt_open
    (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨hLe, hCapLe, hLLen, hLimbs⟩ := hWf
  have hA0 : limbsPtr + BitVec.ofNat 64 st.len * 8#64 =
      limbsPtr + BitVec.ofNat 64 (8 * st.len) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, vkAlg_bv64_ofNat_toNat (by omega),
      vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hA1 : limbsPtr + (BitVec.ofNat 64 st.len + 1#64) * 8#64 =
      limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1)) := by
    have hL1 : (BitVec.ofNat 64 st.len + 1#64).toNat = st.len + 1 := by
      rw [vkAlg_bv64_add1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
        vkAlg_bv64_ofNat_toNat (by omega)]
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hL1, vkAlg_bv64_ofNat_toNat (by omega),
      vkAlg_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨ok0, hm1⟩ := vkAlgU64ArrayAt_store 1 (by decide) (by omega : st.len < st.limbs.length)
    (fperm% hmAr : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) m)
  obtain ⟨ok1, hm2⟩ := vkAlgU64ArrayAt_store 2 (by decide)
    (by rw [List.length_set]; omega : st.len + 1 < (st.limbs.set st.len 1).length) hm1
  have hAdd2 : BitVec.ofNat 64 st.len + 2#64 = BitVec.ofNat 64 (st.len + 2) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, vkAlg_bv64_ofNat_toNat (by omega),
        vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega),
        Nat.mod_eq_of_lt (by omega)])
  obtain ⟨okLen, hm3⟩ := store_array64 (BitVec.ofNat 64 (st.len + 2)) (i := 1) (by simp)
    (fperm% hm2 : (array64 arenaPtr _ ⋆ _) _)
  simp only [List.set_cons_succ, List.set_cons_zero] at okLen hm3
  let limbs1 := (st.limbs.set st.len 1).set (st.len + 1) 2
  let st1 : VkAlgArenaState := ⟨limbs1, st.len + 2, st.cap⟩
  have hL1Len : limbs1.length = st.cap := by simp [limbs1, hLLen]
  have hGet0 : limbs1.getD st.len 0 = 1 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (by omega : st.len + 1 ≠ st.len),
      List.getElem?_set_self (by omega)]
    rfl
  have hGet1 : limbs1.getD (st.len + 1) 0 = 2 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by rw [List.length_set]; omega)]
    rfl
  have hGetOld : ∀ i, i < st.len → limbs1.getD i 0 = st.limbs.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (by omega : st.len + 1 ≠ i),
      List.getElem?_set_ne (by omega : st.len ≠ i)]
  have hWfS1 : st1.Wf := ⟨by dsimp [st1]; omega, hCapLe, hL1Len, fun i hi => by
    dsimp [st1] at hi ⊢
    by_cases h0 : i < st.len
    · rw [hGetOld i h0]; exact hLimbs i h0
    · by_cases h1 : i = st.len
      · subst h1; rw [hGet0]; omega
      · have h2 : i = st.len + 1 := by omega
        subst h2; rw [hGet1]; omega⟩
  have hExtS1 : st.Extends st1 := ⟨rfl, by dsimp [st1]; omega, hGetOld⟩
  have hN1In : VkAlgNumInArena st1 ⟨st.len, 1, 0, 0⟩ :=
    ⟨by dsimp [st1]; omega, vkAlgNumWf_mk (by dsimp [st1]; omega) (by dsimp [st1]; omega)
      (by decide) (fun h => by simp at h)
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; dsimp [st1]; rw [hGet0]; omega)
      (fun _ => by dsimp [st1]; rw [hGet0]; omega)⟩
  have hN2P : VkAlgNumInArena st1 ⟨st.len + 1, 1, 0, 0⟩ :=
    ⟨by dsimp [st1]; omega, vkAlgNumWf_mk (by dsimp [st1]; omega) (by dsimp [st1]; omega)
      (by decide) (fun h => by simp at h)
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; dsimp [st1]; rw [hGet1]; omega)
      (fun _ => by dsimp [st1]; rw [hGet1]; omega)⟩
  have hN2N : VkAlgNumInArena st1 ⟨st.len + 1, 1, 1, 0⟩ :=
    ⟨by dsimp [st1]; omega, vkAlgNumWf_mk (by dsimp [st1]; omega) (by dsimp [st1]; omega)
      (by decide) (fun h => by simp at h)
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; dsimp [st1]; rw [hGet1]; omega)
      (fun _ => by dsimp [st1]; rw [hGet1]; omega)⟩
  have hVal1 : vkAlgNumVal limbs1 ⟨st.len, 1, 0, 0⟩ = 1 := by
    unfold vkAlgNumVal vkAlgNumSlice
    rw [show (limbs1.drop st.len).take 1 = [1] by
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
      have hg : limbs1[st.len]'(by omega) = 1 := by
        rw [← Option.getD_some (a := limbs1[st.len]'(by omega)) (b := 0),
          ← List.getElem?_eq_getElem (by omega), ← List.getD_eq_getElem?_getD]; exact hGet0
      rw [hg]]
    rfl
  have hVal2N : vkAlgNumVal limbs1 ⟨st.len + 1, 1, 1, 0⟩ = -2 := by
    unfold vkAlgNumVal vkAlgNumSlice
    rw [show (limbs1.drop (st.len + 1)).take 1 = [2] by
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
      have hg : limbs1[st.len + 1]'(by omega) = 2 := by
        rw [← Option.getD_some (a := limbs1[st.len + 1]'(by omega)) (b := 0),
          ← List.getElem?_eq_getElem (by omega), ← List.getD_eq_getElem?_getD]; exact hGet1
      rw [hg]]
    rfl
  have hVal2P : vkAlgNumVal limbs1 ⟨st.len + 1, 1, 0, 0⟩ = 2 := by
    unfold vkAlgNumVal vkAlgNumSlice
    rw [show (limbs1.drop (st.len + 1)).take 1 = [2] by
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
      have hg : limbs1[st.len + 1]'(by omega) = 2 := by
        rw [← Option.getD_some (a := limbs1[st.len + 1]'(by omega)) (b := 0),
          ← List.getElem?_eq_getElem (by omega), ← List.getD_eq_getElem?_getD]; exact hGet1
      rw [hg]]
    rfl
  have hLimbs3 := vkAlgArenaLimbsAt_close hWfS1 (fperm% hm3)
  rw [← hA0] at ok0 hm1 ok1 hm2 okLen hLimbs3
  rw [← hA1] at ok1 hm2 okLen hLimbs3
  refine ⟨hWfS1, hExtS1, ⟨hN2N, hN1In, by dsimp; omega, rfl⟩, ⟨hN2P, hN1In, by dsimp; omega, rfl⟩,
    hVal1, hVal2N, hVal2P,
    by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m),
    ok0,
    by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm1 : (array64 arenaPtr _ ⋆ _) _),
    ok1, okLen, ?_⟩
  rw [hAdd2]; unfold VkAlgArenaPrefixAt; exact fperm% hLimbs3

public theorem vk_ct_call_add_ret {Γ : Env}
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64} {flipBv : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      vkAlgNumVal st'.limbs res =
        (if flipBv.toNat % 2 = 1 then vkAlgNumVal st.limbs a - vkAlgNumVal st.limbs b
         else vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs b) →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm flipBv, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hVal, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hVal hm'

public theorem vk_ct_call_mul_ret {Γ : Env}
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hVal, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hVal hm'

public theorem vk_ct_call_sturm_buf_ret {Γ : Env}
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    {arenaPtr pPtr pCPtr aPtr bPtr cntPtr scrPtr limbsPtr tmpPtr
      numsPtr polysPtr bivsPtr ratsPtr oldCnt : BitVec 64}
    {pCap nCap pCapS bCapS rCapS : Nat} {st : VkAlgArenaState} {pCs : List VkAlgNumModel}
    {qa qb : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgRatInArena st qa) (hInB : VkAlgRatInArena st qb) (hPtrNe : aPtr ≠ bPtr)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ VkAlgRatAt aPtr qa ⋆ VkAlgRatAt bPtr qb ⋆ R) m)
    (hSRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCapS bCapS rCapS mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 cntPtr oldCnt ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ VkAlgRatAt aPtr qa ⋆ VkAlgRatAt bPtr qb ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (cnt : Nat) (m' : Mem 64),
      st'.Wf → st.Extends st' → cnt < 2 ^ 64 →
      vkAlgRealRootsIn (pCs.map (vkAlgNumVal st.limbs))
        (vkAlgRatToReal (qa.toRat st.limbs)) (vkAlgRatToReal (qb.toRat st.limbs)) cnt →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 cntPtr (BitVec.ofNat 64 cnt) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ VkAlgRatAt aPtr qa ⋆ VkAlgRatAt bPtr qb ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_sturm_count"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var aPtr, Arg.var bPtr, Arg.var cntPtr,
       Arg.var scrPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf : st.Wf := by
    unfold VkAlgArenaPrefixAt at hm
    exact (vkAlgArenaLimbsAt_open (fperm% hm : (VkAlgArenaLimbsAt _ _ _ _ ⋆ _) m)).1
  apply wp_call_of_spec; apply hSturm; dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ cntPtr = 0#64 ∨ scrPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hPP : pPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hCP : cntPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inl h)))
    have hSP : scrPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
      (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntPtr oldCnt ⋆
        VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12)) ⋆
        (VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ VkAlgRatAt aPtr qa ⋆ VkAlgRatAt bPtr qb ⋆ R)) m)
    obtain ⟨_, _, hPIn, _, _, _, _, padP, _, hPRo⟩ := vk_ct_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) mRest)
    have hARo := vkAlgRatAt_to_ro (fperm% hRest : (VkAlgRatAt aPtr qa ⋆ _) mRest)
    have hBRo := vkAlgRatAt_to_ro (fperm% hRest : (VkAlgRatAt bPtr qb ⋆ _) mRest)
    obtain ⟨mPAB, mR, huR, hdjR, hPAB, hRm⟩ := sep_iff.mp
      (fperm% hRest : ((VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆
        VkAlgRatAt aPtr qa ⋆ VkAlgRatAt bPtr qb) ⋆ R) mRest)
    have hSRoRest := vkAlgScratchHdrRoAt_lift
      (sep_iff.mpr ⟨mPAB, mR, huR, hdjR, hPAB, rfl⟩) (hSRo mR hRm)
    refine ⟨hAP, hPP, hCP, hSP, limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCapS, bCapS, rCapS, st, ⟨pCs, pCap, padP⟩, qa, qb, oldCnt, Eq mRest, hPIn,
      fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by
        subst hmF
        exact ⟨hPRo, hSRoRest, fun _ _ => ⟨hInA.1, hInA.2.1, hInB.1, hInB.2.1, hARo, hBRo⟩⟩,
      ?_⟩
    intro rc cnt st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
        exact hErr rc st' m' hRc hNe hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt'
            (fperm% hm1 : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) m')))
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨hCntLt, hPtrs, _, hBnd, hm'⟩ := h1Ok h1
        have ⟨hANe, hBNe⟩ := hPtrs.elim (fun ⟨hA, hB⟩ => absurd (hA.trans hB.symm) hPtrNe) id
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        rw [h1]; exact hOk st' cnt m' hWf' hExt' hCntLt (hBnd hANe hBNe).2.2.2
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt'
            (fperm% hm1 : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) m')))

public theorem vk_ct_call_eval_buf_ret {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    {arenaPtr pPtr pCPtr xPtr sgnPtr limbsPtr tmpPtr oldSgn : BitVec 64} {pCap : Nat}
    {st : VkAlgArenaState} {pCs : List VkAlgNumModel} {qx : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInX : VkAlgRatInArena st qx)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 sgnPtr oldSgn ⋆
      VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ VkAlgRatAt xPtr qx ⋆ R) m)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 sgnPtr oldSgn ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ VkAlgRatAt xPtr qx ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      let s := vkAlgIntSign (vkAlgEvalPoly1Hom (pCs.map (vkAlgNumVal st.limbs))
        (vkAlgNumVal st.limbs qx.num) (vkAlgNumVal st.limbs qx.den))
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 sgnPtr (BitVec.ofInt 64 s) ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ VkAlgRatAt xPtr qx ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_eval_rat_sgn"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var xPtr, Arg.var sgnPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf : st.Wf := by
    unfold VkAlgArenaPrefixAt at hm
    exact (vkAlgArenaLimbsAt_open (fperm% hm : (VkAlgArenaLimbsAt _ _ _ _ ⋆ _) m)).1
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
        (VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ VkAlgRatAt xPtr qx ⋆ R)) m)
    obtain ⟨_, _, hPIn, _, _, _, _, padP, _, hPRo⟩ := vk_ct_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) mRest)
    have hXRo := vkAlgRatAt_to_ro (fperm% hRest : (VkAlgRatAt xPtr qx ⋆ _) mRest)
    refine ⟨hAP, hPP, hXP, hSP, limbsPtr, tmpPtr, st, ⟨pCs, pCap, padP⟩, qx, oldSgn, Eq mRest,
      hPIn, hInX.1, hInX.2.1, fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by subst hmF; exact ⟨hPRo, hXRo⟩, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
        exact hErr rc st' m' (vkAlg_statusOk_of_1356 hRc) hNe hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt'
            (fperm% hm1 : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) m')))
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨_, _, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        rw [h1]; exact hOk st' m' hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt'
            (fperm% hm1 : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) m')))

/-! ## 2. Function 24c: `brep_vkalg_cyclo_bracket_frame_wp` -/

public theorem vk_cb_split_slots {outPtr ratsPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (outPtr + 32#64) 32 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m) :
    (VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
     VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
     VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
     VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
     VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ R) m := by
  have f1 := vkAlgWordSlots_split_sep (n := 32) 8 (by decide)
    (fperm% hm : (VkAlgWordSlots (outPtr + 32#64) 32 ⋆ _) m)
  rw [BitVec.add_assoc, show 32#64 + BitVec.ofNat 64 (8 * 8) = 96#64 from rfl,
    show 32 - 8 = 24 by decide] at f1
  have f2 := vkAlgWordSlots_split_sep (n := 24) 8 (by decide)
    (fperm% f1 : (VkAlgWordSlots (outPtr + 96#64) 24 ⋆ _) m)
  rw [BitVec.add_assoc, show 96#64 + BitVec.ofNat 64 (8 * 8) = 160#64 from rfl,
    show 24 - 8 = 16 by decide] at f2
  have f3 := vkAlgWordSlots_split_sep (n := 16) 8 (by decide)
    (fperm% f2 : (VkAlgWordSlots (outPtr + 160#64) 16 ⋆ _) m)
  rw [BitVec.add_assoc, show 160#64 + BitVec.ofNat 64 (8 * 8) = 224#64 from rfl,
    show 16 - 8 = 8 by decide, show BitVec.ofNat 64 (64 * 10) = 640#64 from rfl] at f3
  have r1 := vkAlgWordSlots_split_sep (n := 48) 8 (by decide)
    (fperm% f3 : (VkAlgWordSlots (ratsPtr + 640#64) 48 ⋆ _) m)
  rw [BitVec.add_assoc, show 640#64 + BitVec.ofNat 64 (8 * 8) = 704#64 from rfl,
    show 48 - 8 = 40 by decide] at r1
  have r2 := vkAlgWordSlots_split_sep (n := 40) 8 (by decide)
    (fperm% r1 : (VkAlgWordSlots (ratsPtr + 704#64) 40 ⋆ _) m)
  rw [BitVec.add_assoc, show 704#64 + BitVec.ofNat 64 (8 * 8) = 768#64 from rfl,
    show 40 - 8 = 32 by decide] at r2
  have r3 := vkAlgWordSlots_split_sep (n := 32) 8 (by decide)
    (fperm% r2 : (VkAlgWordSlots (ratsPtr + 768#64) 32 ⋆ _) m)
  rw [BitVec.add_assoc, show 768#64 + BitVec.ofNat 64 (8 * 8) = 832#64 from rfl,
    show 32 - 8 = 24 by decide] at r3
  have r4 := vkAlgWordSlots_split_sep (n := 24) 8 (by decide)
    (fperm% r3 : (VkAlgWordSlots (ratsPtr + 832#64) 24 ⋆ _) m)
  rw [BitVec.add_assoc, show 832#64 + BitVec.ofNat 64 (8 * 8) = 896#64 from rfl,
    show 24 - 8 = 16 by decide] at r4
  have r5 := vkAlgWordSlots_split_sep (n := 16) 8 (by decide)
    (fperm% r4 : (VkAlgWordSlots (ratsPtr + 896#64) 16 ⋆ _) m)
  rw [BitVec.add_assoc, show 896#64 + BitVec.ofNat 64 (8 * 8) = 960#64 from rfl,
    show 16 - 8 = 8 by decide] at r5
  have a1 := vk_ct_words8_to_ratSlot (fperm% r5 : (VkAlgWordSlots (outPtr + 32#64) 8 ⋆ _) m)
  have a2 := vk_ct_words8_to_ratSlot (fperm% a1 : (VkAlgWordSlots (outPtr + 96#64) 8 ⋆ _) m)
  have a3 := vk_ct_words8_to_ratSlot (fperm% a2 : (VkAlgWordSlots (outPtr + 160#64) 8 ⋆ _) m)
  have a4 := vk_ct_words8_to_ratSlot (fperm% a3 : (VkAlgWordSlots (outPtr + 224#64) 8 ⋆ _) m)
  have b1 := vk_ct_words8_to_ratSlot (fperm% a4 : (VkAlgWordSlots (ratsPtr + 640#64) 8 ⋆ _) m)
  have b2 := vk_ct_words8_to_ratSlot (fperm% b1 : (VkAlgWordSlots (ratsPtr + 704#64) 8 ⋆ _) m)
  have b3 := vk_ct_words8_to_ratSlot (fperm% b2 : (VkAlgWordSlots (ratsPtr + 768#64) 8 ⋆ _) m)
  have b4 := vk_ct_words8_to_ratSlot (fperm% b3 : (VkAlgWordSlots (ratsPtr + 832#64) 8 ⋆ _) m)
  have b5 := vk_ct_words8_to_ratSlot (fperm% b4 : (VkAlgWordSlots (ratsPtr + 896#64) 8 ⋆ _) m)
  exact fperm% b5

public theorem vk_cb_join_rats48 {ratsPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
     VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
     VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ R) m) :
    (VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m := by
  have b1 := vk_ct_ratSlot_to_words8 (fperm% hm : (VkAlgRatSlot (ratsPtr + 640#64) ⋆ _) m)
  have b2 := vk_ct_ratSlot_to_words8 (fperm% b1 : (VkAlgRatSlot (ratsPtr + 704#64) ⋆ _) m)
  have b3 := vk_ct_ratSlot_to_words8 (fperm% b2 : (VkAlgRatSlot (ratsPtr + 768#64) ⋆ _) m)
  have b4 := vk_ct_ratSlot_to_words8 (fperm% b3 : (VkAlgRatSlot (ratsPtr + 832#64) ⋆ _) m)
  have b5 := vk_ct_ratSlot_to_words8 (fperm% b4 : (VkAlgRatSlot (ratsPtr + 896#64) ⋆ _) m)
  have j5 := vkAlgWordSlots_join_sep (base := ratsPtr + 896#64) (n := 16) 8 (by decide)
    (by rw [show ratsPtr + 896#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 960#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% b5)
  have j4 := vkAlgWordSlots_join_sep (base := ratsPtr + 832#64) (n := 24) 8 (by decide)
    (by rw [show ratsPtr + 832#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 896#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j5)
  have j3 := vkAlgWordSlots_join_sep (base := ratsPtr + 768#64) (n := 32) 8 (by decide)
    (by rw [show ratsPtr + 768#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 832#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j4)
  have j2 := vkAlgWordSlots_join_sep (base := ratsPtr + 704#64) (n := 40) 8 (by decide)
    (by rw [show ratsPtr + 704#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 768#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j3)
  have j1 := vkAlgWordSlots_join_sep (base := ratsPtr + 640#64) (n := 48) 8 (by decide)
    (by rw [show ratsPtr + 640#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 704#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j2)
  rw [show (640#64 : BitVec 64) = BitVec.ofNat 64 (64 * 10) from rfl] at j1
  exact fperm% j1

public theorem vk_cb_join_frame_slot {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
     VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
     VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆ R) m) :
    (VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆ R) m := by
  have a1 := vk_ct_ratSlot_to_words8 (fperm% hm : (VkAlgRatSlot (outPtr + 32#64) ⋆ _) m)
  have a2 := vk_ct_ratSlot_to_words8 (fperm% a1 : (VkAlgRatSlot (outPtr + 96#64) ⋆ _) m)
  have a3 := vk_ct_ratSlot_to_words8 (fperm% a2 : (VkAlgRatSlot (outPtr + 160#64) ⋆ _) m)
  have a4 := vk_ct_ratSlot_to_words8 (fperm% a3 : (VkAlgRatSlot (outPtr + 224#64) ⋆ _) m)
  have j3 := vkAlgWordSlots_join_sep (base := outPtr + 160#64) (n := 16) 8 (by decide)
    (by rw [show outPtr + 160#64 + BitVec.ofNat 64 (8 * 8) = outPtr + 224#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% a4)
  have j2 := vkAlgWordSlots_join_sep (base := outPtr + 96#64) (n := 24) 8 (by decide)
    (by rw [show outPtr + 96#64 + BitVec.ofNat 64 (8 * 8) = outPtr + 160#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j3)
  have j1 := vkAlgWordSlots_join_sep (base := outPtr + 32#64) (n := 32) 8 (by decide)
    (by rw [show outPtr + 32#64 + BitVec.ofNat 64 (8 * 8) = outPtr + 96#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j2)
  unfold VkAlgCycloFrameSlot; exact fperm% j1

public theorem vk_cb_frame_at_close {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {psi : List VkAlgNumModel} {cLo cHi sLo sHi : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : VkAlgRatInArena st cLo) (h2 : VkAlgRatInArena st cHi)
    (h3 : VkAlgRatInArena st sLo) (h4 : VkAlgRatInArena st sHi)
    (hm : (VkAlgPoly1BufAt outPtr outCPtr outCap st psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatAt (outPtr + 160#64) sLo ⋆ VkAlgRatAt (outPtr + 224#64) sHi ⋆ R) m) :
    (VkAlgCycloFrameAt outPtr outCPtr outCap st psi cLo cHi sLo sHi ⋆ R) m := by
  obtain ⟨mFr, mRest, huF, hdjF, hFr, hRest⟩ := sep_iff.mp
    (fperm% hm : ((VkAlgPoly1BufAt outPtr outCPtr outCap st psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatAt (outPtr + 160#64) sLo ⋆ VkAlgRatAt (outPtr + 224#64) sHi) ⋆ R) m)
  exact sep_iff.mpr ⟨mFr, mRest, huF, hdjF, ⟨h1, h2, h3, h4, hFr⟩, hRest⟩

public theorem vk_cb_with_mem {Γ : Env} {Q : Post [i64]} {X : XPost} {e : Expr Val Cont [i64]}
    {m : Mem 64} {P : Mem 64 → Prop} (hP : P m)
    (hk : ∀ m' : Mem 64, P m' → wp Γ Q X e m') : wp Γ Q X e m :=
  hk m hP

@[expose] public def VkCbLoopHeap
    (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr :
    BitVec 64) (outCap : Nat) (st : VkAlgArenaState) (psi : List VkAlgNumModel)
    (rlo rhi : VkAlgRatModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
  VkAlgPoly1BufAt outPtr outCPtr outCap st psi ⋆
  VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
  VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
  VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
  VkAlgRatAt (ratsPtr + 640#64) rlo ⋆ VkAlgRatAt (ratsPtr + 704#64) rhi ⋆
  VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
  VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR

public theorem vk_cb_loop_heap_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
    ratsPtr : BitVec 64} {outCap : Nat} {st : VkAlgArenaState} {psi : List VkAlgNumModel}
    {rlo rhi : VkAlgRatModel} {mR m : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
      outCap st psi rlo rhi mR m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
     VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m := by
  unfold VkCbLoopHeap at hm
  have sP := vkAlgPoly1BufAt_to_slot_sep (fperm% hm : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m)
  have sLo := vkAlgRatAt_to_slot_sep (fperm% sP : (VkAlgRatAt (ratsPtr + 640#64) rlo ⋆ _) m)
  have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (ratsPtr + 704#64) rhi ⋆ _) m)
  have hF := vk_cb_join_frame_slot (fperm% sHi)
  have hR := vk_cb_join_rats48 (fperm% hF)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hR : (_ ⋆ Eq mR) m))

public theorem vk_ct_scr_rats_ld {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 48#64) = some ratsPtr :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

public theorem vk_ct_arena_hdr_lds {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) :
    loadVal m i64 arenaPtr = some limbsPtr ∧
    loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 st.len) ∧
    loadVal m i64 (arenaPtr + 16#64) = some (BitVec.ofNat 64 st.cap) ∧
    loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
  unfold VkAlgArenaPrefixAt at hm
  obtain ⟨_, hmAr⟩ := vkAlgArenaLimbsAt_open
    (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  exact ⟨by
      simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m),
    by simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m),
    by simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m),
    by simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m)⟩

public theorem vk_ct_prefix16_to_limbs {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆
     VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
     VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆ R) m := by
  have h12 := vkAlg_prefix16_open12 hm
  unfold VkAlgArenaPrefixAt at h12; exact fperm% h12

public theorem vk_ct_limbs_to_prefix16 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆
     VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
     VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m := by
  have h12 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
      VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆ R) m := by
    unfold VkAlgArenaPrefixAt; exact fperm% hm
  exact vkAlg_prefix16_close12 h12

@[expose] public def VkCbInv (psiZ : List Int) (step : Nat) (lo hi : VkAlgRat) : Prop :=
  let loR := vkAlgRatToReal lo
  let hiR := vkAlgRatToReal hi
  lo.den = hi.den ∧ -(2 : CReal) ≤ loR ∧ loR ≤ hiR ∧ hiR ≤ (2 : CReal) ∧
  hiR - loR ≤ (4 : CReal) / vkAlgRealPow (2 : CReal) step ∧
  (vkAlgPoly1Norm psiZ ≠ [] →
    ∀ α : CReal, -(2 : CReal) < α → α ≤ (2 : CReal) →
      vkAlgEvalPoly1Real psiZ α = (0 : CReal) →
      (∀ r : CReal, α < r → r ≤ (2 : CReal) → vkAlgEvalPoly1Real psiZ r ≠ (0 : CReal)) →
      loR ≤ α ∧ α ≤ hiR ∧
      ∀ r : CReal, hiR < r → r ≤ (2 : CReal) → vkAlgEvalPoly1Real psiZ r ≠ (0 : CReal))

public theorem vk_cb_half_le {a b : CReal} (h : a ≤ b) :
    a ≤ (a + b) / (2 : CReal) ∧ (a + b) / (2 : CReal) ≤ b := by
  have h2p := vkAlg_zero_lt_two
  have h12 : (1 : CReal) + (1 : CReal) = (2 : CReal) := (vkAlg_ofInt_add 1 1).symm
  have hinv := (vkAlg_inv_pos h2p).1
  have h1 := CReal.mul_le_mul_of_nonneg_right
    (by rw [← h12, CReal.mul_add, CReal.mul_one]; exact CReal.add_le_add_left a h :
      a * (2 : CReal) ≤ a + b) hinv
  have h2 := CReal.mul_le_mul_of_nonneg_right
    (by rw [← h12, CReal.mul_add, CReal.mul_one]; exact CReal.add_le_add_right b h :
      a + b ≤ b * (2 : CReal)) hinv
  rw [CReal.mul_assoc, CReal.mul_inv_cancel h2p.2.symm, CReal.mul_one,
    ← CReal.div_eq_mul_inv] at h1 h2
  exact ⟨h1, h2⟩

section VkCbGrindField

private noncomputable def vkCbPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkCbPowNC x n

private noncomputable def vkCbZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkCbPowNC x n
  | .negSucc n => (vkCbPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨vkCbPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkCbZPowNC⟩

private theorem vkCb_zpow_neg (a : CReal) (n : Int) :
    vkCbZPowNC a (-n) = (vkCbZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkAlg_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkAlg_inv_inv (vkCbPowNC a (j + 1))).symm

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkCbPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkCbPowNC a n)
  zpow_neg := vkCb_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

public theorem vk_cb_half_diff_hi {a b : CReal} :
    b - (a + b) / (2 : CReal) = (b - a) / (2 : CReal) := by
  have h2Ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2Ne]

public theorem vk_cb_half_diff_lo {a b : CReal} :
    (a + b) / (2 : CReal) - a = (b - a) / (2 : CReal) := by
  have h2Ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2Ne]

public theorem vk_cb_div2_le {x y : CReal} (h : x ≤ y) :
    x / (2 : CReal) ≤ y / (2 : CReal) := by
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  exact CReal.mul_le_mul_of_nonneg_right h (vkAlg_inv_pos vkAlg_zero_lt_two).1

public theorem vk_cb_inv_init (psiZ : List Int) : VkCbInv psiZ 0 ⟨-2, 1⟩ ⟨2, 1⟩ := by
  have hLo : vkAlgRatToReal ⟨-2, 1⟩ = -(2 : CReal) := by
    unfold vkAlgRatToReal
    change CReal.ofRat (-2) / (1 : CReal) = -CReal.ofRat 2
    rw [CReal.div_eq_mul_inv, vkAlg_inv_one, CReal.mul_one, ← CReal.ofRat_neg]
  have hHi : vkAlgRatToReal ⟨2, 1⟩ = (2 : CReal) := by
    unfold vkAlgRatToReal
    change CReal.ofRat 2 / (1 : CReal) = CReal.ofRat 2
    rw [CReal.div_eq_mul_inv, vkAlg_inv_one, CReal.mul_one]
  have hSub : (2 : CReal) - -(2 : CReal) = (4 : CReal) / vkAlgRealPow (2 : CReal) 0 := by
    change CReal.ofRat 2 - -CReal.ofRat 2 = CReal.ofRat 4 / (1 : CReal)
    rw [CReal.div_eq_mul_inv, vkAlg_inv_one, CReal.mul_one, CReal.sub_eq_add_neg,
      CReal.neg_neg, ← CReal.ofRat_add]; congr 1; grind
  have hLe2 : -(2 : CReal) ≤ (2 : CReal) := by
    change -CReal.ofRat 2 ≤ CReal.ofRat 2
    rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff (-2) 2).mpr (by decide)
  refine ⟨rfl, by rw [hLo]; exact CReal.le_refl _,
    by rw [hLo, hHi]; exact hLe2, by rw [hHi]; exact CReal.le_refl _,
    by rw [hLo, hHi, hSub]; exact CReal.le_refl _,
    fun _ α h1 h2 _ _ => ⟨by rw [hLo]; exact h1.1, by rw [hHi]; exact h2, fun r hr1 hr2 => by
      rw [hHi] at hr1; exact absurd (CReal.le_antisymm hr2 hr1.1) hr1.2.symm⟩⟩

public theorem vk_cb_inv_up {psiZ : List Int} {step : Nat} {lo hi : VkAlgRat} {upCnt : Nat}
    (hInv : VkCbInv psiZ step lo hi) (hLoV : lo.Valid) (hUp : 0 < upCnt)
    (hRoots : vkAlgRealRootsIn psiZ (vkAlgRatToReal ⟨lo.num + hi.num, lo.den + lo.den⟩)
      (vkAlgRatToReal hi) upCnt) :
    VkCbInv psiZ (step + 1) ⟨lo.num + hi.num, lo.den + lo.den⟩
      ⟨hi.num + hi.num, lo.den + lo.den⟩ := by
  obtain ⟨hDen, h1, h2, h3, hW, hMax⟩ := hInv
  have hMid : vkAlgRatToReal ⟨lo.num + hi.num, lo.den + lo.den⟩ =
      (vkAlgRatToReal lo + vkAlgRatToReal hi) / (2 : CReal) := by
    have h := vkReal_mid_val (n1 := lo.num) (n2 := hi.num) hLoV
    rw [show (⟨hi.num, lo.den⟩ : VkAlgRat) = hi from by cases hi; dsimp at hDen; subst hDen; rfl]
      at h
    exact h
  have hHiD : vkAlgRatToReal ⟨hi.num + hi.num, lo.den + lo.den⟩ = vkAlgRatToReal hi := by
    rw [vkReal_rat_dbl_eq hLoV]
    rw [show (⟨hi.num, lo.den⟩ : VkAlgRat) = hi from by cases hi; dsimp at hDen; subst hDen; rfl]
  have ⟨hM1, hM2⟩ := vk_cb_half_le h2
  refine ⟨rfl, by rw [hMid]; exact CReal.le_trans h1 hM1, by rw [hMid, hHiD]; exact hM2,
    by rw [hHiD]; exact h3, ?_, fun hNe α ha1 ha2 ha0 haMax => ?_⟩
  · rw [hMid, hHiD, vk_cb_half_diff_hi, ← vkReal_div_pow2_succ]; exact vk_cb_div2_le hW
  · obtain ⟨_, hAHi, hNoHi⟩ := hMax hNe α ha1 ha2 ha0 haMax
    obtain ⟨rs, _, hRLen, hRIff⟩ := hRoots.2 hNe
    cases rs with
    | nil => simp at hRLen; omega
    | cons r0 tail =>
      obtain ⟨hMidLt, hR0Hi, hR0Root⟩ := (hRIff r0).mp (by simp)
      have hR0LeA : r0 ≤ α := by
        rcases CReal.le_total r0 α with h | h
        · exact h
        · by_cases heq : r0 = α
          · exact heq ▸ CReal.le_refl _
          · exact absurd hR0Root (haMax r0 ⟨h, Ne.symm heq⟩ (CReal.le_trans hR0Hi h3))
      exact ⟨CReal.le_trans hMidLt.1 hR0LeA, by rw [hHiD]; exact hAHi,
        fun r hr1 hr2 => hNoHi r (by rwa [hHiD] at hr1) hr2⟩

public theorem vk_cb_inv_eq {psiZ : List Int} {step : Nat} {lo hi : VkAlgRat}
    (hInv : VkCbInv psiZ step lo hi) (hLoV : lo.Valid)
    (hRoots : vkAlgRealRootsIn psiZ (vkAlgRatToReal ⟨lo.num + hi.num, lo.den + lo.den⟩)
      (vkAlgRatToReal hi) 0)
    (hSm0 : vkAlgIntSign (vkAlgEvalPoly1Hom psiZ (lo.num + hi.num) (lo.den + lo.den)) = 0) :
    VkCbInv psiZ 20 ⟨lo.num + hi.num, lo.den + lo.den⟩
      ⟨lo.num + hi.num, lo.den + lo.den⟩ := by
  obtain ⟨hDen, h1, h2, h3, _, hMax⟩ := hInv
  let mid : VkAlgRat := ⟨lo.num + hi.num, lo.den + lo.den⟩
  have hMidV : mid.Valid := by dsimp [mid, VkAlgRat.Valid] at *; omega
  have hMid : vkAlgRatToReal mid = (vkAlgRatToReal lo + vkAlgRatToReal hi) / (2 : CReal) := by
    have h := vkReal_mid_val (n1 := lo.num) (n2 := hi.num) hLoV
    rw [show (⟨hi.num, lo.den⟩ : VkAlgRat) = hi from by cases hi; dsimp at hDen; subst hDen; rfl]
      at h
    exact h
  have ⟨hM1, hM2⟩ := vk_cb_half_le h2
  have hEval0 : vkAlgEvalPoly1Real psiZ (vkAlgRatToReal mid) = 0 := by
    have hs := vkReal_eval_sgn_real psiZ hMidV
    dsimp only [mid] at hs; rw [hSm0] at hs
    exact vkReal_realSign_eq_iff.2.1.mp hs.symm
  have h0Le : (0 : CReal) ≤ (4 : CReal) / vkAlgRealPow (2 : CReal) 20 := by
    rw [CReal.div_eq_mul_inv]
    have h4 : (0 : CReal) ≤ (4 : CReal) := (CReal.ofRat_le_iff 0 4).mpr (by decide)
    have hm := CReal.mul_le_mul_of_nonneg_right h4 (vkAlg_inv_pos (vkReal_pow2_pos 20)).1
    rwa [CReal.zero_mul] at hm
  refine ⟨rfl, by rw [hMid]; exact CReal.le_trans h1 hM1, CReal.le_refl _,
    by rw [hMid]; exact CReal.le_trans hM2 h3,
    by rw [CReal.sub_self]; exact h0Le, fun hNe α ha1 ha2 ha0 haMax => ?_⟩
  obtain ⟨_, hAHi, hNoHi⟩ := hMax hNe α ha1 ha2 ha0 haMax
  obtain ⟨rs, _, hRLen, hRIff⟩ := hRoots.2 hNe
  have hNil : rs = [] := List.eq_nil_of_length_eq_zero hRLen
  have hNoMidHi : ∀ r : CReal, vkAlgRatToReal mid < r → r ≤ vkAlgRatToReal hi →
      vkAlgEvalPoly1Real psiZ r ≠ 0 := fun r hr1 hr2 hr0 => by
    have hmem := (hRIff r).mpr ⟨hr1, hr2, hr0⟩; rw [hNil] at hmem; simp at hmem
  have hMidLeA : vkAlgRatToReal mid ≤ α := by
    rcases CReal.le_total (vkAlgRatToReal mid) α with h | h
    · exact h
    · by_cases heq : vkAlgRatToReal mid = α
      · exact heq ▸ CReal.le_refl _
      · exact absurd hEval0 (haMax _ ⟨h, Ne.symm heq⟩ (by rw [hMid]; exact CReal.le_trans hM2 h3))
  have hALeMid : α ≤ vkAlgRatToReal mid := by
    rcases CReal.le_total α (vkAlgRatToReal mid) with h | h
    · exact h
    · by_cases heq : α = vkAlgRatToReal mid
      · exact heq ▸ CReal.le_refl _
      · exact absurd ha0 (hNoMidHi α ⟨h, Ne.symm heq⟩ hAHi)
  refine ⟨hMidLeA, hALeMid, fun r hr1 hr2 => ?_⟩
  rcases CReal.le_total r (vkAlgRatToReal hi) with h | h
  · exact hNoMidHi r hr1 h
  · by_cases heq : r = vkAlgRatToReal hi
    · exact hNoMidHi r hr1 (heq ▸ CReal.le_refl _)
    · exact hNoHi r ⟨h, Ne.symm heq⟩ hr2

public theorem vk_cb_inv_lo {psiZ : List Int} {step : Nat} {lo hi : VkAlgRat}
    (hInv : VkCbInv psiZ step lo hi) (hLoV : lo.Valid)
    (hRoots : vkAlgRealRootsIn psiZ (vkAlgRatToReal ⟨lo.num + hi.num, lo.den + lo.den⟩)
      (vkAlgRatToReal hi) 0)
    (hSmNe : vkAlgIntSign (vkAlgEvalPoly1Hom psiZ (lo.num + hi.num) (lo.den + lo.den)) ≠ 0) :
    VkCbInv psiZ (step + 1) ⟨lo.num + lo.num, lo.den + lo.den⟩
      ⟨lo.num + hi.num, lo.den + lo.den⟩ := by
  obtain ⟨hDen, h1, h2, h3, hW, hMax⟩ := hInv
  let mid : VkAlgRat := ⟨lo.num + hi.num, lo.den + lo.den⟩
  have hMid : vkAlgRatToReal mid = (vkAlgRatToReal lo + vkAlgRatToReal hi) / (2 : CReal) := by
    have h := vkReal_mid_val (n1 := lo.num) (n2 := hi.num) hLoV
    rw [show (⟨hi.num, lo.den⟩ : VkAlgRat) = hi from by cases hi; dsimp at hDen; subst hDen; rfl]
      at h
    exact h
  have hLoD : vkAlgRatToReal ⟨lo.num + lo.num, lo.den + lo.den⟩ = vkAlgRatToReal lo :=
    vkReal_rat_dbl_eq hLoV
  have ⟨hM1, hM2⟩ := vk_cb_half_le h2
  refine ⟨rfl, by rw [hLoD]; exact h1, by rw [hLoD, hMid]; exact hM1,
    by rw [hMid]; exact CReal.le_trans hM2 h3, ?_, fun hNe α ha1 ha2 ha0 haMax => ?_⟩
  · rw [hLoD, hMid, vk_cb_half_diff_lo, ← vkReal_div_pow2_succ]; exact vk_cb_div2_le hW
  · obtain ⟨hALo, hAHi, hNoHi⟩ := hMax hNe α ha1 ha2 ha0 haMax
    obtain ⟨rs, _, hRLen, hRIff⟩ := hRoots.2 hNe
    have hNil : rs = [] := List.eq_nil_of_length_eq_zero hRLen
    have hNoMidHi : ∀ r : CReal, vkAlgRatToReal mid < r → r ≤ vkAlgRatToReal hi →
        vkAlgEvalPoly1Real psiZ r ≠ 0 := fun r hr1 hr2 hr0 => by
      have hmem := (hRIff r).mpr ⟨hr1, hr2, hr0⟩; rw [hNil] at hmem; simp at hmem
    have hALeMid : α ≤ vkAlgRatToReal mid := by
      rcases CReal.le_total α (vkAlgRatToReal mid) with h | h
      · exact h
      · by_cases heq : α = vkAlgRatToReal mid
        · exact heq ▸ CReal.le_refl _
        · exact absurd ha0 (hNoMidHi α ⟨h, Ne.symm heq⟩ hAHi)
    refine ⟨by rw [hLoD]; exact hALo, hALeMid, fun r hr1 hr2 => ?_⟩
    rcases CReal.le_total r (vkAlgRatToReal hi) with h | h
    · exact hNoMidHi r hr1 h
    · by_cases heq : r = vkAlgRatToReal hi
      · exact hNoMidHi r hr1 (heq ▸ CReal.le_refl _)
      · exact hNoHi r ⟨h, Ne.symm heq⟩ hr2

public theorem vk_cb_rat_half {n d : Int} (hd : 0 < d) :
    (2 : CReal) * vkAlgRatToReal ⟨n, d + d⟩ = vkAlgRatToReal ⟨n, d⟩ := by
  have hdNe : CReal.ofRat (d : Rat) ≠ 0 := (vkAlg_ofInt_pos hd).2.symm
  have h2Ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  have h2d : d + d = d * 2 := by omega
  have h2c : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
  unfold vkAlgRatToReal
  rw [h2d, vkAlg_ofInt_mul, h2c, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  have hmul : ((2 : CReal) * (CReal.ofRat (n : Rat) * (CReal.ofRat (d : Rat) * (2 : CReal))⁻¹)) *
      (CReal.ofRat (d : Rat) * (2 : CReal)) =
      (CReal.ofRat (n : Rat) * (CReal.ofRat (d : Rat))⁻¹) *
        (CReal.ofRat (d : Rat) * (2 : CReal)) := by
    have h2dNe : CReal.ofRat (d : Rat) * (2 : CReal) ≠ 0 := fun h0 =>
      (CReal.mul_eq_zero_iff.mp h0).elim hdNe h2Ne
    rw [CReal.mul_assoc (2 : CReal), CReal.mul_assoc (CReal.ofRat (n : Rat)),
      CReal.inv_mul_cancel h2dNe, CReal.mul_one, CReal.mul_assoc (CReal.ofRat (n : Rat)),
      ← CReal.mul_assoc (CReal.ofRat (d : Rat))⁻¹, CReal.inv_mul_cancel hdNe, CReal.one_mul,
      CReal.mul_comm (2 : CReal)]
  have h2dNe : CReal.ofRat (d : Rat) * (2 : CReal) ≠ 0 := fun h0 =>
    (CReal.mul_eq_zero_iff.mp h0).elim hdNe h2Ne
  have := congrArg (· * (CReal.ofRat (d : Rat) * (2 : CReal))⁻¹) hmul
  simpa [CReal.mul_assoc, CReal.mul_inv_cancel h2dNe, CReal.mul_one] using this

public theorem vk_cb_sq_div {n d : Int} (hd : 0 < d) :
    vkAlgRatToReal ⟨n, d⟩ * vkAlgRatToReal ⟨n, d⟩ = vkAlgRatToReal ⟨n * n, d * d⟩ := by
  have hdNe : CReal.ofRat (d : Rat) ≠ 0 := (vkAlg_ofInt_pos hd).2.symm
  have hd2Ne : CReal.ofRat (d : Rat) * CReal.ofRat (d : Rat) ≠ 0 := fun h0 =>
    (CReal.mul_eq_zero_iff.mp h0).elim hdNe hdNe
  unfold vkAlgRatToReal
  rw [vkAlg_ofInt_mul, vkAlg_ofInt_mul]
  grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hdNe, CReal.mul_inv_cancel hd2Ne]

public theorem vk_cb_one_sub_rat {a b : Int} (hb : 0 < b) :
    vkAlgRatToReal ⟨b - a, b⟩ = (1 : CReal) - vkAlgRatToReal ⟨a, b⟩ := by
  have hbNe : CReal.ofRat (b : Rat) ≠ 0 := (vkAlg_ofInt_pos hb).2.symm
  unfold vkAlgRatToReal
  rw [vkAlg_ofInt_sub, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.sub_mul,
    CReal.mul_inv_cancel hbNe]

public theorem vk_cb_rat_self_one {b : Int} (hb : 0 < b) :
    vkAlgRatToReal ⟨b, b⟩ = (1 : CReal) := by
  unfold vkAlgRatToReal; rw [CReal.div_eq_mul_inv, CReal.mul_inv_cancel (vkAlg_ofInt_pos hb).2.symm]

public theorem vk_cb_rat_le_of_same_den {a b d : Int} (hd : 0 < d)
    (h : vkAlgRatToReal ⟨a, d⟩ ≤ vkAlgRatToReal ⟨b, d⟩) : a ≤ b := by
  unfold vkAlgRatToReal at h
  have hdp := vkAlg_ofInt_pos hd
  have hm := CReal.mul_le_mul_of_nonneg_right h hdp.1
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_assoc,
    CReal.inv_mul_cancel hdp.2.symm, CReal.mul_one, CReal.mul_one] at hm
  exact_mod_cast (CReal.ofRat_le_iff _ _).mp hm

public theorem vk_cb_num_neg_iff {limbs : List Nat} {n d : VkAlgNumModel}
    (hIn : VkAlgRatInArena ⟨limbs, limbs.length, limbs.length⟩ ⟨n, d⟩ ∨
      (VkAlgNumWf limbs n ∧ VkAlgNumWf limbs d ∧ 0 < d.len ∧ d.neg = 0)) :
    (n.neg = 1 ↔ vkAlgRatToReal (VkAlgRatModel.toRat limbs ⟨n, d⟩) < 0) ∧
    (n.neg = 0 ↔ (0 : CReal) ≤ vkAlgRatToReal (VkAlgRatModel.toRat limbs ⟨n, d⟩)) := by
  have ⟨hWfN, hWfD, hDL, hDN⟩ : VkAlgNumWf limbs n ∧ VkAlgNumWf limbs d ∧ 0 < d.len ∧ d.neg = 0 :=
    hIn.elim (fun h => ⟨h.1.2, h.2.1.2, h.2.2.1, h.2.2.2⟩) id
  have hdPos : 0 < vkAlgNumVal limbs d := (vkAlgNumVal_gt_zero_iff hWfD).mpr ⟨hDL, hDN⟩
  have hdp := vkAlg_ofInt_pos hdPos
  have hneg1 : n.neg = 1 ↔ vkAlgNumVal limbs n < 0 := by
    rw [vkAlgNumVal_lt_zero_iff hWfN]
    refine ⟨fun h1 => ⟨Nat.pos_of_ne_zero fun h0 => by
        have := hWfN.2.2.2.1 h0; omega, h1⟩, fun h => h.2⟩
  have hlt : vkAlgNumVal limbs n < 0 ↔
      vkAlgRatToReal (VkAlgRatModel.toRat limbs ⟨n, d⟩) < 0 := by
    unfold vkAlgRatToReal VkAlgRatModel.toRat; dsimp only
    rw [CReal.div_eq_mul_inv]
    constructor
    · intro hn
      have hnp : CReal.ofRat ((vkAlgNumVal limbs n : Int) : Rat) < 0 :=
        ⟨(CReal.ofRat_le_iff _ 0).mpr (by exact_mod_cast Int.le_of_lt hn), fun h0 => by
          have := Rat.intCast_inj.mp (CReal.ofRat_inj.mp h0); omega⟩
      have h1 := vkAlg_mul_lt_of_pos_right hnp (vkAlg_inv_pos hdp)
      rwa [CReal.zero_mul] at h1
    · intro hq
      have h1 := vkAlg_mul_lt_of_pos_right hq hdp
      rw [CReal.zero_mul, CReal.mul_assoc, CReal.inv_mul_cancel hdp.2.symm, CReal.mul_one] at h1
      have hle : vkAlgNumVal limbs n ≤ 0 := by exact_mod_cast (CReal.ofRat_le_iff _ 0).mp h1.1
      have hne : vkAlgNumVal limbs n ≠ 0 := fun h0 => h1.2 (by rw [h0]; rfl)
      omega
  have hneg0 : n.neg = 0 ↔ ¬ (n.neg = 1) := by have := hWfN.2.2.1; omega
  have hge : (0 : CReal) ≤ vkAlgRatToReal (VkAlgRatModel.toRat limbs ⟨n, d⟩) ↔
      ¬ (vkAlgRatToReal (VkAlgRatModel.toRat limbs ⟨n, d⟩) < 0) :=
    ⟨fun h hlt => hlt.2 (CReal.le_antisymm hlt.1 h), fun hn =>
      (CReal.le_total _ 0).elim (fun h => by
        by_cases he : vkAlgRatToReal (VkAlgRatModel.toRat limbs ⟨n, d⟩) = 0
        · exact he ▸ CReal.le_refl _
        · exact absurd ⟨h, he⟩ hn) id⟩
  exact ⟨hneg1.trans hlt, by rw [hneg0, hneg1, hlt, hge]⟩

public theorem vk_cb_bracket_finish {psiZ : List Int} {lo hi : VkAlgRat}
    {st : VkAlgArenaState} {cLo cHi s2Lo s2Hi sLo sHi : VkAlgRatModel}
    {maxVal minVal : Int}
    (hInv : VkCbInv psiZ 20 lo hi) (hLoV : lo.Valid)
    (hCLoWf : VkAlgNumWf st.limbs cLo.num ∧ VkAlgNumWf st.limbs cLo.den ∧
      0 < cLo.den.len ∧ cLo.den.neg = 0)
    (hCHiWf : VkAlgNumWf st.limbs cHi.num ∧ VkAlgNumWf st.limbs cHi.den ∧
      0 < cHi.den.len ∧ cHi.den.neg = 0)
    (hCLoEq : cLo.toRat st.limbs = ⟨lo.num, lo.den + lo.den⟩)
    (hCHiEq : cHi.toRat st.limbs = ⟨hi.num, lo.den + lo.den⟩)
    (hMaxDef : (vkAlgNumVal st.limbs cHi.num * vkAlgNumVal st.limbs cHi.num ≤
        vkAlgNumVal st.limbs cLo.num * vkAlgNumVal st.limbs cLo.num →
        maxVal = vkAlgNumVal st.limbs cLo.num * vkAlgNumVal st.limbs cLo.num) ∧
      (vkAlgNumVal st.limbs cLo.num * vkAlgNumVal st.limbs cLo.num ≤
        vkAlgNumVal st.limbs cHi.num * vkAlgNumVal st.limbs cHi.num →
        maxVal = vkAlgNumVal st.limbs cHi.num * vkAlgNumVal st.limbs cHi.num))
    (hMinDef : (vkAlgNumVal st.limbs cLo.num * vkAlgNumVal st.limbs cLo.num ≤
        vkAlgNumVal st.limbs cHi.num * vkAlgNumVal st.limbs cHi.num →
        minVal = vkAlgNumVal st.limbs cLo.num * vkAlgNumVal st.limbs cLo.num) ∧
      (vkAlgNumVal st.limbs cHi.num * vkAlgNumVal st.limbs cHi.num ≤
        vkAlgNumVal st.limbs cLo.num * vkAlgNumVal st.limbs cLo.num →
        minVal = vkAlgNumVal st.limbs cHi.num * vkAlgNumVal st.limbs cHi.num))
    (hS2LoEq : s2Lo.toRat st.limbs =
      ⟨(lo.den + lo.den) * (lo.den + lo.den) - maxVal, (lo.den + lo.den) * (lo.den + lo.den)⟩)
    (hS2HiStrad : cLo.num.neg = 1 → cHi.num.neg = 0 →
      s2Hi.toRat st.limbs =
        ⟨(lo.den + lo.den) * (lo.den + lo.den), (lo.den + lo.den) * (lo.den + lo.den)⟩)
    (hS2HiNo : ¬ (cLo.num.neg = 1 ∧ cHi.num.neg = 0) →
      s2Hi.toRat st.limbs =
        ⟨(lo.den + lo.den) * (lo.den + lo.den) - minVal, (lo.den + lo.den) * (lo.den + lo.den)⟩)
    (hSqLo : vkAlgSqrtBoundOk (vkAlgRatToReal (s2Lo.toRat st.limbs))
      (vkAlgRatToReal (sLo.toRat st.limbs)) 0)
    (hSqHi : vkAlgSqrtBoundOk (vkAlgRatToReal (s2Hi.toRat st.limbs))
      (vkAlgRatToReal (sHi.toRat st.limbs)) 1) :
    vkAlgCycloBracketOk psiZ (cLo.toRat st.limbs) (cHi.toRat st.limbs)
      (sLo.toRat st.limbs) (sHi.toRat st.limbs) := by
  obtain ⟨hDen, h1, h2, h3, hW, hMax⟩ := hInv
  have h2CLo : (2 : CReal) * vkAlgRatToReal (cLo.toRat st.limbs) = vkAlgRatToReal lo := by
    rw [hCLoEq]; exact vk_cb_rat_half hLoV
  have h2CHi : (2 : CReal) * vkAlgRatToReal (cHi.toRat st.limbs) = vkAlgRatToReal hi := by
    rw [hCHiEq, vk_cb_rat_half hLoV]
    rw [show (⟨hi.num, lo.den⟩ : VkAlgRat) = hi from by cases hi; dsimp at hDen; subst hDen; rfl]
  have h2Ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  have hDiv2 : ∀ x y : CReal, (2 : CReal) * x ≤ y → x ≤ y / (2 : CReal) := fun x y h => by
    have hm := vk_cb_div2_le h
    have heq : (2 : CReal) * x / (2 : CReal) = x := by
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2Ne]
    rwa [heq] at hm
  have hDiv2L : ∀ x y : CReal, x ≤ (2 : CReal) * y → x / (2 : CReal) ≤ y := fun x y h => by
    have hm := vk_cb_div2_le h
    have heq : (2 : CReal) * y / (2 : CReal) = y := by
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2Ne]
    rwa [heq] at hm
  have hc1 : -(1 : CReal) ≤ vkAlgRatToReal (cLo.toRat st.limbs) := by
    have h := hDiv2L (-(2 : CReal)) _ (by rw [h2CLo]; exact h1)
    rwa [show -(2 : CReal) / (2 : CReal) = -(1 : CReal) by
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2Ne]] at h
  have hc2 : vkAlgRatToReal (cLo.toRat st.limbs) ≤ vkAlgRatToReal (cHi.toRat st.limbs) := by
    have h := vk_cb_div2_le (by rw [← h2CLo, ← h2CHi] at h2; exact h2)
    have e1 : (2 : CReal) * vkAlgRatToReal (cLo.toRat st.limbs) / (2 : CReal) =
        vkAlgRatToReal (cLo.toRat st.limbs) := by
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2Ne]
    have e2 : (2 : CReal) * vkAlgRatToReal (cHi.toRat st.limbs) / (2 : CReal) =
        vkAlgRatToReal (cHi.toRat st.limbs) := by
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2Ne]
    rwa [e1, e2] at h
  have hc3 : vkAlgRatToReal (cHi.toRat st.limbs) ≤ (1 : CReal) := by
    have h := hDiv2 _ (2 : CReal) (by rw [h2CHi]; exact h3)
    rwa [show (2 : CReal) / (2 : CReal) = (1 : CReal) by
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2Ne]] at h
  have hcW : vkAlgRatToReal (cHi.toRat st.limbs) - vkAlgRatToReal (cLo.toRat st.limbs) ≤
      (1 : CReal) / vkAlgRealPow (2 : CReal) 19 := by
    have hsub : (2 : CReal) * (vkAlgRatToReal (cHi.toRat st.limbs) -
        vkAlgRatToReal (cLo.toRat st.limbs)) = vkAlgRatToReal hi - vkAlgRatToReal lo := by
      rw [CReal.mul_sub, h2CHi, h2CLo]
    have h := hDiv2 _ _ (by rw [hsub]; exact hW)
    have hEq : ((4 : CReal) / vkAlgRealPow (2 : CReal) 20) / (2 : CReal) =
        (1 : CReal) / vkAlgRealPow (2 : CReal) 19 := by
      rw [vkReal_div_pow2_succ]
      have h21 : vkAlgRealPow (2 : CReal) 21 = (4 : CReal) * vkAlgRealPow (2 : CReal) 19 := by
        change (2 : CReal) * ((2 : CReal) * vkAlgRealPow (2 : CReal) 19) = _
        have h4 : (2 : CReal) * (2 : CReal) = (4 : CReal) := by
          change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
          rw [← CReal.ofRat_mul]; congr 1; grind
        rw [← CReal.mul_assoc, h4]
      have h4Ne : (4 : CReal) ≠ 0 := (vkAlg_ofInt_pos (z := 4) (by omega)).2.symm
      have hp19Ne := (vkReal_pow2_pos 19).2.symm
      have h4pNe : (4 : CReal) * vkAlgRealPow (2 : CReal) 19 ≠ 0 := fun h0 =>
        (CReal.mul_eq_zero_iff.mp h0).elim h4Ne hp19Ne
      rw [h21]
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h4Ne, CReal.mul_inv_cancel hp19Ne,
        CReal.mul_inv_cancel h4pNe]
    rwa [hEq] at h
  have hd2Pos : 0 < lo.den + lo.den := by unfold VkAlgRat.Valid at hLoV; omega
  have hddPos : 0 < (lo.den + lo.den) * (lo.den + lo.den) := Int.mul_pos hd2Pos hd2Pos
  have hCLoN : vkAlgNumVal st.limbs cLo.num = lo.num := congrArg VkAlgRat.num hCLoEq
  have hCHiN : vkAlgNumVal st.limbs cHi.num = hi.num := congrArg VkAlgRat.num hCHiEq
  have hCLoSq : vkAlgRatToReal (cLo.toRat st.limbs) * vkAlgRatToReal (cLo.toRat st.limbs) =
      vkAlgRatToReal ⟨lo.num * lo.num, (lo.den + lo.den) * (lo.den + lo.den)⟩ := by
    rw [hCLoEq]; exact vk_cb_sq_div hd2Pos
  have hCHiSq : vkAlgRatToReal (cHi.toRat st.limbs) * vkAlgRatToReal (cHi.toRat st.limbs) =
      vkAlgRatToReal ⟨hi.num * hi.num, (lo.den + lo.den) * (lo.den + lo.den)⟩ := by
    rw [hCHiEq]; exact vk_cb_sq_div hd2Pos
  have hNegLo := (vk_cb_num_neg_iff (Or.inr hCLoWf)).1
  have hNegHi := (vk_cb_num_neg_iff (Or.inr hCHiWf)).2
  have hSin := vkAlg_cyclo_sin_interval_ok hc1 hc2 hc3
    (fun hle => by
      rw [hCLoSq, hCHiSq] at hle
      have hiLe := vk_cb_rat_le_of_same_den hddPos hle
      rw [hS2LoEq, hMaxDef.1 (by rw [hCLoN, hCHiN]; exact hiLe), hCLoN,
        vk_cb_one_sub_rat hddPos, hCLoSq])
    (fun hle => by
      rw [hCLoSq, hCHiSq] at hle
      have hiLe := vk_cb_rat_le_of_same_den hddPos hle
      rw [hS2LoEq, hMaxDef.2 (by rw [hCLoN, hCHiN]; exact hiLe), hCHiN,
        vk_cb_one_sub_rat hddPos, hCHiSq])
    (fun hlt hge => by
      rw [hS2HiStrad (hNegLo.mpr hlt) (hNegHi.mpr hge), vk_cb_rat_self_one hddPos])
    (fun hNot hle => by
      have hNotN : ¬ (cLo.num.neg = 1 ∧ cHi.num.neg = 0) := fun ⟨h1, h2⟩ =>
        hNot ⟨hNegLo.mp h1, hNegHi.mp h2⟩
      rw [hCLoSq, hCHiSq] at hle
      have hiLe := vk_cb_rat_le_of_same_den hddPos hle
      rw [hS2HiNo hNotN, hMinDef.1 (by rw [hCLoN, hCHiN]; exact hiLe), hCLoN,
        vk_cb_one_sub_rat hddPos, hCLoSq])
    (fun hNot hle => by
      have hNotN : ¬ (cLo.num.neg = 1 ∧ cHi.num.neg = 0) := fun ⟨h1, h2⟩ =>
        hNot ⟨hNegLo.mp h1, hNegHi.mp h2⟩
      rw [hCLoSq, hCHiSq] at hle
      have hiLe := vk_cb_rat_le_of_same_den hddPos hle
      rw [hS2HiNo hNotN, hMinDef.2 (by rw [hCLoN, hCHiN]; exact hiLe), hCHiN,
        vk_cb_one_sub_rat hddPos, hCHiSq])
    hSqLo hSqHi
  refine ⟨hc1, hc2, hc3, hcW, hSin.1, hSin.2.1, hSin.2.2.1, hSin.2.2.2,
    fun hNe α ha1 ha2 ha0 haMax => by
      rw [h2CLo, h2CHi]; exact hMax hNe α ha1 ha2 ha0 haMax⟩

end VkCbGrindField

public theorem vk_ct_call_sqrt_ret {Γ : Env}
    (hSqrt : Γ.Has "brep_vkalg_bisect_sqrt_bound" brepVkAlgBisectSqrtBoundSpec)
    {arenaPtr tgtPtr outPtr scrPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {upBv : BitVec 64} {nCap pCap bCap rCap : Nat}
    {st : VkAlgArenaState} {tgt : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInT : VkAlgRatInArena st tgt)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRatSlot outPtr ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ VkAlgRatAt tgtPtr tgt ⋆ R) m)
    (hSRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatSlot outPtr ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ VkAlgRatAt tgtPtr tgt ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgRatModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgRatInArena st' res →
      vkAlgSqrtBoundOk (vkAlgRatToReal (tgt.toRat st.limbs))
        (vkAlgRatToReal (res.toRat st'.limbs)) upBv.toNat →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatAt outPtr res ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ VkAlgRatAt tgtPtr tgt ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_bisect_sqrt_bound"
      (Arg.var arenaPtr, Arg.var tgtPtr, Arg.imm upBv, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hm' : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRatSlot outPtr ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 15)) 8 ⋆
      (VkAlgRatAt tgtPtr tgt ⋆ R)) m := by
    rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl]; exact fperm% hm
  apply wp_call_of_spec; apply hSqrt; dsimp only [vals, Arg.val, brepVkAlgBisectSqrtBoundSpec]
  refine ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    st, tgt, VkAlgRatAt tgtPtr tgt ⋆ R, hInT, hm', fun mF hmF => ?_, ?_⟩
  · obtain ⟨mT, mR, hu, hdj, hT, hR⟩ := sep_iff.mp hmF
    exact ⟨vkAlgRatAt_to_ro hmF,
      vkAlgScratchHdrRoAt_lift (sep_iff.mpr ⟨mT, mR, hu, hdj, hT, rfl⟩) (hSRo mR hR)⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      have hE := h1Err hNe
      rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl] at hE
      exact hErr rc st' m' hRc hNe hWf' hExt' (fperm% hE)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hSqOk, hO⟩ := h1Ok h1
      rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl] at hO
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hSqOk (fperm% hO)

public theorem vk_cb_tail_sin_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hSqrt : Γ.Has "brep_vkalg_bisect_sqrt_bound" brepVkAlgBisectSqrtBoundSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap outCap : Nat}
    {st stP st4 st7 st8 stS : VkAlgArenaState}
    {psi : List VkAlgNumModel} {cLo cHi s2Lo : VkAlgRatModel}
    {t12 t13 t14 s2HiN : VkAlgNumModel} {mR mS : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {hc : _}
    (hRm : R mR)
    (hSRoR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hWfP : stP.Wf) (hWf4 : st4.Wf) (hWf7 : st7.Wf) (hWf8 : st8.Wf) (hWfS : stS.Wf)
    (hExt07 : st.Extends st7) (hExtP4 : stP.Extends st4) (hExt47 : st4.Extends st7)
    (hExt8 : st7.Extends st8) (hExtS : st8.Extends stS)
    (hInCLo4 : VkAlgRatInArena st4 cLo) (hInCHi4 : VkAlgRatInArena st4 cHi)
    (hInT12_7 : VkAlgNumInArena st7 t12) (hT12Len : 0 < t12.len) (hT12Neg : t12.neg = 0)
    (hInS2Lo8 : VkAlgRatInArena st8 s2Lo) (hInS2HiN : VkAlgNumInArena stS s2HiN)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        vkAlgCycloBracketOk (psi.map (vkAlgNumVal st.limbs))
          (cLo'.toRat st'.limbs) (cHi'.toRat st'.limbs)
          (sLo'.toRat st'.limbs) (sHi'.toRat st'.limbs) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hBrkOk : ∀ (st10 : VkAlgArenaState) (sLo sHi : VkAlgRatModel),
      st10.Wf → stS.Extends st10 →
      vkAlgSqrtBoundOk (vkAlgRatToReal (s2Lo.toRat stS.limbs))
        (vkAlgRatToReal (sLo.toRat st10.limbs)) 0 →
      vkAlgSqrtBoundOk
        (vkAlgRatToReal ((⟨s2HiN, { t12 with pad := 0 }⟩ : VkAlgRatModel).toRat stS.limbs))
        (vkAlgRatToReal (sHi.toRat st10.limbs)) 1 →
      vkAlgCycloBracketOk (psi.map (vkAlgNumVal st.limbs))
        (cLo.toRat st10.limbs) (cHi.toRat st10.limbs)
        (sLo.toRat st10.limbs) (sHi.toRat st10.limbs))
    (hmS : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stS ⋆ VkAlgWordSlots tmpPtr 48 ⋆
      VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
      VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
      VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆
      VkAlgNumAt (ratsPtr + 896#64) s2HiN ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆
      VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) mS) :
    wp Γ Q X
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 896#64)) (Arg.imm 32#64)) fun p =>
       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p1 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.var p1.fst) (Arg.imm 32#64)) fun p2 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p2.fst)) fun p3 =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
         (Arg.var p.fst, Arg.var p3.fst, ()) fun _ =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 160)) fun p4 =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bisect_sqrt_bound"
         (Arg.var arenaPtr, Arg.var (ratsPtr + 832#64), Arg.imm 0, Arg.var p4.fst,
          Arg.var scrPtr, ()) fun rc =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1)) fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 224)) fun p5 =>
          Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bisect_sqrt_bound"
            (Arg.var arenaPtr, Arg.var (ratsPtr + 896#64), Arg.imm 1, Arg.var p5.fst,
             Arg.var scrPtr, ()) fun rc2 => Expr.ret (Arg.var rc2.fst, ()))) mS := by
  have hmSHide : VkAlgHide _ := ⟨hmS⟩; clear hmS
  sym =>
  fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨t12, _, fperm% hmSHide.val, fun mF hmF =>
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF), ?_⟩
    intro m10 hm10; clear hmSHide
    let s2Hi : VkAlgRatModel := ⟨s2HiN, { t12 with pad := 0 }⟩
    have hExt7S := vkAlgArenaExtends_trans hExt8 hExtS
    have hExt0S := vkAlgArenaExtends_trans hExt07 hExt7S
    have hInS2HiS : VkAlgRatInArena stS s2Hi :=
      ⟨hInS2HiN, vkAlgNumInArena_zeroPad
        (vkAlgNumInArena_extends hWf7 hWfS hExt7S hInT12_7).1, hT12Len, hT12Neg⟩
    obtain ⟨hInS2LoS, _⟩ := vkAlgRatInArena_extends hWf8 hWfS hExtS hInS2Lo8
    have hCHiS2 := vk_ct_ratAt_close (fperm% hm10 :
      (VkAlgNumAt (ratsPtr + 896#64) s2HiN ⋆
       VkAlgNumAt (ratsPtr + 896#64 + 32#64) { t12 with pad := 0 } ⋆ _) m10)
    have s12 := vkAlgNumAt_to_slot_sep (fperm% hCHiS2 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m10)
    have s13 := vkAlgNumAt_to_slot_sep (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m10)
    have s14 := vkAlgNumAt_to_slot_sep (fperm% s13 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m10)
    have hP16 := vk_ct_limbs_to_prefix16 (fperm% s14)
    have hm10Hide : VkAlgHide _ := ⟨hP16⟩; clear hm10 hCHiS2 s12 s13 s14 hP16
  fsteps_nogrp; ftactic =>
    (try dsimp only); try rw [show (160 : BitVec 64) = 160#64 from rfl]
    apply vk_ct_call_sqrt_ret (hSqrt := hSqrt) (hInT := hInS2LoS)
    · exact fperm% hm10Hide.val
    · exact fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR
    · intro rc9 st9 m9E hRc9 hNe9 hWf9 hExt9 hmE
      have sLo := vkAlgRatAt_to_slot_sep (fperm% hmE : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m9E)
      have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m9E)
      have s2L := vkAlgRatAt_to_slot_sep (fperm% sHi : (VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆ _) m9E)
      have s2H := vkAlgRatAt_to_slot_sep (fperm% s2L : (VkAlgRatAt (ratsPtr + 896#64) s2Hi ⋆ _) m9E)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% s2H : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m9E)
      exact hQ rc9 st9 m9E hRc9 hWf9 (vkAlgArenaExtends_trans hExt0S hExt9)
        (fun h => absurd h hNe9) (fun _ =>
          fperm% (vkAlg_sep_eq_to_pred hRm
            (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
    intro st9 sLo m9Ok hWf9 hExt9 hInSLo hSqLo hm9Ok; clear hm10Hide
    obtain ⟨hInS2Hi9, _⟩ := vkAlgRatInArena_extends hWfS hWf9 hExt9 hInS2HiS
    have s2L := vkAlgRatAt_to_slot_sep
      (fperm% hm9Ok : (VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆ _) m9Ok)
    have hm9Hide : VkAlgHide _ := ⟨s2L⟩; clear hm9Ok s2L
  fsteps_nogrp; ftactic =>
    (try dsimp only); try rw [show (224 : BitVec 64) = 224#64 from rfl]
    have hmTail : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st9 16 ⋆
        VkAlgRatSlot (outPtr + 224#64) ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 15)) 8 ⋆
        (VkAlgRatAt (ratsPtr + 896#64) s2Hi ⋆ VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
         VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
         VkAlgRatAt (outPtr + 160#64) sLo ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆ Eq mR)) m9Ok := by
      rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl]; exact fperm% hm9Hide.val
    apply wp_call_of_spec; apply hSqrt; dsimp only [vals, Arg.val, brepVkAlgBisectSqrtBoundSpec]
    refine ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, st9, s2Hi, _, hInS2Hi9, hmTail, fun mF hmF =>
        ⟨vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 896#64) s2Hi ⋆ _) mF),
         vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR⟩, ?_⟩
    intro rc10 st10 m10 hRc10 hWf10 hExt10 h10Ok h10Err
    have hExt010 := vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt0S hExt9) hExt10
    have hExt410 := vkAlgArenaExtends_trans
      (vkAlgArenaExtends_trans hExt47 (vkAlgArenaExtends_trans hExt7S hExt9)) hExt10
    have hExtP10 := vkAlgArenaExtends_trans hExtP4 hExt410
    exact hQ rc10 st10 m10 hRc10 hWf10 hExt010 (fun h1 => by
      obtain ⟨sHi, hInSHi, hSqHi, hm10Ok⟩ := h10Ok h1
      rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl] at hm10Ok
      have s2H := vkAlgRatAt_to_slot_sep
        (fperm% hm10Ok : (VkAlgRatAt (ratsPtr + 896#64) s2Hi ⋆ _) m10)
      have hPsi10 := vkAlgPoly1BufAt_extends hWfP hWf10 hExtP10
        (fperm% s2H : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m10)
      have hR48 := vk_cb_join_rats48 (fperm% hPsi10)
      have hFin := vkAlg_sep_eq_to_pred hRm (fperm% hR48 : (_ ⋆ Eq mR) m10)
      obtain ⟨hInCLo10, _⟩ := vkAlgRatInArena_extends hWf4 hWf10 hExt410 hInCLo4
      obtain ⟨hInCHi10, _⟩ := vkAlgRatInArena_extends hWf4 hWf10 hExt410 hInCHi4
      obtain ⟨hInSLo10, _⟩ := vkAlgRatInArena_extends hWf9 hWf10 hExt10 hInSLo
      have hSqLo10 : vkAlgSqrtBoundOk (vkAlgRatToReal (s2Lo.toRat stS.limbs))
          (vkAlgRatToReal (sLo.toRat st10.limbs)) 0 := by
        rw [vkReal_rat_extends hWf9 hWf10 hExt10 hInSLo]; exact hSqLo
      have hSqHi10 : vkAlgSqrtBoundOk (vkAlgRatToReal (s2Hi.toRat stS.limbs))
          (vkAlgRatToReal (sHi.toRat st10.limbs)) 1 := by
        rw [← vkReal_rat_extends hWfS hWf9 hExt9 hInS2HiS]; exact hSqHi
      refine ⟨cLo, cHi, sLo, sHi,
        hBrkOk st10 sLo sHi hWf10 (vkAlgArenaExtends_trans hExt9 hExt10) hSqLo10 hSqHi10, ?_⟩
      exact fperm% (vk_cb_frame_at_close hInCLo10 hInCHi10 hInSLo10 hInSHi (fperm% hFin)))
      (fun hne => by
      have hm10E := h10Err hne
      rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl] at hm10E
      have sCLo := vkAlgRatAt_to_slot_sep
        (fperm% hm10E : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m10)
      have sCHi := vkAlgRatAt_to_slot_sep
        (fperm% sCLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m10)
      have sSL := vkAlgRatAt_to_slot_sep
        (fperm% sCHi : (VkAlgRatAt (outPtr + 160#64) sLo ⋆ _) m10)
      have s2H := vkAlgRatAt_to_slot_sep
        (fperm% sSL : (VkAlgRatAt (ratsPtr + 896#64) s2Hi ⋆ _) m10)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% s2H : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m10)
      exact fperm% (vkAlg_sep_eq_to_pred hRm
        (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))

public theorem vk_cb_s2_if_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr minPtr : BitVec 64}
    {outCap : Nat} {st stP st7 st8 : VkAlgArenaState}
    {psi : List VkAlgNumModel} {cLo cHi s2Lo : VkAlgRatModel}
    {t12 t13 t14 : VkAlgNumModel} {mR m9 : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {Js : Cont [i64]} {hc1 hc2 hc3 : _}
    (hRm : R mR) (hWf7 : st7.Wf) (hWf8 : st8.Wf)
    (hExt07 : st.Extends st7) (hExt8 : st7.Extends st8)
    (hInT12_7 : VkAlgNumInArena st7 t12) (hInT13_7 : VkAlgNumInArena st7 t13)
    (hInT14 : VkAlgNumInArena st7 t14)
    (hMinP : minPtr = tmpPtr + 416#64 ∨ minPtr = tmpPtr + 448#64)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        vkAlgCycloBracketOk (psi.map (vkAlgNumVal st.limbs))
          (cLo'.toRat st'.limbs) (cHi'.toRat st'.limbs)
          (sLo'.toRat st'.limbs) (sHi'.toRat st'.limbs) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hJs : ∀ (x : BitVec 64) (mS : Mem 64),
      (∃ (stS : VkAlgArenaState) (s2HiN : VkAlgNumModel),
        stS.Wf ∧ st8.Extends stS ∧ VkAlgNumInArena stS s2HiN ∧
        (cLo.num.neg = 1 → cHi.num.neg = 0 →
          vkAlgNumVal stS.limbs s2HiN = vkAlgNumVal st7.limbs t12) ∧
        (¬ (cLo.num.neg = 1 ∧ cHi.num.neg = 0) →
          vkAlgNumVal stS.limbs s2HiN = vkAlgNumVal st7.limbs t12 -
            vkAlgNumVal st7.limbs (if minPtr = tmpPtr + 416#64 then t13 else t14)) ∧
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stS ⋆ VkAlgWordSlots tmpPtr 48 ⋆
         VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
         VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
         VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
         VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆
         VkAlgNumAt (ratsPtr + 896#64) s2HiN ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆
         VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) mS) →
      wp Γ Q X (Expr.jump Js (Arg.var x, ())) mS)
    (hm9 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st8 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
      VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
      VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
      VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆
      VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆
      VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m9) :
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _ =>
        Blocks.cons (fun _ =>
          Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p1 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p1.fst) (Arg.imm 32#64)) fun p2 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p2.fst)) fun p3 =>
          Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
            (Arg.var arenaPtr, Arg.var p3.fst, Arg.var minPtr, Arg.imm 1,
             Arg.var (ratsPtr + 896#64), ()) fun rc =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc.fst) (Arg.imm 1))
            fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
              (Expr.jump Js (Arg.var rc.fst, ()))) Blocks.nil)
        fun Jelse =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 48)) fun p1 =>
        Expr.load i64 (Arg.var p1.fst) fun ld1 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc2) (Arg.var ld1) (Arg.imm 1)) fun c1 =>
        Expr.jnz (Arg.var c1.fst)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 112)) fun p2 =>
           Expr.load i64 (Arg.var p2.fst) fun ld2 =>
           Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc3) (Arg.var ld2) (Arg.imm 0)) fun c2 =>
           Expr.jnz (Arg.var c2.fst)
             (Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p3 =>
              Expr.let_ (op2 (OpCode.mul i64) (Arg.var p3.fst) (Arg.imm 32#64)) fun p4 =>
              Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p4.fst)) fun p5 =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                (Arg.var (ratsPtr + 896#64), Arg.var p5.fst, ())
                fun _ => Expr.jump Js (Arg.var 1#64, ()))
             (Expr.jump Jelse.fst ()))
          (Expr.jump Jelse.fst ())) m9 := by
  have hCLoRo9 := (vkAlgRatAt_to_ro
    (fperm% hm9 : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m9)).1
  have hCHiRo9 := (vkAlgRatAt_to_ro
    (fperm% hm9 : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m9)).1
  have hLdCLoNeg : loadVal m9 i64 (outPtr + 48#64) = some (BitVec.ofNat 64 cLo.num.neg) := by
    have h := hCLoRo9.2.2.2.2.2.2.1; rw [BitVec.add_assoc] at h; exact h
  have hLdCHiNeg : loadVal m9 i64 (outPtr + 112#64) = some (BitVec.ofNat 64 cHi.num.neg) := by
    have h := hCHiRo9.2.2.2.2.2.2.1; rw [BitVec.add_assoc] at h; exact h
  let minM : VkAlgNumModel := if minPtr = tmpPtr + 416#64 then t13 else t14
  have hInMin : VkAlgNumInArena st7 minM := by
    dsimp [minM]; split
    · exact hInT13_7
    · exact hInT14
  have hm9Hide : VkAlgHide _ := ⟨hm9⟩; clear hm9
  sym =>
  ftactic =>
    apply wp_join_group (ts := []) (P := fun () mE =>
      mE = m9 ∧ ¬ (cLo.num.neg = 1 ∧ cHi.num.neg = 0))
    · rintro _Jelse ⟨⟩ mE ⟨hME, hNotStrad⟩; subst mE
      sym =>
      fsteps_nogrp; ftactic =>
        (try dsimp only)
        rw [show tmpPtr + 12#64 * 32#64 = tmpPtr + 384#64 by rfl]
        obtain ⟨hInT12_8, hValT12_8⟩ := vkAlgNumInArena_extends hWf7 hWf8 hExt8 hInT12_7
        obtain ⟨hInMin8, hValMin8⟩ := vkAlgNumInArena_extends hWf7 hWf8 hExt8 hInMin
        apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInT12_8) (hInB := hInMin8)
        · exact fperm% hm9Hide.val
        · intro mF hmF
          refine ⟨vkAlgNumAt_to_ro
            (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF), ?_⟩
          rcases hMinP with rfl | rfl
          · simp only [minM, ↓reduceIte]
            exact vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) mF)
          · have hNe : tmpPtr + 448#64 ≠ tmpPtr + 416#64 := fun h => by
              have : (448#64 : BitVec 64) = 416#64 := by
                have := congrArg (fun x => x - tmpPtr) h; simp at this
              exact absurd this (by decide)
            simp only [minM, hNe, ↓reduceIte]
            exact vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF)
        · intro stS mS hWfS hExtS hmE
          have s12 := vkAlgNumAt_to_slot_sep
            (fperm% hmE : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mS)
          have s13 := vkAlgNumAt_to_slot_sep
            (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) mS)
          have s14 := vkAlgNumAt_to_slot_sep
            (fperm% s13 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mS)
          have s2L := vkAlgRatAt_to_slot_sep
            (fperm% s14 : (VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆ _) mS)
          have cH := vk_ct_ratSlot_close (fperm% s2L :
            (VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆ _) mS)
          have sLo := vkAlgRatAt_to_slot_sep
            (fperm% cH : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) mS)
          have sHi := vkAlgRatAt_to_slot_sep
            (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) mS)
          have hP16 := vk_ct_limbs_to_prefix16 (fperm% sHi)
          have sPsi := vkAlgPoly1BufAt_to_slot_sep
            (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) mS)
          exact hQ 5#64 stS mS vkAlg_statusOk_5 hWfS
            (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt07 hExt8) hExtS)
            (fun h => absurd h (by decide)) (fun _ =>
              fperm% (vkAlg_sep_eq_to_pred hRm
                (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
        intro stS s2HiN mS hWfS hExtS hInS2HiN hValS2HiN hmS
        exact hJs _ _ ⟨stS, s2HiN, hWfS, hExtS, hInS2HiN,
          fun h1 h2 => absurd ⟨h1, h2⟩ hNotStrad,
          fun _ => by rw [hValS2HiN]; dsimp only [minM] at hValMin8 ⊢
                      rw [show (1 : BitVec 64).toNat % 2 = 1 by decide]; simp only [↓reduceIte]
                      rw [hValT12_8, hValMin8],
          fperm% hmS⟩
    intro Jelse hJelse
    (try dsimp only)
  fsteps_nogrp; ftactic =>
    try rw [show (48 : BitVec 64) = 48#64 from rfl]
    apply vkAlg_wp_load64 hLdCLoNeg
  fsteps_nogrp
  · ftactic =>
      have hLoNeg1 : cLo.num.neg = 1 := by
        have hEq := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 cLo.num.neg = 1)
        rw [vkAlg_bv64_ofNat_toNat hCLoRo9.2.2.1] at hEq; exact hEq
      (try dsimp only); try rw [show (112 : BitVec 64) = 112#64 from rfl]
      apply vkAlg_wp_load64 hLdCHiNeg
    fsteps_nogrp
    · ftactic =>
        have hHiNeg0 : cHi.num.neg = 0 :=
          vkAlg_bv64_eq0_nat hCHiRo9.2.2.1 (by assumption : BitVec.ofNat 64 cHi.num.neg = 0)
        (try dsimp only); try rw [show tmpPtr + 12#64 * 32#64 = tmpPtr + 384#64 by rfl]
        apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
        refine ⟨t12, _, fperm% hm9Hide.val, fun mF hmF =>
          vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF), ?_⟩
        intro mS hmS
        obtain ⟨hInT12_8, hValT12_8⟩ := vkAlgNumInArena_extends hWf7 hWf8 hExt8 hInT12_7
        exact hJs _ _ ⟨st8, { t12 with pad := 0 }, hWf8, vkAlgArenaExtends_refl st8,
          vkAlgNumInArena_zeroPad hInT12_8,
          fun _ _ => by rw [vkAlgNumVal_zeroPad, hValT12_8],
          fun hN => absurd ⟨hLoNeg1, hHiNeg0⟩ hN, fperm% hmS⟩
    · ftactic =>
        exact ⟨rfl, fun ⟨_, h0⟩ =>
          (by assumption : BitVec.ofNat 64 cHi.num.neg ≠ 0) (by rw [h0]; rfl)⟩
  · ftactic =>
      exact ⟨rfl, fun ⟨h1, _⟩ =>
        (by assumption : BitVec.ofNat 64 cLo.num.neg ≠ 1) (by rw [h1]; rfl)⟩


#assert_std3 vk_ct_stack8_of_eq_bytes0
#assert_std3 vk_ct_stack8_exit
#assert_std3 vk_ct_wf_of_prefix16
#assert_std3 vk_ct_pos_dbl
#assert_std3 vk_ct_pos_mul
#assert_std3 vk_ct_ratAt_open
#assert_std3 vk_ct_ratAt_close
#assert_std3 vk_ct_ratSlot_open
#assert_std3 vk_ct_ratSlot_close
#assert_std3 vk_ct_words8_to_ratSlot
#assert_std3 vk_ct_ratSlot_to_words8
#assert_std3 vk_ct_ratAt_to_words8
#assert_std3 vk_ct_poly1BufAt_ro
#assert_std3 vk_ct_push_1_2
#assert_std3 vk_ct_call_add_ret
#assert_std3 vk_ct_call_mul_ret
#assert_std3 vk_ct_call_sturm_buf_ret
#assert_std3 vk_ct_call_eval_buf_ret
#assert_std3 vk_cb_split_slots
#assert_std3 vk_cb_join_rats48
#assert_std3 vk_cb_join_frame_slot
#assert_std3 vk_cb_frame_at_close
#assert_std3 vk_cb_with_mem
#assert_std3 VkCbLoopHeap
#assert_std3 vk_cb_loop_heap_err
#assert_std3 vk_ct_scr_rats_ld
#assert_std3 vk_ct_arena_hdr_lds
#assert_std3 vk_ct_prefix16_to_limbs
#assert_std3 vk_ct_limbs_to_prefix16
#assert_std3 VkCbInv
#assert_std3 vk_cb_half_le
#assert_std3 vk_cb_half_diff_hi
#assert_std3 vk_cb_half_diff_lo
#assert_std3 vk_cb_div2_le
#assert_std3 vk_cb_inv_init
#assert_std3 vk_cb_inv_up
#assert_std3 vk_cb_inv_eq
#assert_std3 vk_cb_inv_lo
#assert_std3 vk_cb_rat_half
#assert_std3 vk_cb_sq_div
#assert_std3 vk_cb_one_sub_rat
#assert_std3 vk_cb_rat_self_one
#assert_std3 vk_cb_rat_le_of_same_den
#assert_std3 vk_cb_num_neg_iff
#assert_std3 vk_cb_bracket_finish
#assert_std3 vk_ct_call_sqrt_ret
#assert_std3 vk_cb_tail_sin_wp
#assert_std3 vk_cb_s2_if_wp

end LeanQbe.T.Examples.BRep.Proofs
