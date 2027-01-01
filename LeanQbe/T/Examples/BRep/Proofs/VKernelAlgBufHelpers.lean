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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Shared Buffer, Scratch-Carving, & Arena Helpers (`BRep/Proofs/VKernelAlgBufHelpers.lean`)

Reusable `<= std3` separation-logic & arithmetic helpers shared across Layers 2–4 WP proofs,
complementing `VKernelAlgWpBase.lean` (`0` duplicates, `0 sorry`, `100% #assert_std3`).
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

/-! ## 1. Opaque Hypothesis Hiding & Status-Code Helpers -/

public structure VkAlgHide (P : Prop) : Prop where
  val : P

public theorem vkAlg_statusOk_1 : vkAlgStatusOk 1#64 := Or.inl rfl
public theorem vkAlg_statusOk_2 : vkAlgStatusOk 2#64 := Or.inr (Or.inl rfl)
public theorem vkAlg_statusOk_3 : vkAlgStatusOk 3#64 := Or.inr (Or.inr (Or.inl rfl))
public theorem vkAlg_statusOk_5 : vkAlgStatusOk 5#64 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
public theorem vkAlg_statusOk_6 : vkAlgStatusOk 6#64 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))

public theorem vkAlg_statusOk_of_15 {rc : BitVec 64} (h : rc = 1#64 ∨ rc = 5#64) :
    vkAlgStatusOk rc := by
  rcases h with rfl | rfl
  · exact vkAlg_statusOk_1
  · exact vkAlg_statusOk_5

public theorem vkAlg_statusOk_of_125 {rc : BitVec 64}
    (h : rc = 1#64 ∨ rc = 2#64 ∨ rc = 5#64) : vkAlgStatusOk rc := by
  rcases h with rfl | rfl | rfl
  · exact vkAlg_statusOk_1
  · exact vkAlg_statusOk_2
  · exact vkAlg_statusOk_5

public theorem vkAlg_statusOk_of_135 {rc : BitVec 64}
    (h : rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) : vkAlgStatusOk rc := by
  rcases h with rfl | rfl | rfl
  · exact vkAlg_statusOk_1
  · exact vkAlg_statusOk_3
  · exact vkAlg_statusOk_5

public theorem vkAlg_statusOk_of_1356 {rc : BitVec 64}
    (h : rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) : vkAlgStatusOk rc := by
  rcases h with rfl | rfl | rfl | rfl
  · exact vkAlg_statusOk_1
  · exact vkAlg_statusOk_3
  · exact vkAlg_statusOk_5
  · exact vkAlg_statusOk_6

public theorem vkAlg_bv64_rc5_of_15 {rc : BitVec 64} (h : rc = 1#64 ∨ rc = 5#64)
    (hne : rc ≠ 1#64) : rc = 5#64 := by
  rcases h with rfl | rfl
  · exact absurd rfl hne
  · rfl

public theorem vkAlg_bv64_fit_of_not_ult {st : VkAlgArenaState} {need : Nat}
    (hWf : st.Wf) (hNeedLt : need < 2 ^ 64)
    (hNotLt : ¬ (2 ^ 64 - st.len % 2 ^ 64 + st.cap) % 2 ^ 64 < (BitVec.ofNat 64 need).toNat) :
    need ≤ st.cap - st.len := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hModL : st.len % 2 ^ 64 = st.len := Nat.mod_eq_of_lt (by omega)
  have hSubM : (2 ^ 64 - st.len + st.cap) % 2 ^ 64 = st.cap - st.len := by
    rw [show 2 ^ 64 - st.len + st.cap = (st.cap - st.len) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hN := vkAlg_bv64_ofNat_toNat hNeedLt
  rw [hModL, hSubM, hN] at hNotLt; omega

public theorem vkAlg_arena_hdr_loads {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      F) m) :
    loadVal m i64 arenaPtr = some limbsPtr ∧
    loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 st.len) ∧
    loadVal m i64 (arenaPtr + 16#64) = some (BitVec.ofNat 64 st.cap) ∧
    loadVal m i64 (arenaPtr + 24#64) = some tmpPtr :=
  ⟨by simpa using loadVal_array64 (i := 0) (by simp) hm,
   by simpa using loadVal_array64 (i := 1) (by simp) hm,
   by simpa using loadVal_array64 (i := 2) (by simp) hm,
   by simpa using loadVal_array64 (i := 3) (by simp) hm⟩

/-! ## 2. Arena Prefix `16 <-> 12` & `VkAlgScratchAt` Open/Close -/

public theorem vkAlg_prefix16_open12 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
     VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆ R) m := by
  have h1 := vkAlgArenaPrefixAt_split (k1 := 12) (k2 := 4) hm
  rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide] at h1
  have h2 := vkAlgWordSlots_split_sep (base := tmpPtr + 384#64) (n := 16) 4 (by decide)
    (fperm% h1 : (VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) m)
  rw [show tmpPtr + 384#64 + BitVec.ofNat 64 (8 * 4) = tmpPtr + 416#64 by
    rw [BitVec.add_assoc]; rfl, show 16 - 4 = 12 by decide] at h2
  have h3 := vkAlgWordSlots_split_sep (base := tmpPtr + 416#64) (n := 12) 4 (by decide)
    (fperm% h2 : (VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆ _) m)
  rw [show tmpPtr + 416#64 + BitVec.ofNat 64 (8 * 4) = tmpPtr + 448#64 by
    rw [BitVec.add_assoc]; rfl, show 12 - 4 = 8 by decide] at h3
  have h4 := vkAlgWordSlots_split_sep (base := tmpPtr + 448#64) (n := 8) 4 (by decide)
    (fperm% h3 : (VkAlgWordSlots (tmpPtr + 448#64) 8 ⋆ _) m)
  rw [show tmpPtr + 448#64 + BitVec.ofNat 64 (8 * 4) = tmpPtr + 480#64 by
    rw [BitVec.add_assoc]; rfl, show 8 - 4 = 4 by decide] at h4
  unfold VkAlgNumSlot; exact fperm% h4

public theorem vkAlg_prefix16_close12 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m := by
  unfold VkAlgNumSlot at hm
  have j1 := vkAlgWordSlots_join_sep (base := tmpPtr + 448#64) (n := 8) 4 (by decide)
    (by rw [show tmpPtr + 448#64 + BitVec.ofNat 64 (8 * 4) = tmpPtr + 480#64 by
          rw [BitVec.add_assoc]; rfl, show 8 - 4 = 4 by decide]
        exact fperm% hm)
  have j2 := vkAlgWordSlots_join_sep (base := tmpPtr + 416#64) (n := 12) 4 (by decide)
    (by rw [show tmpPtr + 416#64 + BitVec.ofNat 64 (8 * 4) = tmpPtr + 448#64 by
          rw [BitVec.add_assoc]; rfl, show 12 - 4 = 8 by decide]
        exact fperm% j1)
  have j3 := vkAlgWordSlots_join_sep (base := tmpPtr + 384#64) (n := 16) 4 (by decide)
    (by rw [show tmpPtr + 384#64 + BitVec.ofNat 64 (8 * 4) = tmpPtr + 416#64 by
          rw [BitVec.add_assoc]; rfl, show 16 - 4 = 12 by decide]
        exact fperm% j2)
  exact vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4)
    (by rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]
        exact fperm% j3)

public theorem vkAlgScratchAt_open {scrPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgScratchAt scrPtr ⋆ R) m) :
    ∃ (numsPtr polysPtr bivsPtr ratsPtr : BitVec 64) (nCap pCap bCap rCap : Nat),
      3584 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧
      32 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      8 ≤ bCap ∧ bCap ≤ vkAlgMaxCount ∧
      16 ≤ rCap ∧ rCap ≤ vkAlgMaxCount ∧
      (array64 scrPtr
        [ numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap
        , bivsPtr, BitVec.ofNat 64 bCap, ratsPtr, BitVec.ofNat 64 rCap ] ⋆
       VkAlgWordSlots numsPtr (4 * nCap) ⋆
       VkAlgWordSlots polysPtr (4 * pCap) ⋆
       VkAlgWordSlots bivsPtr (4 * bCap) ⋆
       VkAlgWordSlots ratsPtr (8 * rCap) ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, ⟨np, pp, bp, rp, nc, pc, bc, rc, h1, h2, h3, h4, h5, h6, h7, h8, hA⟩,
    hR⟩ := sep_iff.mp hm
  exact ⟨np, pp, bp, rp, nc, pc, bc, rc, h1, h2, h3, h4, h5, h6, h7, h8,
    fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hA, hR⟩)⟩

public theorem vkAlgScratchAt_close {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : 3584 ≤ nCap) (h2 : nCap ≤ vkAlgMaxCount)
    (h3 : 32 ≤ pCap) (h4 : pCap ≤ vkAlgMaxCount)
    (h5 : 8 ≤ bCap) (h6 : bCap ≤ vkAlgMaxCount)
    (h7 : 16 ≤ rCap) (h8 : rCap ≤ vkAlgMaxCount)
    (hm : (array64 scrPtr
        [ numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap
        , bivsPtr, BitVec.ofNat 64 bCap, ratsPtr, BitVec.ofNat 64 rCap ] ⋆
       VkAlgWordSlots numsPtr (4 * nCap) ⋆
       VkAlgWordSlots polysPtr (4 * pCap) ⋆
       VkAlgWordSlots bivsPtr (4 * bCap) ⋆
       VkAlgWordSlots ratsPtr (8 * rCap) ⋆ R) m) :
    (VkAlgScratchAt scrPtr ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, hA, hR⟩ := sep_iff.mp
    (fperm% hm : ((array64 scrPtr _ ⋆ VkAlgWordSlots numsPtr _ ⋆ VkAlgWordSlots polysPtr _ ⋆
      VkAlgWordSlots bivsPtr _ ⋆ VkAlgWordSlots ratsPtr _) ⋆ R) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hdj,
    ⟨numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, h1, h2, h3, h4, h5, h6, h7, h8,
      hA⟩, hR⟩

public theorem vkAlgScratchHdr_to_ro {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : 3584 ≤ nCap) (h2 : nCap ≤ vkAlgMaxCount)
    (h3 : 32 ≤ pCap) (h4 : pCap ≤ vkAlgMaxCount)
    (h5 : 8 ≤ bCap) (h6 : bCap ≤ vkAlgMaxCount)
    (h7 : 16 ≤ rCap) (h8 : rCap ≤ vkAlgMaxCount)
    (hm : (array64 scrPtr
        [ numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap
        , bivsPtr, BitVec.ofNat 64 bCap, ratsPtr, BitVec.ofNat 64 rCap ] ⋆ R) m) :
    VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8,
   by simpa using loadVal_array64 (i := 0) (by simp) hm,
   by simpa using loadVal_array64 (i := 1) (by simp) hm,
   by simpa using loadVal_array64 (i := 2) (by simp) hm,
   by simpa using loadVal_array64 (i := 3) (by simp) hm,
   by simpa using loadVal_array64 (i := 4) (by simp) hm,
   by simpa using loadVal_array64 (i := 5) (by simp) hm,
   by simpa using loadVal_array64 (i := 6) (by simp) hm,
   by simpa using loadVal_array64 (i := 7) (by simp) hm⟩

/-! ## 3. `VkAlgPoly1Buf` & `VkAlgPoly2Buf` Init / Uninit / ToRo / Extends -/

public theorem vkAlgPoly1BufSlot_init4_steps {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ R) m) :
    let m1 := storeMem m i64 hdrPtr bufPtr
    let m2 := storeMem m1 i64 (hdrPtr + 16#64) (BitVec.ofNat 64 cap)
    let m3 := storeMem m2 i64 (hdrPtr + 8#64) 0#64
    let m4 := storeMem m3 i64 (hdrPtr + 24#64) 0#64
    storeOk m i64 hdrPtr ∧ storeOk m1 i64 (hdrPtr + 16#64) ∧
    storeOk m2 i64 (hdrPtr + 8#64) ∧ storeOk m3 i64 (hdrPtr + 24#64) ∧
    (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ R) m4 := by
  obtain ⟨mL, mR, hu, hdj, ⟨ws, hLen, hArr⟩, hR⟩ := sep_iff.mp
    (fperm% hm : (VkAlgWordSlots hdrPtr 4 ⋆ (VkAlgWordSlots bufPtr (4 * cap) ⋆ R)) m)
  match ws, hLen with
  | [w0, w1, w2, w3], _ =>
    have hm0 : (array64 hdrPtr [w0, w1, w2, w3] ⋆ (VkAlgWordSlots bufPtr (4 * cap) ⋆ R)) m :=
      sep_iff.mpr ⟨mL, mR, hu, hdj, hArr, hR⟩
    obtain ⟨o0, hm1⟩ := store_array64 bufPtr (i := 0) (by simp) hm0
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at o0 hm1
    obtain ⟨o2, hm2⟩ := store_array64 (BitVec.ofNat 64 cap) (i := 2) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm2
    obtain ⟨o1, hm3⟩ := store_array64 0#64 (i := 1) (by simp) hm2
    simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm3
    obtain ⟨o3, hm4⟩ := store_array64 0#64 (i := 3) (by simp) hm3
    simp only [List.set_cons_succ, List.set_cons_zero] at o3 hm4
    obtain ⟨mB, mRest, huB, hdjB, hB, hRest⟩ := sep_iff.mp
      (fperm% hm4 : ((array64 hdrPtr _ ⋆ VkAlgWordSlots bufPtr (4 * cap)) ⋆ R) _)
    exact ⟨o0, o2, o1, o3, sep_iff.mpr ⟨mB, mRest, huB, hdjB, ⟨hCapLe, 0#64, 0#64, hB⟩, hRest⟩⟩

public theorem vkAlgPoly1BufSlot_init3_steps {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ R) m) :
    let m1 := storeMem m i64 hdrPtr bufPtr
    let m2 := storeMem m1 i64 (hdrPtr + 16#64) (BitVec.ofNat 64 cap)
    let m3 := storeMem m2 i64 (hdrPtr + 8#64) 0#64
    storeOk m i64 hdrPtr ∧ storeOk m1 i64 (hdrPtr + 16#64) ∧
    storeOk m2 i64 (hdrPtr + 8#64) ∧
    (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ R) m3 := by
  obtain ⟨mL, mR, hu, hdj, ⟨ws, hLen, hArr⟩, hR⟩ := sep_iff.mp
    (fperm% hm : (VkAlgWordSlots hdrPtr 4 ⋆ (VkAlgWordSlots bufPtr (4 * cap) ⋆ R)) m)
  match ws, hLen with
  | [w0, w1, w2, w3], _ =>
    have hm0 : (array64 hdrPtr [w0, w1, w2, w3] ⋆ (VkAlgWordSlots bufPtr (4 * cap) ⋆ R)) m :=
      sep_iff.mpr ⟨mL, mR, hu, hdj, hArr, hR⟩
    obtain ⟨o0, hm1⟩ := store_array64 bufPtr (i := 0) (by simp) hm0
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at o0 hm1
    obtain ⟨o2, hm2⟩ := store_array64 (BitVec.ofNat 64 cap) (i := 2) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm2
    obtain ⟨o1, hm3⟩ := store_array64 0#64 (i := 1) (by simp) hm2
    simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm3
    obtain ⟨mB, mRest, huB, hdjB, hB, hRest⟩ := sep_iff.mp
      (fperm% hm3 : ((array64 hdrPtr _ ⋆ VkAlgWordSlots bufPtr (4 * cap)) ⋆ R) _)
    exact ⟨o0, o2, o1, sep_iff.mpr ⟨mB, mRest, huB, hdjB, ⟨hCapLe, 0#64, w3, hB⟩, hRest⟩⟩

public theorem vkAlgPoly1BufSlot_to_words {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ R) m) :
    (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, ⟨_, len, pad, hB⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨mH, mBuf, hu2, hdj2, hArr, hBuf⟩ := sep_iff.mp hB
  have hW : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap)) mL :=
    sep_iff.mpr ⟨mH, mBuf, hu2, hdj2, ⟨[bufPtr, len, BitVec.ofNat 64 cap, pad], rfl, hArr⟩, hBuf⟩
  exact fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hW, hR⟩)

public theorem vkAlgPoly1BufAt_to_slot_sep {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt hdrPtr bufPtr cap st cs ⋆ R) m) :
    (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, hP, hR⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨mL, mR, hu, hdj, vkAlgPoly1BufAt_to_slot hP, hR⟩

public theorem vkAlgPoly1BufAt_to_words {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt hdrPtr bufPtr cap st cs ⋆ R) m) :
    (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ R) m :=
  vkAlgPoly1BufSlot_to_words (vkAlgPoly1BufAt_to_slot_sep hm)

public theorem vkAlgPoly1BufAt_extends {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {st st' : VkAlgArenaState} {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hWf' : st'.Wf) (hExt : st.Extends st')
    (hm : (VkAlgPoly1BufAt hdrPtr bufPtr cap st cs ⋆ R) m) :
    (VkAlgPoly1BufAt hdrPtr bufPtr cap st' cs ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, ⟨hLe, hCapLe, hIn, hNorm, pad, hB⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨hIn', _⟩ := vkAlgListNumInArena_extends hWf hWf' hExt hIn
  exact sep_iff.mpr ⟨mL, mR, hu, hdj, ⟨hLe, hCapLe, hIn', hNorm, pad, hB⟩, hR⟩

public theorem vkAlgPoly2BufSlot_init4_steps {hdrPtr bufPtr : BitVec 64} {su : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hSuLe : su ≤ vkAlgMaxBivLen)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * (vkAlgMaxBivLen * su)) ⋆ R) m) :
    let m1 := storeMem m i64 hdrPtr bufPtr
    let m2 := storeMem m1 i64 (hdrPtr + 8#64) 0#64
    let m3 := storeMem m2 i64 (hdrPtr + 16#64) 0#64
    let m4 := storeMem m3 i64 (hdrPtr + 24#64) (BitVec.ofNat 64 su)
    storeOk m i64 hdrPtr ∧ storeOk m1 i64 (hdrPtr + 8#64) ∧
    storeOk m2 i64 (hdrPtr + 16#64) ∧ storeOk m3 i64 (hdrPtr + 24#64) ∧
    (VkAlgPoly2BufSlot hdrPtr bufPtr su ⋆ R) m4 := by
  obtain ⟨mL, mR, hu, hdj, ⟨ws, hLen, hArr⟩, hR⟩ := sep_iff.mp
    (fperm% hm : (VkAlgWordSlots hdrPtr 4 ⋆ (VkAlgWordSlots bufPtr _ ⋆ R)) m)
  match ws, hLen with
  | [w0, w1, w2, w3], _ =>
    have hm0 : (array64 hdrPtr [w0, w1, w2, w3] ⋆
        (VkAlgWordSlots bufPtr (4 * (vkAlgMaxBivLen * su)) ⋆ R)) m :=
      sep_iff.mpr ⟨mL, mR, hu, hdj, hArr, hR⟩
    obtain ⟨o0, hm1⟩ := store_array64 bufPtr (i := 0) (by simp) hm0
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at o0 hm1
    obtain ⟨o1, hm2⟩ := store_array64 0#64 (i := 1) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm2
    obtain ⟨o2, hm3⟩ := store_array64 0#64 (i := 2) (by simp) hm2
    simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm3
    obtain ⟨o3, hm4⟩ := store_array64 (BitVec.ofNat 64 su) (i := 3) (by simp) hm3
    simp only [List.set_cons_succ, List.set_cons_zero] at o3 hm4
    obtain ⟨mB, mRest, huB, hdjB, hB, hRest⟩ := sep_iff.mp
      (fperm% hm4 : ((array64 hdrPtr _ ⋆ VkAlgWordSlots bufPtr _) ⋆ R) _)
    exact ⟨o0, o1, o2, o3, sep_iff.mpr ⟨mB, mRest, huB, hdjB, ⟨hSuLe, 0#64, 0#64, hB⟩, hRest⟩⟩

public theorem vkAlgPoly2BufSlot_to_words {hdrPtr bufPtr : BitVec 64} {su : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufSlot hdrPtr bufPtr su ⋆ R) m) :
    (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * (vkAlgMaxBivLen * su)) ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, ⟨_, lu, lv, hB⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨mH, mBuf, hu2, hdj2, hArr, hBuf⟩ := sep_iff.mp hB
  have hW : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * (vkAlgMaxBivLen * su))) mL :=
    sep_iff.mpr ⟨mH, mBuf, hu2, hdj2, ⟨[bufPtr, lu, lv, BitVec.ofNat 64 su], rfl, hArr⟩, hBuf⟩
  exact fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hW, hR⟩)

public theorem vkAlgPoly2BufAt_to_slot_sep {hdrPtr bufPtr : BitVec 64} {su lu lv : Nat}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufAt hdrPtr bufPtr su st lu lv ⋆ R) m) :
    (VkAlgPoly2BufSlot hdrPtr bufPtr su ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, hP, hR⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨mL, mR, hu, hdj, vkAlgPoly2BufAt_to_slot hP, hR⟩

public theorem vkAlgPoly2BufAt_to_words {hdrPtr bufPtr : BitVec 64} {su lu lv : Nat}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufAt hdrPtr bufPtr su st lu lv ⋆ R) m) :
    (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * (vkAlgMaxBivLen * su)) ⋆ R) m :=
  vkAlgPoly2BufSlot_to_words (vkAlgPoly2BufAt_to_slot_sep hm)

public theorem vkAlgPoly2GridInArena_extends {st st' : VkAlgArenaState} {lu lv su : Nat}
    {grid : List VkAlgNumModel} (hWf : st.Wf) (hWf' : st'.Wf) (hExt : st.Extends st')
    (hIn : VkAlgPoly2GridInArena st lu lv su grid) :
    VkAlgPoly2GridInArena st' lu lv su grid :=
  fun j i hj hi hIdx => (vkAlgNumInArena_extends hWf hWf' hExt (hIn j i hj hi hIdx)).1

public theorem vkAlgPoly2GridInArena_of_forall {st : VkAlgArenaState} {lu lv su : Nat}
    {grid : List VkAlgNumModel} (hAll : ∀ n ∈ grid, VkAlgNumInArena st n) :
    VkAlgPoly2GridInArena st lu lv su grid :=
  fun _ _ _ _ hIdx => hAll _ (List.getElem_mem hIdx)

public theorem vkAlgWordSlots_to_numArray {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgWordSlots p (4 * n) ⋆ R) m) :
    ∃ xs : List VkAlgNumModel, xs.length = n ∧ (VkAlgNumArrayAt p xs ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, ⟨ws, hLen, hArr⟩, hR⟩ := sep_iff.mp hm
  have hAux : ∀ (k : Nat) (l : List (BitVec 64)), l.length = 4 * k →
      ∃ xs : List VkAlgNumModel, xs.length = k ∧
        (∀ x ∈ xs, x.off < 2 ^ 64 ∧ x.len < 2 ^ 64 ∧ x.neg < 2 ^ 64 ∧ x.pad < 2 ^ 64) ∧
        xs.flatMap vkAlgNumWords = l := by
    intro k
    induction k with
    | zero =>
      intro l hl
      cases l with
      | nil => exact ⟨[], rfl, by simp, rfl⟩
      | cons _ _ => simp at hl
    | succ k' ih =>
      intro l hl
      match l, hl with
      | w0 :: w1 :: w2 :: w3 :: rest, hL =>
        have hRL : rest.length = 4 * k' := by simp at hL; omega
        obtain ⟨xs, hXL, hXB, hXF⟩ := ih rest hRL
        let x0 : VkAlgNumModel := ⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat⟩
        refine ⟨x0 :: xs, by simp [hXL], fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hmem
          · exact ⟨w0.isLt, w1.isLt, w2.isLt, w3.isLt⟩
          · exact hXB x hmem
        · simp only [List.flatMap_cons, vkAlgNumWords, x0, BitVec.ofNat_toNat, hXF]; rfl
  obtain ⟨xs, hXL, hXB, hXF⟩ := hAux n ws hLen
  rw [← hXF] at hArr
  exact ⟨xs, hXL, sep_iff.mpr ⟨mL, mR, hu, hdj, ⟨hXB, hArr⟩, hR⟩⟩

public theorem vkAlgPoly2BufAt_to_ro {hdrPtr bufPtr : BitVec 64} {su lu lv : Nat}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufAt hdrPtr bufPtr su st lu lv ⋆ R) m) :
    ∃ grid : List VkAlgNumModel,
      VkAlgPoly2GridInArena st lu lv su grid ∧
      lu ≤ su ∧ su ≤ vkAlgMaxBivLen ∧ lv ≤ vkAlgMaxBivLen ∧
      VkAlgPoly2RoAt hdrPtr lu lv su grid m := by
  obtain ⟨mL, mR, hu, hdj, ⟨hLuLe, hSuLe, hLvLe, grid, hGLen, hIn, hB⟩, hR⟩ := sep_iff.mp hm
  have hmOpen : (array64 hdrPtr [bufPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv,
      BitVec.ofNat 64 su] ⋆ (VkAlgNumArrayAt bufPtr grid ⋆
      VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * (lv * su)))
        (4 * ((vkAlgMaxBivLen - lv) * su)) ⋆ R)) m :=
    fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hB, hR⟩)
  have hBivV : vkAlgMaxBivLen = 13 := rfl
  have hMulLe : lv * su ≤ 169 := by
    have h1 := Nat.mul_le_mul hLvLe hSuLe; rw [hBivV] at h1; exact h1
  refine ⟨grid, hIn, hLuLe, hSuLe, hLvLe, bufPtr, hLuLe, hSuLe, hLvLe, hGLen,
    by simpa using loadVal_array64 (i := 0) (by simp) hmOpen,
    by simpa using loadVal_array64 (i := 1) (by simp) hmOpen,
    by simpa using loadVal_array64 (i := 2) (by simp) hmOpen,
    by simpa using loadVal_array64 (i := 3) (by simp) hmOpen,
    vkAlgNumArrayAt_to_ro (by omega) (fperm% hmOpen : (VkAlgNumArrayAt bufPtr grid ⋆ _) m)⟩

public theorem vkAlgPoly2BufAt_extends {hdrPtr bufPtr : BitVec 64} {su lu lv : Nat}
    {st st' : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hWf' : st'.Wf) (hExt : st.Extends st')
    (hm : (VkAlgPoly2BufAt hdrPtr bufPtr su st lu lv ⋆ R) m) :
    (VkAlgPoly2BufAt hdrPtr bufPtr su st' lu lv ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, ⟨h1, h2, h3, grid, hGLen, hIn, hB⟩, hR⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨mL, mR, hu, hdj,
    ⟨h1, h2, h3, grid, hGLen, vkAlgPoly2GridInArena_extends hWf hWf' hExt hIn, hB⟩, hR⟩

public theorem vkAlgPoly2BufGridAt_to_bufAt {hdrPtr bufPtr : BitVec 64} {su lu lv : Nat}
    {st : VkAlgArenaState} {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufGridAt hdrPtr bufPtr su st lu lv grid ⋆ R) m) :
    (VkAlgPoly2BufAt hdrPtr bufPtr su st lu lv ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, ⟨h1, h2, h3, hGLen, hIn, hB⟩, hR⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨mL, mR, hu, hdj, ⟨h1, h2, h3, grid, hGLen, hIn, hB⟩, hR⟩

public theorem vkAlgPoly2BufGridAt_to_slot_sep {hdrPtr bufPtr : BitVec 64} {su lu lv : Nat}
    {st : VkAlgArenaState} {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufGridAt hdrPtr bufPtr su st lu lv grid ⋆ R) m) :
    (VkAlgPoly2BufSlot hdrPtr bufPtr su ⋆ R) m :=
  vkAlgPoly2BufAt_to_slot_sep (vkAlgPoly2BufGridAt_to_bufAt hm)

public theorem vkAlgPoly2BufGridAt_to_words {hdrPtr bufPtr : BitVec 64} {su lu lv : Nat}
    {st : VkAlgArenaState} {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufGridAt hdrPtr bufPtr su st lu lv grid ⋆ R) m) :
    (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * (vkAlgMaxBivLen * su)) ⋆ R) m :=
  vkAlgPoly2BufAt_to_words (vkAlgPoly2BufGridAt_to_bufAt hm)

public theorem vkAlgPoly2BufGridAt_to_ro {hdrPtr bufPtr : BitVec 64} {su lu lv : Nat}
    {st : VkAlgArenaState} {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufGridAt hdrPtr bufPtr su st lu lv grid ⋆ R) m) :
    VkAlgPoly2GridInArena st lu lv su grid ∧
    lu ≤ su ∧ su ≤ vkAlgMaxBivLen ∧ lv ≤ vkAlgMaxBivLen ∧
    grid.length = lv * su ∧ VkAlgPoly2RoAt hdrPtr lu lv su grid m := by
  obtain ⟨mL, mR, hu, hdj, ⟨hLuLe, hSuLe, hLvLe, hGLen, hIn, hB⟩, hR⟩ := sep_iff.mp hm
  have hmOpen : (array64 hdrPtr [bufPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv,
      BitVec.ofNat 64 su] ⋆ (VkAlgNumArrayAt bufPtr grid ⋆
      VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * (lv * su)))
        (4 * ((vkAlgMaxBivLen - lv) * su)) ⋆ R)) m :=
    fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hB, hR⟩)
  have hBivV : vkAlgMaxBivLen = 13 := rfl
  have hMulLe : lv * su ≤ 169 := by
    have h1 := Nat.mul_le_mul hLvLe hSuLe; rw [hBivV] at h1; exact h1
  exact ⟨hIn, hLuLe, hSuLe, hLvLe, hGLen, bufPtr, hLuLe, hSuLe, hLvLe, hGLen,
    by simpa using loadVal_array64 (i := 0) (by simp) hmOpen,
    by simpa using loadVal_array64 (i := 1) (by simp) hmOpen,
    by simpa using loadVal_array64 (i := 2) (by simp) hmOpen,
    by simpa using loadVal_array64 (i := 3) (by simp) hmOpen,
    vkAlgNumArrayAt_to_ro (by omega) (fperm% hmOpen : (VkAlgNumArrayAt bufPtr grid ⋆ _) m)⟩

public theorem vkAlgPoly2BufGridAt_extends {hdrPtr bufPtr : BitVec 64} {su lu lv : Nat}
    {st st' : VkAlgArenaState} {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hWf' : st'.Wf) (hExt : st.Extends st')
    (hm : (VkAlgPoly2BufGridAt hdrPtr bufPtr su st lu lv grid ⋆ R) m) :
    (VkAlgPoly2BufGridAt hdrPtr bufPtr su st' lu lv grid ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, ⟨h1, h2, h3, hGLen, hIn, hB⟩, hR⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨mL, mR, hu, hdj,
    ⟨h1, h2, h3, hGLen, vkAlgPoly2GridInArena_extends hWf hWf' hExt hIn, hB⟩, hR⟩

public theorem vkAlg_arena_store1_val {st : VkAlgArenaState} {v : Nat}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) (hvPos : 0 < v) (hvLt : v < 2 ^ 32) :
    vkAlgNumVal (st.limbs.set st.len v) ⟨st.len, 1, 0, 0⟩ = (v : Int) := by
  unfold vkAlgNumVal
  simp only [show (0 = 1) = False by decide, ↓reduceIte]
  exact congrArg Int.ofNat (vkAlg_store_u64_1_wf hWf hFit hvPos hvLt).2.2.2

public theorem vkAlgNumVal_zeroPad (limbs : List Nat) (n : VkAlgNumModel) :
    vkAlgNumVal limbs { n with pad := 0 } = vkAlgNumVal limbs n := rfl

public theorem vkAlgNumVal_map_extends {s1 s2 : VkAlgArenaState} {xs : List VkAlgNumModel}
    (hWf1 : s1.Wf) (hWf2 : s2.Wf) (hExt : s1.Extends s2)
    (hIn : ∀ n ∈ xs, VkAlgNumInArena s1 n) :
    xs.map (vkAlgNumVal s2.limbs) = xs.map (vkAlgNumVal s1.limbs) := by
  apply List.map_congr_left; intro n hn
  have h := hIn n hn
  exact (vkAlgNumVal_extends hWf1 hWf2 hExt h.1 h.2).2.2

/-! ## 4. Rat ZeroPad & Arena 1-Word Append Helpers -/

public theorem vkAlgRatInArena_zeroPad {st : VkAlgArenaState} {q : VkAlgRatModel}
    (hIn : VkAlgRatInArena st q) :
    VkAlgRatInArena st ⟨{ q.num with pad := 0 }, { q.den with pad := 0 }⟩ :=
  ⟨vkAlgNumInArena_zeroPad hIn.1, vkAlgNumInArena_zeroPad hIn.2.1, hIn.2.2.1, hIn.2.2.2⟩

public theorem vkAlg_arena_store1_steps {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {v : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) (hvPos : 0 < v) (hvLt : v < 2 ^ 32)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F) m) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len v, st.len + 1, st.cap⟩
    let rv : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64))
      (BitVec.ofNat 64 v)
    let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st.len + 1))
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 rv ∧
    BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆ F) m2 := by
  obtain ⟨_, hmAr⟩ := vkAlgArenaLimbsAt_open hm
  have hLen := hWf.1; have hCap := hWf.2.1; have hLLen := hWf.2.2.1
  have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hSL := vkAlg_bv64_ofNat_toNat (n := st.len) (by omega)
  obtain ⟨hWf1, hExt1, hInV, _⟩ := vkAlg_store_u64_1_wf hWf hFit hvPos hvLt
  obtain ⟨okL, hmL⟩ := vkAlgU64ArrayAt_store v (by omega) (i := st.len) (by omega)
    (fperm% hmAr : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) m)
  rw [show limbsPtr + BitVec.ofNat 64 (8 * st.len) =
    limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64) by rw [vkAlg_bv64_mul8, hSL]] at okL hmL
  obtain ⟨okLen, hmLen⟩ := vkAlgArenaLimbsAt_store_len
    (st := ⟨st.limbs.set st.len v, st.len, st.cap⟩) (st.len + 1) hWf1 (by fperm hmL)
  have hAdd1 : BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) :=
    BitVec.eq_of_toNat_eq (by
      change (BitVec.ofNat 64 st.len + 1#64).toNat = _
      rw [vkAlg_bv64_add1_toNat (by omega), hSL, vkAlg_bv64_ofNat_toNat (by omega)])
  exact ⟨hWf1, hExt1, hInV, hAdd1, okL, okLen, fperm% hmLen⟩

#assert_std3 vkAlg_statusOk_1
#assert_std3 vkAlg_statusOk_2
#assert_std3 vkAlg_statusOk_3
#assert_std3 vkAlg_statusOk_5
#assert_std3 vkAlg_statusOk_6
#assert_std3 vkAlg_statusOk_of_15
#assert_std3 vkAlg_statusOk_of_125
#assert_std3 vkAlg_statusOk_of_135
#assert_std3 vkAlg_statusOk_of_1356
#assert_std3 vkAlg_bv64_rc5_of_15
#assert_std3 vkAlg_bv64_fit_of_not_ult
#assert_std3 vkAlg_arena_hdr_loads
#assert_std3 vkAlg_prefix16_open12
#assert_std3 vkAlg_prefix16_close12
#assert_std3 vkAlgScratchAt_open
#assert_std3 vkAlgScratchAt_close
#assert_std3 vkAlgScratchHdr_to_ro
#assert_std3 vkAlgPoly1BufSlot_init4_steps
#assert_std3 vkAlgPoly1BufSlot_init3_steps
#assert_std3 vkAlgPoly1BufSlot_to_words
#assert_std3 vkAlgPoly1BufAt_to_slot_sep
#assert_std3 vkAlgPoly1BufAt_to_words
#assert_std3 vkAlgPoly1BufAt_extends
#assert_std3 vkAlgPoly2BufSlot_init4_steps
#assert_std3 vkAlgPoly2BufSlot_to_words
#assert_std3 vkAlgPoly2BufAt_to_slot_sep
#assert_std3 vkAlgPoly2BufAt_to_words
#assert_std3 vkAlgPoly2GridInArena_extends
#assert_std3 vkAlgPoly2GridInArena_of_forall
#assert_std3 vkAlgWordSlots_to_numArray
#assert_std3 vkAlgPoly2BufAt_to_ro
#assert_std3 vkAlgPoly2BufAt_extends
#assert_std3 vkAlgPoly2BufGridAt_to_bufAt
#assert_std3 vkAlgPoly2BufGridAt_to_slot_sep
#assert_std3 vkAlgPoly2BufGridAt_to_words
#assert_std3 vkAlgPoly2BufGridAt_to_ro
#assert_std3 vkAlgPoly2BufGridAt_extends
#assert_std3 vkAlg_arena_store1_val
#assert_std3 vkAlgNumVal_zeroPad
#assert_std3 vkAlgNumVal_map_extends
#assert_std3 vkAlgRatInArena_zeroPad
#assert_std3 vkAlg_arena_store1_steps

end LeanQbe.T.Examples.BRep.Proofs
