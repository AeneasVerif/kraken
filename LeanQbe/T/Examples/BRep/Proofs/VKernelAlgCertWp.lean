/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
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
# Layer 3 Curve-in-Halfspace Certifier WP (`BRep/Proofs/VKernelAlgCertWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proof:
* `brep_vkalg_cert_curve_in_halfspace_wp` (fn 22)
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
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Stack-Slot, `VkAlgNum`, & `VkAlgRat` Helpers -/

private theorem vk_stack8_enter0 {p : BitVec 64} {bs : List UInt8} {P : Mem 64 → Prop}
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

private theorem vk_stack8_exit {p v : BitVec 64} {P Q : Mem 64 → Prop}
    {m_out : Mem 64} (hm : (cell64 p v ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  have hm' : (P ⋆ cell64 p v) m_out := by fperm hm
  obtain ⟨m1, m2, hu, hdj, hP, hc⟩ := sep_iff.mp hm'
  have hreg : region p 8 m2 :=
    array64_to_region (xs := [v]) (by simp)
      (by rw [array64_cons, array64_nil, sep_emp]; exact hc)
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, hreg⟩, hQ m1 hP⟩

private theorem vk_stack8_exit2 {p1 p2 v1 v2 : BitVec 64} {P : Mem 64 → Prop} {Q : Cont [i64]}
    {done1 : Cont [i64]} {rc : BitVec 64} {m_out : Mem 64}
    (hdone1 : ∀ res mo, (∃ m', (Eq m' ⋆ region p1 8) mo ∧ Q res m') → done1 res mo)
    (hm : (cell64 p2 v2 ⋆ cell64 p1 v1 ⋆ P) m_out) (hQ : ∀ m', P m' → Q (rc, ()) m') :
    ∃ m', (Eq m' ⋆ region p2 8) m_out ∧ done1 (rc, ()) m' :=
  vk_stack8_exit (fperm% hm : (cell64 p2 v2 ⋆ _) m_out) fun m' hm' =>
    hdone1 (rc, ()) m' (vk_stack8_exit (fperm% hm' : (cell64 p1 v1 ⋆ _) m') hQ)

private theorem vk_stack8_exit3 {p1 p2 p3 v1 v2 v3 : BitVec 64} {P : Mem 64 → Prop}
    {Q done1 done2 : Cont [i64]} {rc : BitVec 64} {m_out : Mem 64}
    (hdone1 : ∀ res mo, (∃ m', (Eq m' ⋆ region p1 8) mo ∧ Q res m') → done1 res mo)
    (hdone2 : ∀ res mo, (∃ m', (Eq m' ⋆ region p2 8) mo ∧ done1 res m') → done2 res mo)
    (hm : (cell64 p3 v3 ⋆ cell64 p2 v2 ⋆ cell64 p1 v1 ⋆ P) m_out)
    (hQ : ∀ m', P m' → Q (rc, ()) m') :
    ∃ m', (Eq m' ⋆ region p3 8) m_out ∧ done2 (rc, ()) m' :=
  vk_stack8_exit (fperm% hm : (cell64 p3 v3 ⋆ _) m_out) fun m' hm' =>
    hdone2 (rc, ()) m' (vk_stack8_exit2 hdone1 (fperm% hm') hQ)

private theorem vk_stack8_exit4 {p1 p2 p3 p4 v1 v2 v3 v4 : BitVec 64} {P : Mem 64 → Prop}
    {Q done1 done2 done3 : Cont [i64]} {rc : BitVec 64} {m_out : Mem 64}
    (hdone1 : ∀ res mo, (∃ m', (Eq m' ⋆ region p1 8) mo ∧ Q res m') → done1 res mo)
    (hdone2 : ∀ res mo, (∃ m', (Eq m' ⋆ region p2 8) mo ∧ done1 res m') → done2 res mo)
    (hdone3 : ∀ res mo, (∃ m', (Eq m' ⋆ region p3 8) mo ∧ done2 res m') → done3 res mo)
    (hm : (cell64 p4 v4 ⋆ cell64 p3 v3 ⋆ cell64 p2 v2 ⋆ cell64 p1 v1 ⋆ P) m_out)
    (hQ : ∀ m', P m' → Q (rc, ()) m') :
    ∃ m', (Eq m' ⋆ region p4 8) m_out ∧ done3 (rc, ()) m' :=
  vk_stack8_exit (fperm% hm : (cell64 p4 v4 ⋆ _) m_out) fun m' hm' =>
    hdone3 (rc, ()) m' (vk_stack8_exit3 hdone1 hdone2 (fperm% hm') hQ)

private theorem vk_stack8_exit5 {p1 p2 p3 p4 p5 v1 v2 v3 v4 v5 : BitVec 64} {P : Mem 64 → Prop}
    {Q done1 done2 done3 done4 : Cont [i64]} {rc : BitVec 64} {m_out : Mem 64}
    (hdone1 : ∀ res mo, (∃ m', (Eq m' ⋆ region p1 8) mo ∧ Q res m') → done1 res mo)
    (hdone2 : ∀ res mo, (∃ m', (Eq m' ⋆ region p2 8) mo ∧ done1 res m') → done2 res mo)
    (hdone3 : ∀ res mo, (∃ m', (Eq m' ⋆ region p3 8) mo ∧ done2 res m') → done3 res mo)
    (hdone4 : ∀ res mo, (∃ m', (Eq m' ⋆ region p4 8) mo ∧ done3 res m') → done4 res mo)
    (hm : (cell64 p5 v5 ⋆ cell64 p4 v4 ⋆ cell64 p3 v3 ⋆ cell64 p2 v2 ⋆ cell64 p1 v1 ⋆ P) m_out)
    (hQ : ∀ m', P m' → Q (rc, ()) m') :
    ∃ m', (Eq m' ⋆ region p5 8) m_out ∧ done4 (rc, ()) m' :=
  vk_stack8_exit (fperm% hm : (cell64 p5 v5 ⋆ _) m_out) fun m' hm' =>
    hdone4 (rc, ()) m' (vk_stack8_exit4 hdone1 hdone2 hdone3 (fperm% hm') hQ)


private theorem vk_numInArena_zero {st : VkAlgArenaState} {off : Nat}
    (hWf : st.Wf) (hOff : off ≤ st.len) :
    VkAlgNumInArena st ⟨off, 0, 0, 0⟩ := by
  have h1 := hWf.1; have h3 := hWf.2.2.1
  exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
    fun _ => rfl, fun k hk => by dsimp at hk; omega, fun h => by dsimp at h; omega⟩


private theorem vk_prefix12_to_limbs {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆ R) m := by
  unfold VkAlgArenaPrefixAt at hm; exact fperm% hm

private theorem vk_limbs_to_prefix12 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m := by
  unfold VkAlgArenaPrefixAt; exact fperm% hm


private theorem vk_poly1BufAt_open {p cPtr : BitVec 64} {cap : Nat} {st : VkAlgArenaState}
    {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ R) m) :
    cs.length ≤ cap ∧ cap ≤ vkAlgMaxPoly1Len ∧ (∀ n ∈ cs, VkAlgNumInArena st n) ∧
    (∀ h : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) ∧
    ∃ pad : BitVec 64,
      (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
       VkAlgNumArrayAt cPtr cs ⋆
       VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (cap - cs.length)) ⋆ R) m := by
  obtain ⟨mA, mR, hu, hdj, ⟨h1, h2, h3, h4, pad, hB⟩, hR⟩ := sep_iff.mp hm
  exact ⟨h1, h2, h3, h4, pad, fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hB, hR⟩)⟩

private theorem vk_poly1Buf_parts_to_ro {p cPtr pad : BitVec 64} {cap : Nat}
    {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : cs.length ≤ cap) (hCap : cap ≤ vkAlgMaxPoly1Len)
    (hm : (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
           VkAlgNumArrayAt cPtr cs ⋆ R) m) :
    VkAlgPoly1RoAt p ⟨cs, cap, pad.toNat⟩ m := by
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hHdr : (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
      (VkAlgNumArrayAt cPtr cs ⋆ R)) m := by fperm hm
  refine ⟨cPtr, hLen, hCap, pad.isLt,
    by simpa using loadVal_array64 (i := 0) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 1) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 2) (by simp) hHdr,
    by have h3 := loadVal_array64 (i := 3) (by simp) hHdr; simpa [BitVec.ofNat_toNat] using h3,
    vkAlgNumArrayAt_to_ro (by dsimp; omega) (fperm% hm : (VkAlgNumArrayAt cPtr cs ⋆ _) m)⟩

private theorem vk_poly1Buf_parts_to_slot {p cPtr pad : BitVec 64} {cap : Nat}
    {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : cs.length ≤ cap) (hCap : cap ≤ vkAlgMaxPoly1Len)
    (hm : (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
           VkAlgNumArrayAt cPtr cs ⋆
           VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * cs.length))
             (4 * (cap - cs.length)) ⋆ R) m) :
    (VkAlgPoly1BufSlot p cPtr cap ⋆ R) m := by
  have h1 := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt cPtr cs ⋆ _) m)
  have h2 : (VkAlgWordSlots cPtr (4 * cs.length) ⋆
      VkAlgWordSlots (cPtr + BitVec.ofNat 64 (8 * (4 * cs.length))) (4 * cap - 4 * cs.length) ⋆
      (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆ R)) m := by
    rw [show 8 * (4 * cs.length) = 32 * cs.length by omega,
      show 4 * cap - 4 * cs.length = 4 * (cap - cs.length) by omega]
    exact fperm% h1
  have h3 := vkAlgWordSlots_join_sep (n := 4 * cap) (4 * cs.length) (by omega) h2
  obtain ⟨mL, mR, hu, hdj, hB, hR⟩ := sep_iff.mp
    (fperm% h3 : ((array64 p _ ⋆ VkAlgWordSlots cPtr (4 * cap)) ⋆ R) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hdj, ⟨hCap, BitVec.ofNat 64 cs.length, pad, hB⟩, hR⟩


/-! ## 4. Shared Layer-3 Scratch Carving & `Poly2BufAt` Helpers -/

private theorem vk_poly2BufAt_open {p cPtr : BitVec 64} {su lu lv : Nat} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgPoly2BufAt p cPtr su st lu lv ⋆ R) m) :
    lu ≤ su ∧ su ≤ vkAlgMaxBivLen ∧ lv ≤ vkAlgMaxBivLen ∧
    ∃ grid : List VkAlgNumModel,
      grid.length = lv * su ∧ VkAlgPoly2GridInArena st lu lv su grid ∧
      (array64 p [cPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 su] ⋆
       VkAlgNumArrayAt cPtr grid ⋆
       VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * (lv * su)))
         (4 * ((vkAlgMaxBivLen - lv) * su)) ⋆ R) m := by
  obtain ⟨mA, mR, hu, hdj, ⟨h1, h2, h3, grid, hgl, hin, hB⟩, hR⟩ := sep_iff.mp hm
  exact ⟨h1, h2, h3, grid, hgl, hin, fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hB, hR⟩)⟩

private theorem vk_poly2Buf_parts_to_ro {p cPtr : BitVec 64} {su lu lv : Nat}
    {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : lu ≤ su) (h2 : su ≤ vkAlgMaxBivLen) (h3 : lv ≤ vkAlgMaxBivLen)
    (hgl : grid.length = lv * su)
    (hm : (array64 p [cPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 su] ⋆
           VkAlgNumArrayAt cPtr grid ⋆ R) m) :
    VkAlgPoly2RoAt p lu lv su grid m := by
  have hBivV : vkAlgMaxBivLen = 13 := rfl
  have hMul : lv * su ≤ 169 := by have h := Nat.mul_le_mul h3 h2; rw [hBivV] at h; exact h
  have hHdr : (array64 p [cPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 su] ⋆
      (VkAlgNumArrayAt cPtr grid ⋆ R)) m := by fperm hm
  refine ⟨cPtr, h1, h2, h3, hgl,
    by simpa using loadVal_array64 (i := 0) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 1) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 2) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 3) (by simp) hHdr,
    vkAlgNumArrayAt_to_ro (by omega) (fperm% hm : (VkAlgNumArrayAt cPtr grid ⋆ _) m)⟩

private theorem vk_poly2Buf_parts_to_words {p cPtr : BitVec 64} {su lu lv : Nat}
    {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (h3 : lv ≤ vkAlgMaxBivLen) (hgl : grid.length = lv * su)
    (hm : (array64 p [cPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 su] ⋆
           VkAlgNumArrayAt cPtr grid ⋆
           VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * (lv * su)))
             (4 * ((vkAlgMaxBivLen - lv) * su)) ⋆ R) m) :
    (VkAlgWordSlots p 4 ⋆ VkAlgWordSlots cPtr (4 * (vkAlgMaxBivLen * su)) ⋆ R) m := by
  have h1 := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt cPtr grid ⋆ _) m)
  rw [hgl] at h1
  have hmul : lv * su ≤ vkAlgMaxBivLen * su := Nat.mul_le_mul_right su h3
  have hSub : (vkAlgMaxBivLen - lv) * su = vkAlgMaxBivLen * su - lv * su := Nat.sub_mul _ _ _
  have hJoin := vkAlgWordSlots_join_sep (base := cPtr) (n := 4 * (vkAlgMaxBivLen * su))
    (4 * (lv * su)) (by omega)
    (by rw [show 8 * (4 * (lv * su)) = 32 * (lv * su) by omega,
          show 4 * (vkAlgMaxBivLen * su) - 4 * (lv * su) = 4 * ((vkAlgMaxBivLen - lv) * su) by
            omega]
        exact fperm% h1)
  obtain ⟨mH, mRest, hu, hdj, hA, hRest⟩ := sep_iff.mp
    (fperm% hJoin : (array64 p _ ⋆ _) m)
  have hW : (VkAlgWordSlots p 4 ⋆ _) m :=
    sep_iff.mpr ⟨mH, mRest, hu, hdj, ⟨_, rfl, hA⟩, hRest⟩
  exact fperm% hW

private theorem vk_wordSlots_split_nat {base : BitVec 64} {n : Nat} (k : Nat) (hk : k ≤ n)
    {off1 off2 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off1 + 8 * k = off2) (hn2 : n - k = n2)
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 off1) n ⋆ R) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 off1) k ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 off2) n2 ⋆ R) m := by
  have h := vkAlgWordSlots_split_sep k hk hm
  rwa [vkAlg_bv64_add_ofNat, hoff, hn2] at h

private theorem vk_wordSlots_join_nat {base : BitVec 64} {n : Nat} (k : Nat) (hk : k ≤ n)
    {off1 off2 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off1 + 8 * k = off2) (hn2 : n - k = n2)
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 off1) k ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 off2) n2 ⋆ R) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 off1) n ⋆ R) m := by
  apply vkAlgWordSlots_join_sep k hk
  rwa [vkAlg_bv64_add_ofNat, hoff, hn2]

private def VkCertScrRest (scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
    (nCap pCap bCap rCap : Nat) : Mem 64 → Prop :=
  array64 scrPtr
    [ numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap
    , bivsPtr, BitVec.ofNat 64 bCap, ratsPtr, BitVec.ofNat 64 rCap ] ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1710)) (4 * 338) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2386)) (4 * 169) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * (nCap - 2753)) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * (pCap - 24)) ⋆
  VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 2)) (4 * 3) ⋆
  VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 7)) (4 * (bCap - 7)) ⋆
  VkAlgWordSlots ratsPtr 8 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 64 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 12)) 16 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 15)) (8 * (rCap - 15))

private theorem vk_cert_scr_open {scrPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgScratchAt scrPtr ⋆ R) m) :
    ∃ (numsPtr polysPtr bivsPtr ratsPtr : BitVec 64) (nCap pCap bCap rCap : Nat),
      3584 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧ 32 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      8 ≤ bCap ∧ bCap ≤ vkAlgMaxCount ∧ 16 ≤ rCap ∧ rCap ≤ vkAlgMaxCount ∧
      (VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
       VkAlgWordSlots numsPtr (4 * 1710) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 169) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2217)) (4 * 169) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
       VkAlgWordSlots polysPtr (4 * 22) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) 4 ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
       VkAlgWordSlots bivsPtr (4 * 2) ⋆
       VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 5)) 4 ⋆
       VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 6)) 4 ⋆
       VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m := by
  obtain ⟨np, pp, bp, rp, nc, pc, bc, rc, h1, h2, h3, h4, h5, h6, h7, h8, hA⟩ :=
    vkAlgScratchAt_open hm
  have n1 := vkAlgWordSlots_split_sep (4 * 1710) (by omega)
    (fperm% hA : (VkAlgWordSlots np (4 * nc) ⋆ _) m)
  rw [show 8 * (4 * 1710) = 32 * 1710 by decide,
    show 4 * nc - 4 * 1710 = 4 * (nc - 1710) by omega] at n1
  have n2 := vk_wordSlots_split_nat (base := np) (off1 := 32 * 1710) (n := 4 * (nc - 1710))
    (4 * 338) (by omega) (off2 := 32 * 2048) (n2 := 4 * (nc - 2048)) (by decide) (by omega)
    (fperm% n1)
  have n3 := vk_wordSlots_split_nat (base := np) (off1 := 32 * 2048) (n := 4 * (nc - 2048))
    (4 * 169) (by omega) (off2 := 32 * 2217) (n2 := 4 * (nc - 2217)) (by decide) (by omega)
    (fperm% n2)
  have n4 := vk_wordSlots_split_nat (base := np) (off1 := 32 * 2217) (n := 4 * (nc - 2217))
    (4 * 169) (by omega) (off2 := 32 * 2386) (n2 := 4 * (nc - 2386)) (by decide) (by omega)
    (fperm% n3)
  have n5 := vk_wordSlots_split_nat (base := np) (off1 := 32 * 2386) (n := 4 * (nc - 2386))
    (4 * 169) (by omega) (off2 := 32 * 2555) (n2 := 4 * (nc - 2555)) (by decide) (by omega)
    (fperm% n4)
  have n6 := vk_wordSlots_split_nat (base := np) (off1 := 32 * 2555) (n := 4 * (nc - 2555))
    (4 * 132) (by omega) (off2 := 32 * 2687) (n2 := 4 * (nc - 2687)) (by decide) (by omega)
    (fperm% n5)
  have n7 := vk_wordSlots_split_nat (base := np) (off1 := 32 * 2687) (n := 4 * (nc - 2687))
    (4 * 33) (by omega) (off2 := 32 * 2720) (n2 := 4 * (nc - 2720)) (by decide) (by omega)
    (fperm% n6)
  have n8 := vk_wordSlots_split_nat (base := np) (off1 := 32 * 2720) (n := 4 * (nc - 2720))
    (4 * 33) (by omega) (off2 := 32 * 2753) (n2 := 4 * (nc - 2753)) (by decide) (by omega)
    (fperm% n7)
  have p1 := vkAlgWordSlots_split_sep (4 * 22) (by omega)
    (fperm% n8 : (VkAlgWordSlots pp (4 * pc) ⋆ _) m)
  rw [show 8 * (4 * 22) = 32 * 22 by decide,
    show 4 * pc - 4 * 22 = 4 * (pc - 22) by omega] at p1
  have p2 := vk_wordSlots_split_nat (base := pp) (off1 := 32 * 22) (n := 4 * (pc - 22))
    4 (by omega) (off2 := 32 * 23) (n2 := 4 * (pc - 23)) (by decide) (by omega) (fperm% p1)
  have p3 := vk_wordSlots_split_nat (base := pp) (off1 := 32 * 23) (n := 4 * (pc - 23))
    4 (by omega) (off2 := 32 * 24) (n2 := 4 * (pc - 24)) (by decide) (by omega) (fperm% p2)
  have b1 := vkAlgWordSlots_split_sep (4 * 2) (by omega)
    (fperm% p3 : (VkAlgWordSlots bp (4 * bc) ⋆ _) m)
  rw [show 8 * (4 * 2) = 32 * 2 by decide,
    show 4 * bc - 4 * 2 = 4 * (bc - 2) by omega] at b1
  have b2 := vk_wordSlots_split_nat (base := bp) (off1 := 32 * 2) (n := 4 * (bc - 2))
    (4 * 3) (by omega) (off2 := 32 * 5) (n2 := 4 * (bc - 5)) (by decide) (by omega) (fperm% b1)
  have b3 := vk_wordSlots_split_nat (base := bp) (off1 := 32 * 5) (n := 4 * (bc - 5))
    4 (by omega) (off2 := 32 * 6) (n2 := 4 * (bc - 6)) (by decide) (by omega) (fperm% b2)
  have b4 := vk_wordSlots_split_nat (base := bp) (off1 := 32 * 6) (n := 4 * (bc - 6))
    4 (by omega) (off2 := 32 * 7) (n2 := 4 * (bc - 7)) (by decide) (by omega) (fperm% b3)
  have r1 := vkAlgWordSlots_split_sep 8 (by omega)
    (fperm% b4 : (VkAlgWordSlots rp (8 * rc) ⋆ _) m)
  rw [show 8 * rc - 8 = 8 * (rc - 1) by omega] at r1
  have r2 := vk_wordSlots_split_nat (base := rp) (off1 := 64) (n := 8 * (rc - 1))
    8 (by omega) (off2 := 64 * 2) (n2 := 8 * (rc - 2)) (by decide) (by omega) (fperm% r1)
  have r3 := vk_wordSlots_split_nat (base := rp) (off1 := 64 * 2) (n := 8 * (rc - 2))
    64 (by omega) (off2 := 64 * 10) (n2 := 8 * (rc - 10)) (by decide) (by omega) (fperm% r2)
  have r4 := vk_wordSlots_split_nat (base := rp) (off1 := 64 * 10) (n := 8 * (rc - 10))
    16 (by omega) (off2 := 64 * 12) (n2 := 8 * (rc - 12)) (by decide) (by omega) (fperm% r3)
  have r5 := vk_wordSlots_split_nat (base := rp) (off1 := 64 * 12) (n := 8 * (rc - 12))
    16 (by omega) (off2 := 64 * 14) (n2 := 8 * (rc - 14)) (by decide) (by omega) (fperm% r4)
  have r6 := vk_wordSlots_split_nat (base := rp) (off1 := 64 * 14) (n := 8 * (rc - 14))
    8 (by omega) (off2 := 64 * 15) (n2 := 8 * (rc - 15)) (by decide) (by omega) (fperm% r5)
  refine ⟨np, pp, bp, rp, nc, pc, bc, rc, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  unfold VkCertScrRest; exact fperm% r6

private theorem vk_cert_scr_close {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : 3584 ≤ nCap) (h2 : nCap ≤ vkAlgMaxCount)
    (h3 : 32 ≤ pCap) (h4 : pCap ≤ vkAlgMaxCount)
    (h5 : 8 ≤ bCap) (h6 : bCap ≤ vkAlgMaxCount)
    (h7 : 16 ≤ rCap) (h8 : rCap ≤ vkAlgMaxCount)
    (hm : (VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
           VkAlgWordSlots numsPtr (4 * 1710) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2217)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
           VkAlgWordSlots polysPtr (4 * 22) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) 4 ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
           VkAlgWordSlots bivsPtr (4 * 2) ⋆
           VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 5)) 4 ⋆
           VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 6)) 4 ⋆
           VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m) :
    (VkAlgScratchAt scrPtr ⋆ R) m := by
  unfold VkCertScrRest at hm
  have r6 := vk_wordSlots_join_nat (base := ratsPtr) (off1 := 64 * 14) (off2 := 64 * 15)
    (n := 8 * (rCap - 14)) (n2 := 8 * (rCap - 15)) 8 (by omega) (by decide) (by omega) (fperm% hm)
  have r5 := vk_wordSlots_join_nat (base := ratsPtr) (off1 := 64 * 12) (off2 := 64 * 14)
    (n := 8 * (rCap - 12)) (n2 := 8 * (rCap - 14)) 16 (by omega) (by decide) (by omega) (fperm% r6)
  have r4 := vk_wordSlots_join_nat (base := ratsPtr) (off1 := 64 * 10) (off2 := 64 * 12)
    (n := 8 * (rCap - 10)) (n2 := 8 * (rCap - 12)) 16 (by omega) (by decide) (by omega) (fperm% r5)
  have r3 := vk_wordSlots_join_nat (base := ratsPtr) (off1 := 64 * 2) (off2 := 64 * 10)
    (n := 8 * (rCap - 2)) (n2 := 8 * (rCap - 10)) 64 (by omega) (by decide) (by omega) (fperm% r4)
  have r2 := vk_wordSlots_join_nat (base := ratsPtr) (off1 := 64) (off2 := 64 * 2)
    (n := 8 * (rCap - 1)) (n2 := 8 * (rCap - 2)) 8 (by omega) (by decide) (by omega) (fperm% r3)
  have r1 := vkAlgWordSlots_join_sep (base := ratsPtr) (n := 8 * rCap) 8 (by omega)
    (by rw [show 8 * rCap - 8 = 8 * (rCap - 1) by omega]; exact fperm% r2)
  have b4 := vk_wordSlots_join_nat (base := bivsPtr) (off1 := 32 * 6) (off2 := 32 * 7)
    (n := 4 * (bCap - 6)) (n2 := 4 * (bCap - 7)) 4 (by omega) (by decide) (by omega) (fperm% r1)
  have b3 := vk_wordSlots_join_nat (base := bivsPtr) (off1 := 32 * 5) (off2 := 32 * 6)
    (n := 4 * (bCap - 5)) (n2 := 4 * (bCap - 6)) 4 (by omega) (by decide) (by omega) (fperm% b4)
  have b2 := vk_wordSlots_join_nat (base := bivsPtr) (off1 := 32 * 2) (off2 := 32 * 5)
    (n := 4 * (bCap - 2)) (n2 := 4 * (bCap - 5)) (4 * 3) (by omega) (by decide) (by omega)
    (fperm% b3)
  have b1 := vkAlgWordSlots_join_sep (base := bivsPtr) (n := 4 * bCap) (4 * 2) (by omega)
    (by rw [show 8 * (4 * 2) = 32 * 2 by decide, show 4 * bCap - 4 * 2 = 4 * (bCap - 2) by omega]
        exact fperm% b2)
  have p3 := vk_wordSlots_join_nat (base := polysPtr) (off1 := 32 * 23) (off2 := 32 * 24)
    (n := 4 * (pCap - 23)) (n2 := 4 * (pCap - 24)) 4 (by omega) (by decide) (by omega) (fperm% b1)
  have p2 := vk_wordSlots_join_nat (base := polysPtr) (off1 := 32 * 22) (off2 := 32 * 23)
    (n := 4 * (pCap - 22)) (n2 := 4 * (pCap - 23)) 4 (by omega) (by decide) (by omega) (fperm% p3)
  have p1 := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * pCap) (4 * 22) (by omega)
    (by rw [show 8 * (4 * 22) = 32 * 22 by decide,
          show 4 * pCap - 4 * 22 = 4 * (pCap - 22) by omega]
        exact fperm% p2)
  have n8 := vk_wordSlots_join_nat (base := numsPtr) (off1 := 32 * 2720) (off2 := 32 * 2753)
    (n := 4 * (nCap - 2720)) (n2 := 4 * (nCap - 2753)) (4 * 33) (by omega) (by decide)
    (by omega) (fperm% p1)
  have n7 := vk_wordSlots_join_nat (base := numsPtr) (off1 := 32 * 2687) (off2 := 32 * 2720)
    (n := 4 * (nCap - 2687)) (n2 := 4 * (nCap - 2720)) (4 * 33) (by omega) (by decide)
    (by omega) (fperm% n8)
  have n6 := vk_wordSlots_join_nat (base := numsPtr) (off1 := 32 * 2555) (off2 := 32 * 2687)
    (n := 4 * (nCap - 2555)) (n2 := 4 * (nCap - 2687)) (4 * 132) (by omega) (by decide)
    (by omega) (fperm% n7)
  have n5 := vk_wordSlots_join_nat (base := numsPtr) (off1 := 32 * 2386) (off2 := 32 * 2555)
    (n := 4 * (nCap - 2386)) (n2 := 4 * (nCap - 2555)) (4 * 169) (by omega) (by decide)
    (by omega) (fperm% n6)
  have n4 := vk_wordSlots_join_nat (base := numsPtr) (off1 := 32 * 2217) (off2 := 32 * 2386)
    (n := 4 * (nCap - 2217)) (n2 := 4 * (nCap - 2386)) (4 * 169) (by omega) (by decide)
    (by omega) (fperm% n5)
  have n3 := vk_wordSlots_join_nat (base := numsPtr) (off1 := 32 * 2048) (off2 := 32 * 2217)
    (n := 4 * (nCap - 2048)) (n2 := 4 * (nCap - 2217)) (4 * 169) (by omega) (by decide)
    (by omega) (fperm% n4)
  have n2 := vk_wordSlots_join_nat (base := numsPtr) (off1 := 32 * 1710) (off2 := 32 * 2048)
    (n := 4 * (nCap - 1710)) (n2 := 4 * (nCap - 2048)) (4 * 338) (by omega) (by decide)
    (by omega) (fperm% n3)
  have n1 := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * nCap) (4 * 1710) (by omega)
    (by rw [show 8 * (4 * 1710) = 32 * 1710 by decide,
          show 4 * nCap - 4 * 1710 = 4 * (nCap - 1710) by omega]
        exact fperm% n2)
  exact vkAlgScratchAt_close h1 h2 h3 h4 h5 h6 h7 h8 (fperm% n1)

private theorem vk_cert_scr_rest_to_ro {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : 3584 ≤ nCap) (h2 : nCap ≤ vkAlgMaxCount)
    (h3 : 32 ≤ pCap) (h4 : pCap ≤ vkAlgMaxCount)
    (h5 : 8 ≤ bCap) (h6 : bCap ≤ vkAlgMaxCount)
    (h7 : 16 ≤ rCap) (h8 : rCap ≤ vkAlgMaxCount)
    (hm : (VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆ R) m) :
    VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m := by
  unfold VkCertScrRest at hm
  exact vkAlgScratchHdr_to_ro h1 h2 h3 h4 h5 h6 h7 h8 (fperm% hm)

private theorem vk_cert_res_carve {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ R) m) :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
     VkAlgWordSlots numsPtr (4 * 462) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1203)) (4 * 507) ⋆
     VkAlgWordSlots polysPtr (4 * 14) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 16)) (4 * 6) ⋆ R) m := by
  have hn := vkAlgWordSlots_carve (base := numsPtr) (n := 4 * 1710) (4 * 462) (4 * 741) (by decide)
    (fperm% hm : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ _) m)
  rw [show 8 * (4 * 462) = 32 * 462 by decide, show 8 * (4 * 462 + 4 * 741) = 32 * 1203 by decide,
    show 4 * 1710 - (4 * 462 + 4 * 741) = 4 * 507 by decide] at hn
  have hp := vkAlgWordSlots_carve (base := polysPtr) (n := 4 * 22) (4 * 14) (4 * 2) (by decide)
    (fperm% hn : (VkAlgWordSlots polysPtr (4 * 22) ⋆ _) m)
  rw [show 8 * (4 * 14) = 32 * 14 by decide, show 8 * (4 * 14 + 4 * 2) = 32 * 16 by decide,
    show 4 * 22 - (4 * 14 + 4 * 2) = 4 * 6 by decide] at hp
  exact fperm% hp

private theorem vk_cert_res_uncarve {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
           VkAlgWordSlots numsPtr (4 * 462) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1203)) (4 * 507) ⋆
           VkAlgWordSlots polysPtr (4 * 14) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 16)) (4 * 6) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ R) m := by
  have hn := vkAlgWordSlots_uncarve (base := numsPtr) (n := 4 * 1710) (4 * 462) (4 * 741)
    (by decide)
    (by rw [show 8 * (4 * 462) = 32 * 462 by decide,
          show 8 * (4 * 462 + 4 * 741) = 32 * 1203 by decide,
          show 4 * 1710 - (4 * 462 + 4 * 741) = 4 * 507 by decide]; exact fperm% hm)
  have hp := vkAlgWordSlots_uncarve (base := polysPtr) (n := 4 * 22) (4 * 14) (4 * 2) (by decide)
    (by rw [show 8 * (4 * 14) = 32 * 14 by decide, show 8 * (4 * 14 + 4 * 2) = 32 * 16 by decide,
          show 4 * 22 - (4 * 14 + 4 * 2) = 4 * 6 by decide]; exact fperm% hn)
  exact fperm% hp

private theorem vk_cert_sturm_carve {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 396)) (4 * 1314) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * 10) ⋆ R) m := by
  have hn := vkAlgWordSlots_split_sep (4 * 396) (by decide)
    (fperm% hm : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ _) m)
  rw [show 8 * (4 * 396) = 32 * 396 by decide, show 4 * 1710 - 4 * 396 = 4 * 1314 by decide] at hn
  have hp := vkAlgWordSlots_split_sep (4 * 12) (by decide)
    (fperm% hn : (VkAlgWordSlots polysPtr (4 * 22) ⋆ _) m)
  rw [show 8 * (4 * 12) = 32 * 12 by decide, show 4 * 22 - 4 * 12 = 4 * 10 by decide] at hp
  exact fperm% hp

private theorem vk_cert_sturm_uncarve {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 396)) (4 * 1314) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * 10) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ R) m := by
  have hn := vkAlgWordSlots_join_sep (n := 4 * 1710) (4 * 396) (by decide)
    (by rw [show 8 * (4 * 396) = 32 * 396 by decide,
          show 4 * 1710 - 4 * 396 = 4 * 1314 by decide]; exact fperm% hm)
  have hp := vkAlgWordSlots_join_sep (n := 4 * 22) (4 * 12) (by decide)
    (by rw [show 8 * (4 * 12) = 32 * 12 by decide, show 4 * 22 - 4 * 12 = 4 * 10 by decide]
        exact fperm% hn)
  exact fperm% hp

/-! ## 6. Function 22: `brep_vkalg_cert_curve_in_halfspace_wp` -/

private theorem vk_numSlot_store_keep {p : BitVec 64} (n : VkAlgNumModel)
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

private theorem vk_cert_linp_init {hdrPtr bufPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * 169) ⋆ R) m) :
    let m1 := storeMem m i64 hdrPtr bufPtr
    let m2 := storeMem m1 i64 (hdrPtr + 8#64) 2#64
    let m3 := storeMem m2 i64 (hdrPtr + 16#64) 2#64
    let m4 := storeMem m3 i64 (hdrPtr + 24#64) 2#64
    storeOk m i64 hdrPtr ∧ storeOk m1 i64 (hdrPtr + 8#64) ∧
    storeOk m2 i64 (hdrPtr + 16#64) ∧ storeOk m3 i64 (hdrPtr + 24#64) ∧
    (array64 hdrPtr [bufPtr, 2#64, 2#64, 2#64] ⋆
     VkAlgNumSlot bufPtr ⋆ VkAlgNumSlot (bufPtr + 32#64) ⋆
     VkAlgNumSlot (bufPtr + 64#64) ⋆ VkAlgNumSlot (bufPtr + 96#64) ⋆
     VkAlgWordSlots (bufPtr + 128#64) (4 * 165) ⋆ R) m4 := by
  obtain ⟨mL, mR, hu, hdj, ⟨ws, hLen, hArr⟩, hR⟩ := sep_iff.mp
    (fperm% hm : (VkAlgWordSlots hdrPtr 4 ⋆ (VkAlgWordSlots bufPtr (4 * 169) ⋆ R)) m)
  match ws, hLen with
  | [w0, w1, w2, w3], _ =>
    have hm0 : (array64 hdrPtr [w0, w1, w2, w3] ⋆ (VkAlgWordSlots bufPtr (4 * 169) ⋆ R)) m :=
      sep_iff.mpr ⟨mL, mR, hu, hdj, hArr, hR⟩
    obtain ⟨o0, hm1⟩ := store_array64 bufPtr (i := 0) (by simp) hm0
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at o0 hm1
    obtain ⟨o1, hm2⟩ := store_array64 2#64 (i := 1) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm2
    obtain ⟨o2, hm3⟩ := store_array64 2#64 (i := 2) (by simp) hm2
    simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm3
    obtain ⟨o3, hm4⟩ := store_array64 2#64 (i := 3) (by simp) hm3
    simp only [List.set_cons_succ, List.set_cons_zero] at o3 hm4
    have s1 := vkAlgWordSlots_split_sep (n := 4 * 169) 4 (by decide)
      (fperm% hm4 : (VkAlgWordSlots bufPtr (4 * 169) ⋆ _) _)
    have s2 := vkAlgWordSlots_split_sep (base := bufPtr + 32#64) (n := 4 * 168) 4 (by decide)
      (fperm% s1 : (VkAlgWordSlots (bufPtr + 32#64) (4 * 168) ⋆ _) _)
    rw [show bufPtr + 32#64 + BitVec.ofNat 64 (8 * 4) = bufPtr + 64#64 by
      rw [BitVec.add_assoc]; rfl] at s2
    have s3 := vkAlgWordSlots_split_sep (base := bufPtr + 64#64) (n := 4 * 167) 4 (by decide)
      (fperm% s2 : (VkAlgWordSlots (bufPtr + 64#64) (4 * 167) ⋆ _) _)
    rw [show bufPtr + 64#64 + BitVec.ofNat 64 (8 * 4) = bufPtr + 96#64 by
      rw [BitVec.add_assoc]; rfl] at s3
    have s4 := vkAlgWordSlots_split_sep (base := bufPtr + 96#64) (n := 4 * 166) 4 (by decide)
      (fperm% s3 : (VkAlgWordSlots (bufPtr + 96#64) (4 * 166) ⋆ _) _)
    rw [show bufPtr + 96#64 + BitVec.ofNat 64 (8 * 4) = bufPtr + 128#64 by
      rw [BitVec.add_assoc]; rfl] at s4
    exact ⟨o0, o1, o2, o3, fperm% [VkAlgNumSlot] s4⟩

private theorem vk_cert_linp_pack4 {bufPtr : BitVec 64} {n0 n1 n2 n3 : VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumAt bufPtr n0 ⋆ VkAlgNumAt (bufPtr + 32#64) n1 ⋆
           VkAlgNumAt (bufPtr + 64#64) n2 ⋆ VkAlgNumAt (bufPtr + 96#64) n3 ⋆
           VkAlgWordSlots (bufPtr + 128#64) (4 * 165) ⋆ R) m) :
    (VkAlgNumArrayAt bufPtr [n0, n1, n2, n3] ⋆
     VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * 4)) (4 * (169 - 4)) ⋆ R) m := by
  have a0 := vkAlgNumArrayAt_snoc (xs := []) (x := n0)
    (R := VkAlgNumAt (bufPtr + 32#64) n1 ⋆ VkAlgNumAt (bufPtr + 64#64) n2 ⋆
      VkAlgNumAt (bufPtr + 96#64) n3 ⋆ VkAlgWordSlots (bufPtr + 128#64) (4 * 165) ⋆ R)
    (by simp only [vkAlgNumArrayAt_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero, emp_sep]
        exact fperm% hm)
  simp only [List.nil_append] at a0
  have a1 := vkAlgNumArrayAt_snoc (xs := [n0]) (x := n1)
    (R := VkAlgNumAt (bufPtr + 64#64) n2 ⋆ VkAlgNumAt (bufPtr + 96#64) n3 ⋆
      VkAlgWordSlots (bufPtr + 128#64) (4 * 165) ⋆ R) (fperm% a0)
  simp only [List.cons_append, List.nil_append] at a1
  have a2 := vkAlgNumArrayAt_snoc (xs := [n0, n1]) (x := n2)
    (R := VkAlgNumAt (bufPtr + 96#64) n3 ⋆ VkAlgWordSlots (bufPtr + 128#64) (4 * 165) ⋆ R)
    (fperm% a1)
  simp only [List.cons_append, List.nil_append] at a2
  have a3 := vkAlgNumArrayAt_snoc (xs := [n0, n1, n2]) (x := n3)
    (R := VkAlgWordSlots (bufPtr + 128#64) (4 * 165) ⋆ R) (fperm% a2)
  simp only [List.cons_append, List.nil_append] at a3
  exact fperm% a3

private theorem vk_cert_linp_pack2 {bufPtr : BitVec 64} {n0 n1 n2 n3 : VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumAt bufPtr n0 ⋆ VkAlgNumAt (bufPtr + 32#64) n1 ⋆
           VkAlgNumAt (bufPtr + 64#64) n2 ⋆ VkAlgNumAt (bufPtr + 96#64) n3 ⋆
           VkAlgWordSlots (bufPtr + 128#64) (4 * 165) ⋆ R) m) :
    (VkAlgNumArrayAt bufPtr [n0, n1] ⋆
     VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * 2)) (4 * (169 - 2)) ⋆ R) m := by
  have a0 := vkAlgNumArrayAt_snoc (xs := []) (x := n0)
    (R := VkAlgNumAt (bufPtr + 32#64) n1 ⋆ VkAlgNumAt (bufPtr + 64#64) n2 ⋆
      VkAlgNumAt (bufPtr + 96#64) n3 ⋆ VkAlgWordSlots (bufPtr + 128#64) (4 * 165) ⋆ R)
    (by simp only [vkAlgNumArrayAt_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero, emp_sep]
        exact fperm% hm)
  simp only [List.nil_append] at a0
  have a1 := vkAlgNumArrayAt_snoc (xs := [n0]) (x := n1)
    (R := VkAlgNumAt (bufPtr + 64#64) n2 ⋆ VkAlgNumAt (bufPtr + 96#64) n3 ⋆
      VkAlgWordSlots (bufPtr + 128#64) (4 * 165) ⋆ R) (fperm% a0)
  simp only [List.cons_append, List.nil_append] at a1
  have s2 := vkAlgNumAt_to_slot_sep (fperm% a1 : (VkAlgNumAt (bufPtr + 64#64) n2 ⋆ _) m)
  have s3 := vkAlgNumAt_to_slot_sep (fperm% s2 : (VkAlgNumAt (bufPtr + 96#64) n3 ⋆ _) m)
  have j1 := vkAlgWordSlots_join_sep (base := bufPtr + 96#64) (n := 4 * 166) 4 (by decide)
    (by rw [show bufPtr + 96#64 + BitVec.ofNat 64 (8 * 4) = bufPtr + 128#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% [VkAlgNumSlot] s3)
  have j2 := vkAlgWordSlots_join_sep (base := bufPtr + 64#64) (n := 4 * 167) 4 (by decide)
    (by rw [show bufPtr + 64#64 + BitVec.ofNat 64 (8 * 4) = bufPtr + 96#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% [VkAlgNumSlot] j1)
  exact fperm% j2

private theorem vk_cert_linp_to_words {hdrPtr bufPtr : BitVec 64} {lu2 su2 : Nat}
    {g2 : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hSu : su2 ≤ 2) (hLen : g2.length = 2 * su2)
    (hm : (array64 hdrPtr [bufPtr, BitVec.ofNat 64 lu2, 2#64, BitVec.ofNat 64 su2] ⋆
           VkAlgNumArrayAt bufPtr g2 ⋆
           VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * (2 * su2)))
             (4 * (169 - 2 * su2)) ⋆ R) m) :
    (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * 169) ⋆ R) m := by
  have h1 := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt bufPtr g2 ⋆ _) m)
  rw [hLen] at h1
  have hJ := vkAlgWordSlots_join_sep (base := bufPtr) (n := 4 * 169) (4 * (2 * su2)) (by omega)
    (by rw [show 8 * (4 * (2 * su2)) = 32 * (2 * su2) by omega,
          show 4 * 169 - 4 * (2 * su2) = 4 * (169 - 2 * su2) by omega]; exact fperm% h1)
  obtain ⟨mH, mRest, hu, hdj, hA, hRest⟩ := sep_iff.mp (fperm% hJ : (array64 hdrPtr _ ⋆ _) m)
  exact fperm%
    (sep_iff.mpr ⟨mH, mRest, hu, hdj, ⟨_, rfl, hA⟩, hRest⟩ : (VkAlgWordSlots hdrPtr 4 ⋆ _) m)

private abbrev VkHsBaseHeap (arenaPtr limbsPtr tmpPtr certOutPtr scrPtr numsPtr polysPtr bivsPtr
    ratsPtr : BitVec 64) (nCap pCap bCap rCap cv : Nat) (st : VkAlgArenaState)
    (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 certOutPtr (BitVec.ofNat 64 cv) ⋆
  VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
  VkAlgWordSlots numsPtr (4 * 1710) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 169) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2217)) (4 * 169) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * 33) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
  VkAlgWordSlots polysPtr (4 * 22) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) 4 ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
  VkAlgWordSlots bivsPtr (4 * 2) ⋆
  VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 5)) 4 ⋆
  VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 6)) 4 ⋆
  VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR

private abbrev VkHsFsfHeap (arenaPtr limbsPtr tmpPtr certOutPtr scrPtr numsPtr polysPtr bivsPtr
    ratsPtr : BitVec 64) (nCap pCap bCap rCap luF lvF cv : Nat) (st : VkAlgArenaState)
    (gridF : List VkAlgNumModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 certOutPtr (BitVec.ofNat 64 cv) ⋆
  VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
  VkAlgWordSlots numsPtr (4 * 1710) ⋆
  array64 (bivsPtr + 160#64)
    [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
  VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
  VkAlgWordSlots (numsPtr + 65536#64 + BitVec.ofNat 64 (32 * (lvF * 13)))
    (4 * ((vkAlgMaxBivLen - lvF) * 13)) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2217)) (4 * 169) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * 33) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
  VkAlgWordSlots polysPtr (4 * 22) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) 4 ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
  VkAlgWordSlots bivsPtr (4 * 2) ⋆
  VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 6)) 4 ⋆
  VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR

private theorem vk_hs_vert_step_wp {Γ : Env}
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr limbsPtr tmpPtr segPtr linPtr : BitVec 64}
    {offNum offDen : BitVec 64} {st : VkAlgArenaState}
    {linA linC uNum uDen : VkAlgNumModel} {mR m0 : Mem 64}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {doneP : Cont [i64]}
    {kOk : Expr Val Cont [i64]} {hc1 hc2 hc3 : _}
    (hWf : st.Wf) (hLinA : VkAlgNumInArena st linA) (hLinC : VkAlgNumInArena st linC)
    (hUNum : VkAlgNumInArena st uNum) (hUDen : VkAlgNumInArena st uDen)
    (hRoA : VkAlgNumRoAt linPtr linA mR) (hRoC : VkAlgNumRoAt (linPtr + 64#64) linC mR)
    (hRoUN : VkAlgNumRoAt (segPtr + offNum) uNum mR)
    (hRoUD : VkAlgNumRoAt (segPtr + offDen) uDen mR)
    (hErr : ∀ (rc : BitVec 64) (stE : VkAlgArenaState) (mE : Mem 64),
      (rc = 1#64 ∨ rc = 5#64) → rc ≠ 1#64 → stE.Wf → st.Extends stE →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr (4 * 12) ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
       VkAlgNumSlot (tmpPtr + 448#64) ⋆ F ⋆ Eq mR) mE →
      wp Γ Q X (Expr.jump doneP (Arg.var rc, ())) mE)
    (hm0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr (4 * 12) ⋆
      VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
      VkAlgNumSlot (tmpPtr + 448#64) ⋆ F ⋆ Eq mR) m0)
    (hCont : ∀ (stC : VkAlgArenaState) (tc : VkAlgNumModel) (mC : Mem 64),
      stC.Wf → st.Extends stC → VkAlgNumRoAt (tmpPtr + 448#64) tc mC →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stC ⋆ VkAlgWordSlots tmpPtr (4 * 12) ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
       VkAlgNumSlot (tmpPtr + 448#64) ⋆ F ⋆ Eq mR) mC →
      wp Γ Q X kOk mC) :
    wp Γ Q X
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm offNum)) fun p1 =>
       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p2 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.var p2.fst) (Arg.imm 32)) fun p3 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p3.fst)) fun p4 =>
       Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
         (Arg.var arenaPtr, Arg.var linPtr, Arg.var p1.fst, Arg.var p4.fst, ()) fun rcA =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rcA.fst) (Arg.imm 1)) fun cA =>
       Expr.jnz (Arg.var cA.fst) (Expr.jump doneP (Arg.var rcA.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var linPtr) (Arg.imm 64)) fun p5 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm offDen)) fun p6 =>
          Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 13)) fun p7 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p7.fst) (Arg.imm 32)) fun p8 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p8.fst)) fun p9 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
            (Arg.var arenaPtr, Arg.var p5.fst, Arg.var p6.fst, Arg.var p9.fst, ()) fun rcB =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var rcB.fst) (Arg.imm 1))
            fun cB =>
          Expr.jnz (Arg.var cB.fst) (Expr.jump doneP (Arg.var rcB.fst, ()))
            (Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun q1 =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var q1.fst) (Arg.imm 32)) fun q2 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var q2.fst)) fun q3 =>
             Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 13)) fun q4 =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var q4.fst) (Arg.imm 32)) fun q5 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var q5.fst)) fun q6 =>
             Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 14)) fun q7 =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var q7.fst) (Arg.imm 32)) fun q8 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var q8.fst)) fun q9 =>
             Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
               (Arg.var arenaPtr, Arg.var q3.fst, Arg.var q6.fst, Arg.imm 0, Arg.var q9.fst, ())
               fun rcC =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc3) (Arg.var rcC.fst) (Arg.imm 1))
               fun cC => Expr.jnz (Arg.var cC.fst) (Expr.jump doneP (Arg.var rcC.fst, ())) kOk)))
      m0 := by
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hm0Hide : VkAlgHide _ := ⟨hm0⟩; clear hm0
  fsteps_straight; rw [hI12]
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st, linA, uNum, _, hLinA, hUNum, fperm% hm0Hide.val,
    fun mF hmF => ⟨vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hRoA,
      vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hRoUN⟩, ?_⟩
  intro rcA stA mA hRcA hWfA hExtA hAOk hAErr
  fguard => hNeA hEqA
  · exact hErr rcA stA mA hRcA hNeA hWfA hExtA (fperm% (hAErr (vkAlg_bv64_rc5_of_15 hRcA hNeA)))
  obtain ⟨ta, hInTa, _, hmA⟩ := hAOk hEqA
  obtain ⟨hLinCA, _⟩ := vkAlgNumInArena_extends hWf hWfA hExtA hLinC
  obtain ⟨hUDenA, _⟩ := vkAlgNumInArena_extends hWf hWfA hExtA hUDen
  fsteps_straight; rw [hI13]
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, stA, linC, uDen, _, hLinCA, hUDenA, fperm% hmA,
    fun mF hmF => ⟨vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hRoC,
      vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hRoUD⟩, ?_⟩
  intro rcB stB mB hRcB hWfB hExtAB hBOk hBErr
  have hExtB := vkAlgArenaExtends_trans hExtA hExtAB
  fguard => hNeB hEqB
  · have sA := vkAlgNumAt_to_slot_sep
      (fperm% (hBErr (vkAlg_bv64_rc5_of_15 hRcB hNeB)) : (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mB)
    exact hErr rcB stB mB hRcB hNeB hWfB hExtB (fperm% sA)
  obtain ⟨tb, hInTb, _, hmB⟩ := hBOk hEqB
  obtain ⟨hInTaB, _⟩ := vkAlgNumInArena_extends hWfA hWfB hExtAB hInTa
  fsteps_straight; rw [hI12, hI13, hI14]
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, stB, ta, tb, _, hInTaB, hInTb, fperm% hmB,
    fun mF hmF => ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mF),
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) tb ⋆ _) mF)⟩, ?_⟩
  intro rcC stC mC hRcC hWfC hExtBC hCOk hCErr
  have hExtC := vkAlgArenaExtends_trans hExtB hExtBC
  fguard => hNeC hEqC
  · have sA := vkAlgNumAt_to_slot_sep
      (fperm% (hCErr (vkAlg_bv64_rc5_of_15 hRcC hNeC)) : (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mC)
    have sB := vkAlgNumAt_to_slot_sep (fperm% sA : (VkAlgNumAt (tmpPtr + 416#64) tb ⋆ _) mC)
    exact hErr rcC stC mC hRcC hNeC hWfC hExtC (fperm% sB)
  obtain ⟨tc, _, _, hmC⟩ := hCOk hEqC
  have hTcRo := vkAlgNumAt_to_ro (fperm% hmC : (VkAlgNumAt (tmpPtr + 448#64) tc ⋆ _) mC)
  have s1 := vkAlgNumAt_to_slot_sep (fperm% hmC : (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mC)
  have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 416#64) tb ⋆ _) mC)
  have s3 := vkAlgNumAt_to_slot_sep (fperm% s2 : (VkAlgNumAt (tmpPtr + 448#64) tc ⋆ _) mC)
  exact hCont stC tc mC hWfC hExtC hTcRo (fperm% s3)

private abbrev VkHsDiscHeap (arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
    rCntPtr sRuPtr : BitVec 64) (nCap pCap bCap rCap luF lvF : Nat)
    (st : VkAlgArenaState) (gridF : List VkAlgNumModel) (rCntV sRuV : BitVec 64)
    (F : Mem 64 → Prop) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
  VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
  VkAlgWordSlots numsPtr (4 * 1710) ⋆
  array64 (bivsPtr + 160#64)
    [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
  VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2217)) (4 * 169) ⋆
  VkAlgPoly1BufSlot (polysPtr + 704#64) (numsPtr + 85984#64) 33 ⋆
  VkAlgWordSlots polysPtr (4 * 22) ⋆
  VkAlgWordSlots bivsPtr (4 * 2) ⋆
  VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 6)) 4 ⋆
  VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
  cell64 rCntPtr rCntV ⋆ cell64 sRuPtr sRuV ⋆ F ⋆ Eq mR

private abbrev vkHsDiscBody (arenaPtr segPtr scrPtr bivsPtr pRes rCntPtr sRuPtr : BitVec 64)
    (doneRu : Cont [i64]) (jDone : Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (OpCode.add i64) (Arg.var scrPtr) (Arg.imm 32)) fun d0 =>
  Expr.load i64 (Arg.var d0.fst) fun ldB =>
  Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 6)) fun d1 =>
  Expr.let_ (op2 (OpCode.mul i64) (Arg.var d1.fst) (Arg.imm 32)) fun d2 =>
  Expr.let_ (op2 (OpCode.add i64) (Arg.var ldB) (Arg.var d2.fst)) fun pDfv =>
  Expr.load i64 (Arg.var scrPtr) fun ldN =>
  Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 2217)) fun d3 =>
  Expr.let_ (op2 (OpCode.mul i64) (Arg.var d3.fst) (Arg.imm 32)) fun d4 =>
  Expr.let_ (op2 (OpCode.add i64) (Arg.var ldN) (Arg.var d4.fst)) fun pBuf =>
  Expr.store (t := i64) (Arg.var pBuf.fst) (Arg.var pDfv.fst)
    (Expr.let_ (op2 (OpCode.add i64) (Arg.var pDfv.fst) (Arg.imm 8)) fun d5 =>
     Expr.store (t := i64) (Arg.imm 0) (Arg.var d5.fst)
       (Expr.let_ (op2 (OpCode.add i64) (Arg.var pDfv.fst) (Arg.imm 16)) fun d6 =>
        Expr.store (t := i64) (Arg.imm 0) (Arg.var d6.fst)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var pDfv.fst) (Arg.imm 24)) fun d7 =>
           Expr.store (t := i64) (Arg.imm 13) (Arg.var d7.fst)
             (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly2_deriv_uv"
                (Arg.var arenaPtr, Arg.var (bivsPtr + 160#64), Arg.imm 1, Arg.var pDfv.fst, ())
                fun r1 =>
              Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var r1.fst) (Arg.imm 1)) fun k1 =>
              Expr.jnz (Arg.var k1.fst) (Expr.jump doneRu (Arg.var r1.fst, ()))
                (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                   "brep_vkalg_poly2_resultant_v"
                   (Arg.var arenaPtr, Arg.var (bivsPtr + 160#64), Arg.var pDfv.fst,
                    Arg.var pRes, Arg.var scrPtr, ()) fun r2 =>
                 Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var r2.fst) (Arg.imm 1))
                   fun k2 =>
                 Expr.jnz (Arg.var k2.fst) (Expr.jump doneRu (Arg.var r2.fst, ()))
                   (Expr.let_ (op2 (OpCode.add i64) (Arg.var pRes) (Arg.imm 8)) fun dLen =>
                    Expr.load i64 (Arg.var dLen.fst) fun ldDLen =>
                    Expr.let_ (op2 (OpCode.cmp .eq i64 .bool rfl) (Arg.var ldDLen) (Arg.imm 0))
                      fun k3 =>
                    Expr.jnz (Arg.var k3.fst) (Expr.jump doneRu (Arg.imm 1, ()))
                      (Expr.store (t := i64) (Arg.imm 0) (Arg.var rCntPtr)
                         (Expr.let_ (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 32)) fun dU0 =>
                          Expr.let_ (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 96)) fun dU1 =>
                          Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                            "brep_vkalg_poly1_sturm_count"
                            (Arg.var arenaPtr, Arg.var pRes, Arg.var dU0.fst, Arg.var dU1.fst,
                             Arg.var rCntPtr, Arg.var scrPtr, ()) fun r3 =>
                          Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl)
                            (Arg.var r3.fst) (Arg.imm 1)) fun k4 =>
                          Expr.jnz (Arg.var k4.fst) (Expr.jump doneRu (Arg.var r3.fst, ()))
                            (Expr.store (t := i64) (Arg.imm 0) (Arg.var sRuPtr)
                               (Expr.let_ (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 96))
                                  fun dU1b =>
                                Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                  "brep_vkalg_poly1_eval_rat_sgn"
                                  (Arg.var arenaPtr, Arg.var pRes, Arg.var dU1b.fst,
                                   Arg.var sRuPtr, ()) fun r4 =>
                                Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl)
                                  (Arg.var r4.fst) (Arg.imm 1)) fun k5 =>
                                Expr.jnz (Arg.var k5.fst) (Expr.jump doneRu (Arg.var r4.fst, ()))
                                  (Expr.group (sig := [[]]) (fun _ =>
                                     Blocks.cons (fun _ =>
                                       Expr.load i64 (Arg.var rCntPtr) fun ldDC =>
                                       Expr.let_ (op2 (OpCode.cmp .ugt i64 .bool rfl)
                                         (Arg.var ldDC) (Arg.imm 0)) fun k6 =>
                                       Expr.jnz (Arg.var k6.fst)
                                         (Expr.jump doneRu (Arg.imm 1, ()))
                                         (Expr.jump jDone (Arg.var r4.fst, ()))) Blocks.nil)
                                     fun JsS =>
                                     Expr.load i64 (Arg.var sRuPtr) fun ldDS =>
                                     Expr.let_ (op2 (OpCode.cmp .eq i64 .bool rfl)
                                       (Arg.var ldDS) (Arg.imm 0)) fun k7 =>
                                     Expr.jnz (Arg.var k7.fst)
                                       (Expr.load i64 (Arg.var rCntPtr) fun ldDC2 =>
                                        Expr.let_ (op2 (OpCode.cmp .ugt i64 .bool rfl)
                                          (Arg.var ldDC2) (Arg.imm 0)) fun k8 =>
                                        Expr.jnz (Arg.var k8.fst)
                                          (Expr.load i64 (Arg.var rCntPtr) fun ldDC3 =>
                                           Expr.let_ (op2 (OpCode.sub i64)
                                             (Arg.var ldDC3) (Arg.imm 1)) fun dSub =>
                                           Expr.store (t := i64) (Arg.var dSub.fst)
                                             (Arg.var rCntPtr) (Expr.jump JsS.fst ()))
                                          (Expr.jump JsS.fst ()))
                                       (Expr.jump JsS.fst ()))))))))))))

private theorem vk_hs_disc_check_wp {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hDerivUv : Γ.Has "brep_vkalg_poly2_deriv_uv" brepVkAlgPoly2DerivUvSpec)
    (hResV : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec)
    {arenaPtr limbsPtr tmpPtr segPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
      rCntPtr sRuPtr rCntV sRuV : BitVec 64}
    {nCap pCap bCap rCap lu lv su luF lvF : Nat}
    {st st8 : VkAlgArenaState} {grid gridF : List VkAlgNumModel} {u0 u1 : VkAlgRatModel}
    {F : Mem 64 → Prop} {mR m8 : Mem 64} {Q3 : Post [i64]} {X3 : XPost}
    {doneRu : Cont [i64]} {jDone : Cont [i64]}
    (hN1 : 3584 ≤ nCap) (hN2 : nCap ≤ vkAlgMaxCount)
    (hP1 : 32 ≤ pCap) (hP2 : pCap ≤ vkAlgMaxCount)
    (hB1 : 8 ≤ bCap) (hB2 : bCap ≤ vkAlgMaxCount)
    (hR1 : 16 ≤ rCap) (hR2 : rCap ≤ vkAlgMaxCount)
    (hWf : st.Wf) (hWf8 : st8.Wf) (hExt08 : st.Extends st8)
    (hLuF : luF ≤ 13) (hSuF : 13 ≤ vkAlgMaxBivLen) (hLvF : lvF ≤ vkAlgMaxBivLen)
    (hGFLen : gridF.length = lvF * 13)
    (hGFIn8 : VkAlgPoly2GridInArena st8 luF lvF 13 gridF)
    (hU0N : VkAlgNumInArena st u0.num) (hU0D : VkAlgNumInArena st u0.den)
    (hU1N : VkAlgNumInArena st u1.num) (hU1D : VkAlgNumInArena st u1.den)
    (hSegRoR : VkAlgCurveSegRoAt segPtr lu lv su grid u0 u1 mR)
    (hm8 : VkHsDiscHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
      rCntPtr sRuPtr nCap pCap bCap rCap luF lvF st8 gridF rCntV sRuV F mR m8)
    (hExit : ∀ (rcE : BitVec 64) (stE : VkAlgArenaState) (mE : Mem 64) (rCE sRE : BitVec 64),
      vkAlgStatusOk rcE → stE.Wf → st.Extends stE →
      VkHsDiscHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        rCntPtr sRuPtr nCap pCap bCap rCap luF lvF stE gridF rCE sRE F mR mE →
      wp Γ Q3 X3 (Expr.jump doneRu (Arg.var rcE, ())) mE)
    (hCont : ∀ (rcD : BitVec 64) (stD : VkAlgArenaState) (mD : Mem 64) (rCD sRD : BitVec 64),
      stD.Wf → st8.Extends stD →
      VkHsDiscHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        rCntPtr sRuPtr nCap pCap bCap rCap luF lvF stD gridF rCD sRD F mR mD →
      wp Γ Q3 X3 (Expr.jump jDone (Arg.var rcD, ())) mD) :
    wp Γ Q3 X3
      (vkHsDiscBody arenaPtr segPtr scrPtr bivsPtr (polysPtr + 704#64) rCntPtr sRuPtr doneRu jDone)
      m8 := by
  have hB6 := vkAlg_bv64_idx32_k (k := 6#64) (c := 192#64)
  have hN2217 := vkAlg_bv64_idx32_k (k := 2217#64) (c := 70944#64)
  have hScrRo := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm8)
  obtain ⟨od0, od1, od2, od3, hmD0⟩ := vkAlgPoly2BufSlot_init4_steps (hdrPtr := bivsPtr + 192#64)
    (bufPtr := numsPtr + 70944#64) (su := 13) (by decide)
    (fperm% hm8 : (VkAlgWordSlots (bivsPtr + 192#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 70944#64) (4 * (vkAlgMaxBivLen * 13)) ⋆ _) m8)
  have hmD0_12 := vkAlg_prefix16_open12 (fperm% hmD0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)
  have hmD0Hide : VkAlgHide _ := ⟨hmD0_12⟩; clear hmD0 hmD0_12
  fsteps_straight; apply vkAlg_wp_load64 hScrRo.2.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hB6, hN2217]; apply vkAlg_wp_store64 od0
  fsteps_straight; apply vkAlg_wp_store64_imm od1
  fsteps_straight; apply vkAlg_wp_store64_imm od2
  fsteps_straight; apply vkAlg_wp_store64_imm od3; fsteps_straight
  apply wp_call_of_spec; apply hDerivUv; dsimp only [vals, Arg.val, brepVkAlgPoly2DerivUvSpec]
  by_cases hNullD : arenaPtr = 0#64 ∨ bivsPtr + 160#64 = 0#64 ∨ bivsPtr + 192#64 = 0#64
  · refine Or.inl ⟨hNullD, ?_⟩
    fguard
    exact hExit 3#64 st8 _ rCntV sRuV vkAlg_statusOk_3 hWf8 hExt08
      (fperm% (vkAlgPoly2BufSlot_to_words (fperm%
        (vkAlg_prefix16_close12 (fperm% hmD0Hide.val)) :
          (VkAlgPoly2BufSlot (bivsPtr + 192#64) _ _ ⋆ _) _)))
  refine Or.inr ⟨fun h => hNullD (Or.inl h), fun h => hNullD (Or.inr (Or.inl h)),
    fun h => hNullD (Or.inr (Or.inr h)),
    limbsPtr, tmpPtr, numsPtr + 70944#64, st8, luF, lvF, 13, 13, gridF, _,
    hGFIn8, fperm% hmD0Hide.val,
    fun mF hmF => vk_poly2Buf_parts_to_ro hLuF hSuF hLvF hGFLen (fperm% hmF), ?_⟩
  intro rc1 st1 m1 hRc1 hWf1 hExt81 h1Ok h1Err
  have hExt01 := vkAlgArenaExtends_trans hExt08 hExt81
  fguard => hNe1 hEq1
  · exact hExit rc1 st1 m1 rCntV sRuV hRc1 hWf1 hExt01
      (fperm% (vkAlgPoly2BufSlot_to_words (fperm%
        (vkAlg_prefix16_close12 (fperm% (h1Err hNe1))) :
          (VkAlgPoly2BufSlot (bivsPtr + 192#64) _ _ ⋆ _) m1)))
  obtain ⟨luD, lvD, hm1⟩ := h1Ok hEq1
  have hm1_16 := vkAlg_prefix16_close12 (fperm% hm1)
  obtain ⟨hLuD, hSuD, hLvD, gridD, hGDLen, hGDIn, hm1Do⟩ := vk_poly2BufAt_open
    (fperm% hm1_16 :
      (VkAlgPoly2BufAt (bivsPtr + 192#64) (numsPtr + 70944#64) 13 st1 luD lvD ⋆ _) m1)
  have hm1Res := vk_cert_res_carve
    (fperm% hm1Do : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ _) m1)
  have hm1Hide : VkAlgHide _ := ⟨hm1Res⟩; clear hm1 hm1_16 hm1Do hm1Res
  have hGFIn1 := vkAlgPoly2GridInArena_extends hWf8 hWf1 hExt81 hGFIn8
  fsteps_straight
  apply wp_call_of_spec; apply hResV; dsimp only [vals, Arg.val, brepVkAlgPoly2ResultantVSpec]
  by_cases hNullR : arenaPtr = 0#64 ∨ bivsPtr + 160#64 = 0#64 ∨ bivsPtr + 192#64 = 0#64 ∨
      polysPtr + 704#64 = 0#64 ∨ scrPtr = 0#64
  · refine Or.inl ⟨hNullR, ?_⟩
    fguard
    exact hExit 3#64 st1 m1 rCntV sRuV vkAlg_statusOk_3 hWf1 hExt01
      (fperm% (vk_poly2Buf_parts_to_words hLvD hGDLen (fperm%
        (vk_cert_res_uncarve (fperm% hm1Hide.val)))))
  refine Or.inr ⟨fun h => hNullR (Or.inl h), fun h => hNullR (Or.inr (Or.inl h)),
    fun h => hNullR (Or.inr (Or.inr (Or.inl h))),
    fun h => hNullR (Or.inr (Or.inr (Or.inr (Or.inl h)))),
    fun h => hNullR (Or.inr (Or.inr (Or.inr (Or.inr h)))),
    limbsPtr, tmpPtr, numsPtr + 85984#64, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, 33, luF, lvF, 13, luD, lvD, 13, st1, gridF, gridD, _,
    hGFIn1, hGDIn, fperm% hm1Hide.val,
    fun mF hmF => ⟨vk_poly2Buf_parts_to_ro hLuF hSuF hLvF hGFLen (fperm% hmF),
      vk_poly2Buf_parts_to_ro hLuD hSuD hLvD hGDLen (fperm% hmF),
      vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF)⟩, ?_⟩
  intro rc2 st2 m2 hRc2 hWf2 hExt12 h2Ok h2Err
  have hExt82 := vkAlgArenaExtends_trans hExt81 hExt12
  have hExt02 := vkAlgArenaExtends_trans hExt01 hExt12
  fguard => hNe2 hEq2
  · exact hExit rc2 st2 m2 rCntV sRuV hRc2 hWf2 hExt02
      (fperm% (vk_poly2Buf_parts_to_words hLvD hGDLen (fperm%
        (vk_cert_res_uncarve (fperm% (h2Err hNe2))))))
  obtain ⟨dCs, hm2⟩ := h2Ok hEq2
  have hm2U := vk_poly2Buf_parts_to_words hLvD hGDLen (fperm% (vk_cert_res_uncarve (fperm% hm2)))
  obtain ⟨hDLen, hDCap, hDIn, _, dPad, hm2Do⟩ := vk_poly1BufAt_open
    (fperm% hm2U : (VkAlgPoly1BufAt (polysPtr + 704#64) (numsPtr + 85984#64) 33 st2 dCs ⋆ _) m2)
  rcases vk_poly1Buf_parts_to_ro hDLen hDCap (fperm% hm2Do) with ⟨_, _, _, _, _, hLdDLen, _, _, _⟩
  have hm2Hide : VkAlgHide _ := ⟨hm2Do⟩; clear hm2 hm2U hm2Do
  fsteps_straight; apply vkAlg_wp_load64 hLdDLen; fguard => _ _
  · exact hExit 1#64 st2 m2 rCntV sRuV vkAlg_statusOk_1 hWf2 hExt02
      (fperm% (vk_poly1Buf_parts_to_slot hDLen hDCap (fperm% hm2Hide.val)))
  obtain ⟨okC0, hmC0⟩ := store_cell64 0#64 (fperm% hm2Hide.val : (cell64 rCntPtr rCntV ⋆ _) m2)
  have hmCSt := vk_cert_sturm_carve
    (fperm% hmC0 : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ _) _)
  have hmC12 := vkAlg_prefix16_open12 (fperm% hmCSt : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)
  have hmCHide : VkAlgHide _ := ⟨hmC12⟩; clear hmC0 hmCSt hmC12 hm2Hide
  fsteps_straight; apply vkAlg_wp_store64_imm okC0; fsteps_straight
  apply wp_call_of_spec; apply hSturm; dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
  by_cases hNullS : arenaPtr = 0#64 ∨ polysPtr + 704#64 = 0#64 ∨ rCntPtr = 0#64 ∨ scrPtr = 0#64
  · refine Or.inl ⟨hNullS, ?_⟩
    fguard
    exact hExit 3#64 st2 _ 0#64 sRuV vkAlg_statusOk_3 hWf2 hExt02
      (fperm% (vk_poly1Buf_parts_to_slot hDLen hDCap
        (fperm% (vk_cert_sturm_uncarve (fperm% (vkAlg_prefix16_close12 (fperm% hmCHide.val)))))))
  obtain ⟨hU0N2, _⟩ := vkAlgNumInArena_extends hWf hWf2 hExt02 hU0N
  obtain ⟨hU0D2, _⟩ := vkAlgNumInArena_extends hWf hWf2 hExt02 hU0D
  obtain ⟨hU1N2, _⟩ := vkAlgNumInArena_extends hWf hWf2 hExt02 hU1N
  obtain ⟨hU1D2, _⟩ := vkAlgNumInArena_extends hWf hWf2 hExt02 hU1D
  refine Or.inr ⟨fun h => hNullS (Or.inl h), fun h => hNullS (Or.inr (Or.inl h)),
    fun h => hNullS (Or.inr (Or.inr (Or.inl h))), fun h => hNullS (Or.inr (Or.inr (Or.inr h))),
    limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    st2, ⟨dCs, 33, dPad.toNat⟩, 0#64, _, hDIn, fperm% hmCHide.val,
    fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hDLen hDCap (fperm% hmF),
      vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF),
      fun _ _ => ⟨u0, u1, hU0N2, hU0D2, hU1N2, hU1D2,
        (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.1,
        (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.2⟩⟩, ?_⟩
  intro rc3 dCntV st3 m3 hRc3 hWf3 hExt23 h3Ok h3Err
  have hExt83 := vkAlgArenaExtends_trans hExt82 hExt23
  have hExt03 := vkAlgArenaExtends_trans hExt02 hExt23
  fguard => hNe3 hEq3
  · exact hExit rc3 st3 m3 0#64 sRuV hRc3 hWf3 hExt03
      (fperm% (vk_poly1Buf_parts_to_slot hDLen hDCap
        (fperm% (vk_cert_sturm_uncarve (fperm% (vkAlg_prefix16_close12 (fperm% (h3Err hNe3))))))))
  obtain ⟨_, hm3⟩ := h3Ok hEq3
  have hm3U := vk_cert_sturm_uncarve (fperm% hm3)
  obtain ⟨okS0, hmS0⟩ := store_cell64 0#64 (fperm% hm3U : (cell64 sRuPtr sRuV ⋆ _) m3)
  have hmSHide : VkAlgHide _ := ⟨hmS0⟩; clear hm3 hm3U hmS0
  fsteps_straight; apply vkAlg_wp_store64_imm okS0; fsteps_straight
  apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
  by_cases hNullE :
      arenaPtr = 0#64 ∨ polysPtr + 704#64 = 0#64 ∨ segPtr + 96#64 = 0#64 ∨ sRuPtr = 0#64
  · refine Or.inl ⟨hNullE, ?_⟩
    fguard
    exact hExit 3#64 st3 _ (BitVec.ofNat 64 dCntV) 0#64 vkAlg_statusOk_3 hWf3 hExt03
      (fperm% (vk_poly1Buf_parts_to_slot hDLen hDCap
        (fperm% (vkAlg_prefix16_close12 (fperm% hmSHide.val)))))
  obtain ⟨hDIn3, _⟩ := vkAlgListNumInArena_extends hWf2 hWf3 hExt23 hDIn
  obtain ⟨hU1N3, _⟩ := vkAlgNumInArena_extends hWf hWf3 hExt03 hU1N
  obtain ⟨hU1D3, _⟩ := vkAlgNumInArena_extends hWf hWf3 hExt03 hU1D
  refine Or.inr ⟨fun h => hNullE (Or.inl h), fun h => hNullE (Or.inr (Or.inl h)),
    fun h => hNullE (Or.inr (Or.inr (Or.inl h))), fun h => hNullE (Or.inr (Or.inr (Or.inr h))),
    limbsPtr, tmpPtr, st3, ⟨dCs, 33, dPad.toNat⟩, u1, 0#64, _, hDIn3, hU1N3, hU1D3,
    fperm% hmSHide.val,
    fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hDLen hDCap (fperm% hmF),
      (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.2⟩, ?_⟩
  intro rc4 st4 m4 hRc4 hWf4 hExt34 h4Ok h4Err
  have hExt84 := vkAlgArenaExtends_trans hExt83 hExt34
  have hExt04 := vkAlgArenaExtends_trans hExt03 hExt34
  fguard => hNe4 hEq4
  · exact hExit rc4 st4 m4 (BitVec.ofNat 64 dCntV) 0#64 (vkAlg_statusOk_of_1356 hRc4) hWf4 hExt04
      (fperm% (vk_poly1Buf_parts_to_slot hDLen hDCap
        (fperm% (vkAlg_prefix16_close12 (fperm% (h4Err hNe4))))))
  obtain ⟨_, _, hm4⟩ := h4Ok hEq4
  have hm4Slot := vk_poly1Buf_parts_to_slot hDLen hDCap
    (fperm% (vkAlg_prefix16_close12 (fperm% hm4)))
  have hLdDS := loadVal_cell64 (fperm% hm4Slot : (cell64 sRuPtr _ ⋆ _) m4)
  have hLdDC := loadVal_cell64 (fperm% hm4Slot : (cell64 rCntPtr (BitVec.ofNat 64 dCntV) ⋆ _) m4)
  have hm4Hide : VkAlgHide _ := ⟨hm4Slot⟩; clear hm4 hm4Slot
  fsteps_straight
  apply wp_join_group (ts := []) (P := fun () mS =>
    ∃ rCD sRD : BitVec 64,
      VkHsDiscHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        rCntPtr sRuPtr nCap pCap bCap rCap luF lvF st4 gridF rCD sRD F mR mS)
  · rintro _JsS ⟨⟩ mS ⟨rCD, sRD, hmS⟩
    have hLdDCJ := loadVal_cell64 (fperm% hmS : (cell64 rCntPtr rCD ⋆ _) mS)
    fsteps_straight; apply vkAlg_wp_load64 hLdDCJ; fguard => _ _
    · exact hExit 1#64 st4 mS rCD sRD vkAlg_statusOk_1 hWf4 hExt04 hmS
    · exact hCont rc4 st4 mS rCD sRD hWf4 hExt84 hmS
  intro JsS hJsS
  fsteps_straight; apply vkAlg_wp_load64 hLdDS; fguard => _ _
  · fsteps_straight; apply vkAlg_wp_load64 hLdDC; fguard => _ _
    · fsteps_straight; apply vkAlg_wp_load64 hLdDC; fsteps_straight
      obtain ⟨okCm, hmCm⟩ := store_cell64 (BitVec.ofNat 64 dCntV - 1#64)
        (fperm% hm4Hide.val : (cell64 rCntPtr (BitVec.ofNat 64 dCntV) ⋆ _) m4)
      apply vkAlg_wp_store64 okCm; fsteps_straight
      exact hJsS () _ ⟨BitVec.ofNat 64 dCntV - 1#64, _, fperm% hmCm⟩
    · fsteps_straight; exact hJsS () m4 ⟨BitVec.ofNat 64 dCntV, _, fperm% hm4Hide.val⟩
  · fsteps_straight; exact hJsS () m4 ⟨BitVec.ofNat 64 dCntV, _, fperm% hm4Hide.val⟩

private theorem vk_hs_res_tail_wp {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hDerivUv : Γ.Has "brep_vkalg_poly2_deriv_uv" brepVkAlgPoly2DerivUvSpec)
    (hResV : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec)
    (hFib : Γ.Has "brep_vkalg_cert_curve_fibers" brepVkAlgCertCurveFibersSpec)
    {arenaPtr limbsPtr tmpPtr segPtr linPtr certOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
      uCmpPtr sLcPtr pCntPtr : BitVec 64}
    {nCap pCap bCap rCap lu lv su luF lvF lu2 su2 : Nat}
    {st st5 : VkAlgArenaState} {grid gridF g2 : List VkAlgNumModel}
    {u0 u1 : VkAlgRatModel} {lin : VkAlgLinHalfModel} {uCmpV sLcV pCntBv : BitVec 64}
    {mR mLp : Mem 64} {Q3 : Post [i64]} {X3 : XPost} {doneP : Cont [i64]}
    {hc1 hc2 hc3 hc4 hc5 hc6 hc7 : _}
    (hN1 : 3584 ≤ nCap) (hN2 : nCap ≤ vkAlgMaxCount)
    (hP1 : 32 ≤ pCap) (hP2 : pCap ≤ vkAlgMaxCount)
    (hB1 : 8 ≤ bCap) (hB2 : bCap ≤ vkAlgMaxCount)
    (hR1 : 16 ≤ rCap) (hR2 : rCap ≤ vkAlgMaxCount)
    (hWf : st.Wf) (hWf5 : st5.Wf) (hExt05 : st.Extends st5)
    (hLuF : luF ≤ 13) (hSuF : 13 ≤ vkAlgMaxBivLen) (hLvF : lvF ≤ vkAlgMaxBivLen)
    (hGFLen : gridF.length = lvF * 13) (hGFIn5 : VkAlgPoly2GridInArena st5 luF lvF 13 gridF)
    (hLu2 : lu2 ≤ su2) (hSu2 : su2 ≤ 2) (hG2Len : g2.length = 2 * su2)
    (hG2In : VkAlgPoly2GridInArena st5 lu2 2 su2 g2)
    (hU0N : VkAlgNumInArena st u0.num) (hU0D : VkAlgNumInArena st u0.den)
    (hU0DPos : 0 < u0.den.len) (hU0DNeg : u0.den.neg = 0)
    (hU1N : VkAlgNumInArena st u1.num) (hU1D : VkAlgNumInArena st u1.den)
    (hU1DPos : 0 < u1.den.len) (hU1DNeg : u1.den.neg = 0)
    (hLinA : VkAlgNumInArena st lin.a) (hLinB : VkAlgNumInArena st lin.b)
    (hLinC : VkAlgNumInArena st lin.c) (hLinBPos : 0 < lin.b.len)
    (hSegRoR : VkAlgCurveSegRoAt segPtr lu lv su grid u0 u1 mR)
    (hLinRoR : VkAlgLinHalfRoAt linPtr lin mR)
    (hExit : ∀ (rc : BitVec 64) (cv : Nat) (stE : VkAlgArenaState) (mE : Mem 64)
      (vU vS vP : BitVec 64),
      vkAlgStatusOk rc → cv ≤ 1 → stE.Wf → st.Extends stE →
      (VkHsFsfHeap arenaPtr limbsPtr tmpPtr certOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        nCap pCap bCap rCap luF lvF cv stE gridF mR ⋆
       cell64 uCmpPtr vU ⋆ cell64 sLcPtr vS ⋆ cell64 pCntPtr vP) mE →
      wp Γ Q3 X3 (Expr.jump doneP (Arg.var rc, ())) mE)
    (hmLp : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 16 ⋆ cell64 certOutPtr 0#64 ⋆
      VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
      VkAlgWordSlots numsPtr (4 * 1710) ⋆
      array64 (bivsPtr + 160#64)
        [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
      VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
      VkAlgWordSlots (numsPtr + 65536#64 + BitVec.ofNat 64 (32 * (lvF * 13)))
        (4 * ((vkAlgMaxBivLen - lvF) * 13)) ⋆
      array64 (bivsPtr + 192#64)
        [numsPtr + 70944#64, BitVec.ofNat 64 lu2, 2#64, BitVec.ofNat 64 su2] ⋆
      VkAlgNumArrayAt (numsPtr + 70944#64) g2 ⋆
      VkAlgWordSlots (numsPtr + 70944#64 + BitVec.ofNat 64 (32 * (2 * su2)))
        (4 * (169 - 2 * su2)) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
      VkAlgPoly1BufSlot (polysPtr + 704#64) (numsPtr + 85984#64) 33 ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
      VkAlgWordSlots polysPtr (4 * 22) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
      VkAlgWordSlots bivsPtr (4 * 2) ⋆
      VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆
      cell64 uCmpPtr uCmpV ⋆ cell64 sLcPtr sLcV ⋆ cell64 pCntPtr pCntBv ⋆ Eq mR) mLp) :
    wp Γ Q3 X3
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var scrPtr) (Arg.imm 16)) fun p0 =>
       Expr.load i64 (Arg.var p0.fst) fun ldP =>
       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 22)) fun p1 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.var p1.fst) (Arg.imm 32)) fun p2 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var ldP) (Arg.var p2.fst)) fun pRes =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly2_resultant_v"
         (Arg.var arenaPtr, Arg.var (bivsPtr + 160#64), Arg.var (bivsPtr + 192#64),
          Arg.var pRes.fst, Arg.var scrPtr, ()) fun rc6 =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc6.fst) (Arg.imm 1)) fun c1 =>
       Expr.jnz (Arg.var c1.fst) (Expr.jump doneP (Arg.var rc6.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var pRes.fst) (Arg.imm 8)) fun pLen =>
          Expr.load i64 (Arg.var pLen.fst) fun ldLen =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc2) (Arg.var ldLen) (Arg.imm 0))
            fun c2 =>
          Expr.jnz (Arg.var c2.fst) (Expr.jump doneP (Arg.imm 1, ()))
            (Expr.stackalloc (ts := [i64]) 8 8 (fun rCntPtr doneR =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var rCntPtr)
                (Expr.let_ (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 32)) fun pU0 =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 96)) fun pU1 =>
                 Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                   "brep_vkalg_poly1_sturm_count"
                   (Arg.var arenaPtr, Arg.var pRes.fst, Arg.var pU0.fst, Arg.var pU1.fst,
                    Arg.var rCntPtr, Arg.var scrPtr, ()) fun rc7 =>
                 Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc3) (Arg.var rc7.fst) (Arg.imm 1))
                   fun c3 =>
                 Expr.jnz (Arg.var c3.fst) (Expr.jump doneR (Arg.var rc7.fst, ()))
                   (Expr.stackalloc (ts := [i64]) 8 8 (fun sRuPtr doneRu =>
                     Expr.store (t := i64) (Arg.imm 0) (Arg.var sRuPtr)
                       (Expr.let_ (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 96)) fun pU1b =>
                        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                          "brep_vkalg_poly1_eval_rat_sgn"
                          (Arg.var arenaPtr, Arg.var pRes.fst, Arg.var pU1b.fst,
                           Arg.var sRuPtr, ()) fun rc8 =>
                        Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc4)
                          (Arg.var rc8.fst) (Arg.imm 1)) fun c4 =>
                        Expr.jnz (Arg.var c4.fst) (Expr.jump doneRu (Arg.var rc8.fst, ()))
                          (Expr.group (sig := [[]]) (fun _ =>
                            Blocks.cons (fun _ =>
                              Expr.load i64 (Arg.var rCntPtr) fun ldC =>
                              Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc5)
                                (Arg.var ldC) (Arg.imm 0)) fun c5 =>
                              Expr.jnz (Arg.var c5.fst) (Expr.jump doneRu (Arg.imm 1, ()))
                                (Expr.group (sig := [[i64]]) (fun _ =>
                                   Blocks.cons (fun _ =>
                                     Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                       "brep_vkalg_cert_curve_fibers"
                                       (Arg.var arenaPtr, Arg.var (bivsPtr + 160#64),
                                        Arg.var segPtr, Arg.var linPtr, Arg.var certOutPtr,
                                        Arg.var scrPtr, ()) fun rF =>
                                       Expr.jump doneRu (Arg.var rF.fst, ())) Blocks.nil)
                                   fun JsD =>
                                   Expr.let_ (op2 (OpCode.add i64)
                                     (Arg.var (bivsPtr + 160#64)) (Arg.imm 16)) fun pFLv =>
                                   Expr.load i64 (Arg.var pFLv.fst) fun ldFLv =>
                                   Expr.let_ (op2 (OpCode.cmp CmpOp.uge i64 Ty.bool rfl)
                                     (Arg.var ldFLv) (Arg.imm 3)) fun cD =>
                                   Expr.jnz (Arg.var cD.fst)
                                     (vkHsDiscBody arenaPtr segPtr scrPtr bivsPtr pRes.fst
                                        rCntPtr sRuPtr doneRu JsD.fst)
                                     (Expr.jump JsD.fst (Arg.var rc8.fst, ())))) Blocks.nil)
                            fun Js =>
                            Expr.load i64 (Arg.var sRuPtr) fun ldS =>
                            Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc6)
                              (Arg.var ldS) (Arg.imm 0)) fun c6 =>
                            Expr.jnz (Arg.var c6.fst)
                              (Expr.load i64 (Arg.var rCntPtr) fun ldC2 =>
                               Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc7)
                                 (Arg.var ldC2) (Arg.imm 0)) fun c7 =>
                               Expr.jnz (Arg.var c7.fst)
                                 (Expr.load i64 (Arg.var rCntPtr) fun ldC3 =>
                                  Expr.let_ (op2 (OpCode.sub i64) (Arg.var ldC3) (Arg.imm 1))
                                    fun pSub =>
                                  Expr.store (Arg.var pSub.fst) (Arg.var rCntPtr)
                                    (Expr.jump Js.fst ()))
                                 (Expr.jump Js.fst ()))
                              (Expr.jump Js.fst ()))))
                     fun p => Expr.jump doneR (Arg.var p.fst, ()))))
              fun p => Expr.jump doneP (Arg.var p.fst, ())))) mLp := by
  have hP22 := vkAlg_bv64_idx32_k (k := 22#64) (c := 704#64)
  have hScrRoLp := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmLp)
  have hmLpRes := vk_cert_res_carve
    (fperm% hmLp : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ _) mLp)
  have hmLpHide : VkAlgHide _ := ⟨hmLpRes⟩; clear hmLp hmLpRes
  fsteps_straight; apply vkAlg_wp_load64 hScrRoLp.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hP22]
  apply wp_call_of_spec; apply hResV; dsimp only [vals, Arg.val, brepVkAlgPoly2ResultantVSpec]
  by_cases hNullR : arenaPtr = 0#64 ∨ bivsPtr + 160#64 = 0#64 ∨ bivsPtr + 192#64 = 0#64 ∨
      polysPtr + 704#64 = 0#64 ∨ scrPtr = 0#64
  · refine Or.inl ⟨hNullR, ?_⟩
    fguard
    have hU := vk_cert_res_uncarve (fperm% hmLpHide.val)
    have hW := vk_cert_linp_to_words hSu2 hG2Len (fperm% hU)
    have hP := vkAlgPoly1BufSlot_to_words
      (fperm% hW : (VkAlgPoly1BufSlot (polysPtr + 704#64) _ _ ⋆ _) mLp)
    exact hExit 3#64 0 st5 mLp _ _ _ vkAlg_statusOk_3 (Nat.zero_le 1) hWf5 hExt05
      (by unfold VkHsFsfHeap; exact fperm% hP)
  refine Or.inr ⟨fun h => hNullR (Or.inl h), fun h => hNullR (Or.inr (Or.inl h)),
    fun h => hNullR (Or.inr (Or.inr (Or.inl h))),
    fun h => hNullR (Or.inr (Or.inr (Or.inr (Or.inl h)))),
    fun h => hNullR (Or.inr (Or.inr (Or.inr (Or.inr h)))),
    limbsPtr, tmpPtr, numsPtr + 85984#64, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, 33, luF, lvF, 13, lu2, 2, su2, st5, gridF, g2, _,
    hGFIn5, hG2In, fperm% hmLpHide.val,
    fun mF hmF => ⟨vk_poly2Buf_parts_to_ro hLuF hSuF hLvF hGFLen (fperm% hmF),
      vk_poly2Buf_parts_to_ro hLu2 (by unfold vkAlgMaxBivLen; omega) (by decide) hG2Len
        (fperm% hmF),
      vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF)⟩, ?_⟩
  intro rc6 st6 m6 hRc6 hWf6 hExt6 h6Ok h6Err
  have hExt06 := vkAlgArenaExtends_trans hExt05 hExt6
  fguard => hNe6 hEq6
  · have hU := vk_cert_res_uncarve (fperm% (h6Err hNe6))
    have hW := vk_cert_linp_to_words hSu2 hG2Len (fperm% hU)
    have hP := vkAlgPoly1BufSlot_to_words
      (fperm% hW : (VkAlgPoly1BufSlot (polysPtr + 704#64) _ _ ⋆ _) m6)
    exact hExit rc6 0 st6 m6 _ _ _ hRc6 (Nat.zero_le 1) hWf6 hExt06
      (by unfold VkHsFsfHeap; exact fperm% hP)
  obtain ⟨rCs, hm6⟩ := h6Ok hEq6
  have hm6U := vk_cert_res_uncarve (fperm% hm6)
  have hm6W := vk_cert_linp_to_words hSu2 hG2Len (fperm% hm6U)
  obtain ⟨hRLen, hRCap, hRIn, _, rPad, hm6Ro⟩ := vk_poly1BufAt_open
    (fperm% hm6W : (VkAlgPoly1BufAt (polysPtr + 704#64) (numsPtr + 85984#64) 33 st6 rCs ⋆ _) m6)
  rcases vk_poly1Buf_parts_to_ro hRLen hRCap (fperm% hm6Ro) with
    ⟨_, _, _, _, _, hLdRLen, _, _, _⟩
  have hm6Hide : VkAlgHide _ := ⟨hm6Ro⟩; clear hm6 hm6U hm6W hm6Ro
  fsteps_straight; apply vkAlg_wp_load64 hLdRLen; fguard => _ _
  · have hP := vkAlgPoly1BufSlot_to_words
      (fperm% (vk_poly1Buf_parts_to_slot hRLen hRCap (fperm% hm6Hide.val)))
    exact hExit 1#64 0 st6 m6 _ _ _ vkAlg_statusOk_1 (Nat.zero_le 1) hWf6 hExt06
      (by unfold VkHsFsfHeap; exact fperm% hP)
  fsteps_straight
  rename_i rCntPtr bsR _ hLenR mR0 hmR0 doneR hdoneR
  obtain ⟨okR0, hmR⟩ := vk_stack8_enter0 hLenR hm6Hide.val hmR0
  have hmRSt := vk_cert_sturm_carve
    (fperm% hmR : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ _) _)
  have hmR12 := vkAlg_prefix16_open12 (fperm% hmRSt : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)
  have hmRHide : VkAlgHide _ := ⟨hmR12⟩; clear hmR hmRSt hmR12 hmR0 hm6Hide
  apply vkAlg_wp_store64_imm okR0; fsteps_straight
  apply wp_call_of_spec; apply hSturm; dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
  by_cases hNullS : arenaPtr = 0#64 ∨ polysPtr + 704#64 = 0#64 ∨ rCntPtr = 0#64 ∨ scrPtr = 0#64
  · refine Or.inl ⟨hNullS, ?_⟩
    fguard; fsteps_straight
    exact vk_stack8_exit (fperm% hmRHide.val : (cell64 rCntPtr _ ⋆ _) _) fun m' hm' => by
      have hP := vkAlgPoly1BufSlot_to_words (fperm% (vk_poly1Buf_parts_to_slot hRLen hRCap
        (fperm% (vk_cert_sturm_uncarve (fperm% (vkAlg_prefix16_close12 (fperm% hm')))))))
      exact hExit 3#64 0 st6 m' _ _ _ vkAlg_statusOk_3 (Nat.zero_le 1) hWf6 hExt06
        (by unfold VkHsFsfHeap; exact fperm% hP)
  obtain ⟨hU0N6, _⟩ := vkAlgNumInArena_extends hWf hWf6 hExt06 hU0N
  obtain ⟨hU0D6, _⟩ := vkAlgNumInArena_extends hWf hWf6 hExt06 hU0D
  obtain ⟨hU1N6, _⟩ := vkAlgNumInArena_extends hWf hWf6 hExt06 hU1N
  obtain ⟨hU1D6, _⟩ := vkAlgNumInArena_extends hWf hWf6 hExt06 hU1D
  refine Or.inr ⟨fun h => hNullS (Or.inl h), fun h => hNullS (Or.inr (Or.inl h)),
    fun h => hNullS (Or.inr (Or.inr (Or.inl h))), fun h => hNullS (Or.inr (Or.inr (Or.inr h))),
    limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    st6, ⟨rCs, 33, rPad.toNat⟩, 0#64, _, hRIn, fperm% hmRHide.val,
    fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hRLen hRCap (fperm% hmF),
      vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF),
      fun _ _ => ⟨u0, u1, hU0N6, hU0D6, hU1N6, hU1D6,
        (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.1,
        (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.2⟩⟩, ?_⟩
  intro rc7 rCntV st7 m7 hRc7 hWf7 hExt7 h7Ok h7Err
  have hExt07 := vkAlgArenaExtends_trans hExt06 hExt7
  fguard => hNe7 hEq7
  · fsteps_straight
    exact vk_stack8_exit (fperm% (h7Err hNe7) : (cell64 rCntPtr _ ⋆ _) m7) fun m' hm' => by
      have hP := vkAlgPoly1BufSlot_to_words (fperm% (vk_poly1Buf_parts_to_slot hRLen hRCap
        (fperm% (vk_cert_sturm_uncarve (fperm% (vkAlg_prefix16_close12 (fperm% hm')))))))
      exact hExit rc7 0 st7 m' _ _ _ hRc7 (Nat.zero_le 1) hWf7 hExt07
        (by unfold VkHsFsfHeap; exact fperm% hP)
  obtain ⟨_, hm7⟩ := h7Ok hEq7
  have hm7U := vk_cert_sturm_uncarve (fperm% hm7)
  have hm7Hide : VkAlgHide _ := ⟨hm7U⟩; clear hm7 hm7U
  fsteps_straight
  rename_i sRuPtr bsRu _ hLenRu mRu0 hmRu0 doneRu hdoneRu
  obtain ⟨okRu0, hmRu⟩ := vk_stack8_enter0 hLenRu hm7Hide.val hmRu0
  have hmRuHide : VkAlgHide _ := ⟨hmRu⟩; clear hmRu hmRu0 hm7Hide
  apply vkAlg_wp_store64_imm okRu0; fsteps_straight
  apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
  by_cases hNullE2 :
      arenaPtr = 0#64 ∨ polysPtr + 704#64 = 0#64 ∨ segPtr + 96#64 = 0#64 ∨ sRuPtr = 0#64
  · refine Or.inl ⟨hNullE2, ?_⟩
    fguard; fsteps_straight
    exact vk_stack8_exit (fperm% hmRuHide.val : (cell64 sRuPtr _ ⋆ _) _) fun m1' hm1' =>
      hdoneR (3#64, ()) m1'
        (vk_stack8_exit (fperm% hm1' : (cell64 rCntPtr _ ⋆ _) m1') fun m2' hm2' => by
        have hP := vkAlgPoly1BufSlot_to_words (fperm% (vk_poly1Buf_parts_to_slot hRLen hRCap
          (fperm% (vkAlg_prefix16_close12 (fperm% hm2')))))
        exact hExit 3#64 0 st7 m2' _ _ _ vkAlg_statusOk_3 (Nat.zero_le 1) hWf7 hExt07
          (by unfold VkHsFsfHeap; exact fperm% hP))
  obtain ⟨hRIn7, _⟩ := vkAlgListNumInArena_extends hWf6 hWf7 hExt7 hRIn
  obtain ⟨hU1N7, _⟩ := vkAlgNumInArena_extends hWf hWf7 hExt07 hU1N
  obtain ⟨hU1D7, _⟩ := vkAlgNumInArena_extends hWf hWf7 hExt07 hU1D
  refine Or.inr ⟨fun h => hNullE2 (Or.inl h), fun h => hNullE2 (Or.inr (Or.inl h)),
    fun h => hNullE2 (Or.inr (Or.inr (Or.inl h))), fun h => hNullE2 (Or.inr (Or.inr (Or.inr h))),
    limbsPtr, tmpPtr, st7, ⟨rCs, 33, rPad.toNat⟩, u1, 0#64, _, hRIn7, hU1N7, hU1D7,
    fperm% hmRuHide.val,
    fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hRLen hRCap (fperm% hmF),
      (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.2⟩, ?_⟩
  intro rc8 st8 m8 hRc8 hWf8 hExt8 h8Ok h8Err
  have hExt08 := vkAlgArenaExtends_trans hExt07 hExt8
  fguard => hNe8 hEq8
  · fsteps_straight
    exact vk_stack8_exit (fperm% (h8Err hNe8) : (cell64 sRuPtr _ ⋆ _) m8) fun m1' hm1' =>
      hdoneR (rc8, ()) m1'
        (vk_stack8_exit (fperm% hm1' : (cell64 rCntPtr _ ⋆ _) m1') fun m2' hm2' => by
        have hP := vkAlgPoly1BufSlot_to_words (fperm% (vk_poly1Buf_parts_to_slot hRLen hRCap
          (fperm% (vkAlg_prefix16_close12 (fperm% hm2')))))
        exact hExit rc8 0 st8 m2' _ _ _ (vkAlg_statusOk_of_1356 hRc8) (Nat.zero_le 1) hWf8 hExt08
          (by unfold VkHsFsfHeap; exact fperm% hP))
  obtain ⟨_, _, hm8⟩ := h8Ok hEq8
  have hm8_16 := vkAlg_prefix16_close12 (fperm% hm8)
  have hm8Slot := vk_poly1Buf_parts_to_slot hRLen hRCap (fperm% hm8_16)
  have hLdSRu := loadVal_cell64 (fperm% hm8Slot : (cell64 sRuPtr _ ⋆ _) m8)
  have hLdRCnt := loadVal_cell64 (fperm% hm8Slot : (cell64 rCntPtr (BitVec.ofNat 64 rCntV) ⋆ _) m8)
  have hm8Hide : VkAlgHide _ := ⟨hm8Slot⟩; clear hm8 hm8_16 hm8Slot
  let FDisc : Mem 64 → Prop :=
    cell64 certOutPtr 0#64 ⋆
    VkAlgWordSlots (numsPtr + 65536#64 + BitVec.ofNat 64 (32 * (lvF * 13)))
      (4 * ((vkAlgMaxBivLen - lvF) * 13)) ⋆
    VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
    VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
    VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
    VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
    VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆
    cell64 uCmpPtr uCmpV ⋆ cell64 sLcPtr sLcV ⋆ cell64 pCntPtr pCntBv
  fsteps_straight
  apply wp_join_group (ts := []) (P := fun () mJ =>
    ∃ rCntJ sRuV : BitVec 64,
      VkHsDiscHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        rCntPtr sRuPtr nCap pCap bCap rCap luF lvF st8 gridF rCntJ sRuV FDisc mR mJ)
  · rintro _Jr ⟨⟩ mJ ⟨rCntJ, sRuV, hmJ⟩
    have hLdCJ := loadVal_cell64 (fperm% hmJ : (cell64 rCntPtr rCntJ ⋆ _) mJ)
    rcases vk_poly2Buf_parts_to_ro hLuF hSuF hLvF hGFLen (fperm% hmJ) with
      ⟨_, _, _, _, _, _, _, hLdFLv, _, _⟩
    have hmJHide : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
    fsteps_straight; apply vkAlg_wp_load64 hLdCJ; fguard => _ _
    · fsteps_straight
      exact vk_stack8_exit (fperm% hmJHide.val : (cell64 sRuPtr _ ⋆ _) mJ) fun m1' hm1' =>
        hdoneR (1#64, ()) m1'
          (vk_stack8_exit (fperm% hm1' : (cell64 rCntPtr _ ⋆ _) m1') fun m2' hm2' =>
            hExit 1#64 0 st8 m2' _ _ _ vkAlg_statusOk_1 (Nat.zero_le 1) hWf8 hExt08
              (by
                unfold VkHsFsfHeap
                exact fperm% (vkAlgPoly1BufSlot_to_words (fperm% hm2' :
                  (VkAlgPoly1BufSlot (polysPtr + 704#64) _ _ ⋆ _) m2'))))
    fsteps_straight
    apply wp_join_group (ts := [i64]) (P := fun _ mD =>
      ∃ (stD : VkAlgArenaState) (rCD sRD : BitVec 64),
        stD.Wf ∧ st8.Extends stD ∧
        VkHsDiscHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
          rCntPtr sRuPtr nCap pCap bCap rCap luF lvF stD gridF rCD sRD FDisc mR mD)
    · rintro _JsD ⟨_rcD, ⟨⟩⟩ mD ⟨stD, rCD, sRD, hWfD, hExt8D, hmD⟩
      have hExt0D := vkAlgArenaExtends_trans hExt08 hExt8D
      have hmDW := vkAlgPoly1BufSlot_to_words
        (fperm% hmD : (VkAlgPoly1BufSlot (polysPtr + 704#64) _ _ ⋆ _) mD)
      have hmDSt := vk_cert_sturm_carve
        (fperm% hmDW :
          (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ _) mD)
      have hGFInD := vkAlgPoly2GridInArena_extends hWf5 hWfD
        (vkAlgArenaExtends_trans hExt6
          (vkAlgArenaExtends_trans hExt7 (vkAlgArenaExtends_trans hExt8 hExt8D))) hGFIn5
      obtain ⟨hU0ND, _⟩ := vkAlgNumInArena_extends hWf hWfD hExt0D hU0N
      obtain ⟨hU0DD, _⟩ := vkAlgNumInArena_extends hWf hWfD hExt0D hU0D
      obtain ⟨hU1ND, _⟩ := vkAlgNumInArena_extends hWf hWfD hExt0D hU1N
      obtain ⟨hU1DD, _⟩ := vkAlgNumInArena_extends hWf hWfD hExt0D hU1D
      obtain ⟨hLinAD, _⟩ := vkAlgNumInArena_extends hWf hWfD hExt0D hLinA
      obtain ⟨hLinBD, _⟩ := vkAlgNumInArena_extends hWf hWfD hExt0D hLinB
      obtain ⟨hLinCD, _⟩ := vkAlgNumInArena_extends hWf hWfD hExt0D hLinC
      fsteps_straight
      apply wp_call_of_spec; apply hFib; dsimp only [vals, Arg.val, brepVkAlgCertCurveFibersSpec]
      refine ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
        nCap, pCap, bCap, rCap, luF, lvF, 13, lu, lv, su, stD, gridF, grid, u0, u1, lin, 0#64, _,
        hGFInD, ⟨hU0ND, hU0DD, hU0DPos, hU0DNeg⟩, ⟨hU1ND, hU1DD, hU1DPos, hU1DNeg⟩,
        hLinAD, hLinBD, hLinCD, hLinBPos, fperm% hmDSt,
        fun mF hmF => ⟨vk_poly2Buf_parts_to_ro hLuF hSuF hLvF hGFLen (fperm% hmF),
          vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR,
          vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR,
          vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF)⟩, ?_⟩
      intro rc9 certV st9 m9 hRc9 hWf9 hExt9 hCertV hm9
      have hExt09 := vkAlgArenaExtends_trans hExt0D hExt9
      fsteps_straight
      rcases hCertV with rfl | rfl
      · exact vk_stack8_exit (fperm% hm9 : (cell64 sRuPtr _ ⋆ _) m9) fun m1' hm1' =>
          hdoneR (rc9, ()) m1'
            (vk_stack8_exit (fperm% hm1' : (cell64 rCntPtr _ ⋆ _) m1') fun m2' hm2' =>
              hExit rc9 0 st9 m2' _ _ _ hRc9 (Nat.zero_le 1) hWf9 hExt09
                (by unfold VkHsFsfHeap; exact fperm% (vk_cert_sturm_uncarve (fperm% hm2'))))
      · exact vk_stack8_exit (fperm% hm9 : (cell64 sRuPtr _ ⋆ _) m9) fun m1' hm1' =>
          hdoneR (rc9, ()) m1'
            (vk_stack8_exit (fperm% hm1' : (cell64 rCntPtr _ ⋆ _) m1') fun m2' hm2' =>
              hExit rc9 1 st9 m2' _ _ _ hRc9 (Nat.le_refl 1) hWf9 hExt09
                (by unfold VkHsFsfHeap; exact fperm% (vk_cert_sturm_uncarve (fperm% hm2'))))
    intro JsD hJsD
    fsteps_straight; apply vkAlg_wp_load64 hLdFLv; fguard => _ _
    · have hGFIn8 := vkAlgPoly2GridInArena_extends hWf5 hWf8
        (vkAlgArenaExtends_trans hExt6 (vkAlgArenaExtends_trans hExt7 hExt8)) hGFIn5
      exact vk_hs_disc_check_wp hEval hSturm hDerivUv hResV
        hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 hWf hWf8 hExt08 hLuF hSuF hLvF hGFLen hGFIn8
        hU0N hU0D hU1N hU1D hSegRoR hmJHide.val
        (fun rcE stE mE rCE sRE hRcE hWfE hExtE hmE => by
          fsteps_straight
          exact vk_stack8_exit (fperm% hmE : (cell64 sRuPtr _ ⋆ _) mE) fun m1' hm1' =>
            hdoneR (rcE, ()) m1'
              (vk_stack8_exit (fperm% hm1' : (cell64 rCntPtr _ ⋆ _) m1') fun m2' hm2' =>
                hExit rcE 0 stE m2' _ _ _ hRcE (Nat.zero_le 1) hWfE hExtE
                  (by
                    unfold VkHsFsfHeap
                    exact fperm% (vkAlgPoly1BufSlot_to_words (fperm% hm2' :
                      (VkAlgPoly1BufSlot (polysPtr + 704#64) _ _ ⋆ _) m2')))))
        (fun rcD stD mD rCD sRD hWfD hExt8D hmD => by
          fsteps_straight; exact hJsD (rcD, ()) mD ⟨stD, rCD, sRD, hWfD, hExt8D, hmD⟩)
    · fsteps_straight
      exact hJsD (rc8, ()) mJ ⟨st8, rCntJ, sRuV, hWf8, vkAlgArenaExtends_refl st8, hmJHide.val⟩
  intro Jr hJr
  fsteps_straight; apply vkAlg_wp_load64 hLdSRu; fguard => _ _
  · fsteps_straight; apply vkAlg_wp_load64 hLdRCnt; fguard => _ _
    · fsteps_straight; apply vkAlg_wp_load64 hLdRCnt; fsteps_straight
      obtain ⟨okCm, hmCm⟩ := store_cell64 (BitVec.ofNat 64 rCntV - 1#64)
        (fperm% hm8Hide.val : (cell64 rCntPtr (BitVec.ofNat 64 rCntV) ⋆ _) m8)
      apply vkAlg_wp_store64 okCm; fsteps_straight
      exact hJr () _ ⟨BitVec.ofNat 64 rCntV - 1#64, _, fperm% hmCm⟩
    · fsteps_straight; exact hJr () m8 ⟨BitVec.ofNat 64 rCntV, _, fperm% hm8Hide.val⟩
  · fsteps_straight; exact hJr () m8 ⟨BitVec.ofNat 64 rCntV, _, fperm% hm8Hide.val⟩

private abbrev VkHsLpHeap (arenaPtr limbsPtr tmpPtr certOutPtr scrPtr numsPtr polysPtr bivsPtr
    ratsPtr uCmpPtr sLcPtr pCntPtr : BitVec 64) (nCap pCap bCap rCap luF lvF lu2 su2 : Nat)
    (st : VkAlgArenaState) (gridF g2 : List VkAlgNumModel) (uCmpV sLcV pCntBv : BitVec 64)
    (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 certOutPtr 0#64 ⋆
  VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
  VkAlgWordSlots numsPtr (4 * 1710) ⋆
  array64 (bivsPtr + 160#64)
    [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
  VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
  VkAlgWordSlots (numsPtr + 65536#64 + BitVec.ofNat 64 (32 * (lvF * 13)))
    (4 * ((vkAlgMaxBivLen - lvF) * 13)) ⋆
  array64 (bivsPtr + 192#64)
    [numsPtr + 70944#64, BitVec.ofNat 64 lu2, 2#64, BitVec.ofNat 64 su2] ⋆
  VkAlgNumArrayAt (numsPtr + 70944#64) g2 ⋆
  VkAlgWordSlots (numsPtr + 70944#64 + BitVec.ofNat 64 (32 * (2 * su2)))
    (4 * (169 - 2 * su2)) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
  VkAlgPoly1BufSlot (polysPtr + 704#64) (numsPtr + 85984#64) 33 ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
  VkAlgWordSlots polysPtr (4 * 22) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
  VkAlgWordSlots bivsPtr (4 * 2) ⋆
  VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆
  cell64 uCmpPtr uCmpV ⋆ cell64 sLcPtr sLcV ⋆ cell64 pCntPtr pCntBv ⋆ Eq mR

private theorem vk_hs_linp_init_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {arenaPtr limbsPtr tmpPtr linPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {st5 : VkAlgArenaState} {lin : VkAlgLinHalfModel}
    {mR m5 : Mem 64} {F : Mem 64 → Prop} {Q3 : Post [i64]} {X3 : XPost}
    {kNext : Expr Val Cont [i64]}
    (hN1 : 3584 ≤ nCap) (hN2 : nCap ≤ vkAlgMaxCount)
    (hP1 : 32 ≤ pCap) (hP2 : pCap ≤ vkAlgMaxCount)
    (hB1 : 8 ≤ bCap) (hB2 : bCap ≤ vkAlgMaxCount)
    (hR1 : 16 ≤ rCap) (hR2 : rCap ≤ vkAlgMaxCount)
    (hWf5 : st5.Wf) (hLinRoR : VkAlgLinHalfRoAt linPtr lin mR)
    (hm5 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st5 ⋆ VkAlgWordSlots tmpPtr (4 * 12) ⋆
      VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
      VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
      VkAlgWordSlots (bivsPtr + 192#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 70944#64) (4 * 169) ⋆ F ⋆ Eq mR) m5)
    (hCont : ∀ mC4 : Mem 64,
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 16 ⋆
       VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
       array64 (bivsPtr + 192#64) [numsPtr + 70944#64, 2#64, 2#64, 2#64] ⋆
       VkAlgNumAt (numsPtr + 70944#64) { lin.c with pad := 0 } ⋆
       VkAlgNumAt (numsPtr + 70944#64 + 32#64) { lin.a with pad := 0 } ⋆
       VkAlgNumAt (numsPtr + 70944#64 + 64#64) { lin.b with pad := 0 } ⋆
       VkAlgNumAt (numsPtr + 70944#64 + 96#64) ⟨st5.len, 0, 0, 0⟩ ⋆
       VkAlgWordSlots (numsPtr + 70944#64 + 128#64) (4 * 165) ⋆ F ⋆ Eq mR) mC4 →
      wp Γ Q3 X3 kNext mC4) :
    let pLP := bivsPtr + 192#64
    wp Γ Q3 X3
      (Expr.load i64 (Arg.var scrPtr) fun ldN =>
       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 2217)) fun p3 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.var p3.fst) (Arg.imm 32)) fun p4 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var ldN) (Arg.var p4.fst)) fun pBuf =>
       Expr.store (Arg.var pBuf.fst) (Arg.var pLP)
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var pLP) (Arg.imm 8)) fun p5 =>
          Expr.store (t := i64) (Arg.imm 2) (Arg.var p5.fst)
            (Expr.let_ (op2 (OpCode.add i64) (Arg.var pLP) (Arg.imm 16)) fun p6 =>
             Expr.store (t := i64) (Arg.imm 2) (Arg.var p6.fst)
               (Expr.let_ (op2 (OpCode.add i64) (Arg.var pLP) (Arg.imm 24)) fun p7 =>
                Expr.store (t := i64) (Arg.imm 2) (Arg.var p7.fst)
                  (Expr.let_ (op2 (OpCode.add i64) (Arg.var arenaPtr) (Arg.imm 8)) fun p8 =>
                   Expr.load i64 (Arg.var p8.fst) fun ldZ0 =>
                   Expr.load i64 (Arg.var pLP) fun ldC0 =>
                   Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 0)) fun q0 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var q0.fst) (Arg.imm 32)) fun q1 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC0) (Arg.var q1.fst)) fun q2 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var linPtr) (Arg.imm 64)) fun q3 =>
                   Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                     (Arg.var q2.fst, Arg.var q3.fst, ()) fun _ =>
                   Expr.load i64 (Arg.var pLP) fun ldC1 =>
                   Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 1)) fun q4 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var q4.fst) (Arg.imm 32)) fun q5 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC1) (Arg.var q5.fst)) fun q6 =>
                   Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                     (Arg.var q6.fst, Arg.var linPtr, ()) fun _ =>
                   Expr.load i64 (Arg.var pLP) fun ldC2 =>
                   Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 2)) fun q7 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var q7.fst) (Arg.imm 32)) fun q8 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC2) (Arg.var q8.fst)) fun q9 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var linPtr) (Arg.imm 32)) fun q10 =>
                   Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                     (Arg.var q9.fst, Arg.var q10.fst, ()) fun _ =>
                   Expr.load i64 (Arg.var pLP) fun ldC3 =>
                   Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 3)) fun r0 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var r0.fst) (Arg.imm 32)) fun r1 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC3) (Arg.var r1.fst)) fun r2 =>
                   Expr.store (Arg.var ldZ0) (Arg.var r2.fst)
                     (Expr.load i64 (Arg.var pLP) fun ldC4 =>
                      Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 3)) fun r3 =>
                      Expr.let_ (op2 (OpCode.mul i64) (Arg.var r3.fst) (Arg.imm 32)) fun r4 =>
                      Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC4) (Arg.var r4.fst)) fun r5 =>
                      Expr.let_ (op2 (OpCode.add i64) (Arg.var r5.fst) (Arg.imm 8)) fun r6 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var r6.fst)
                        (Expr.load i64 (Arg.var pLP) fun ldC5 =>
                         Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 3)) fun r7 =>
                         Expr.let_ (op2 (OpCode.mul i64) (Arg.var r7.fst) (Arg.imm 32)) fun r8 =>
                         Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC5) (Arg.var r8.fst)) fun r9 =>
                         Expr.let_ (op2 (OpCode.add i64) (Arg.var r9.fst) (Arg.imm 16)) fun r10 =>
                         Expr.store (t := i64) (Arg.imm 0) (Arg.var r10.fst)
                           (Expr.load i64 (Arg.var pLP) fun ldC6 =>
                            Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 3)) fun r11 =>
                            Expr.let_ (op2 (OpCode.mul i64) (Arg.var r11.fst) (Arg.imm 32))
                              fun r12 =>
                            Expr.let_ (op2 (OpCode.add i64) (Arg.var ldC6) (Arg.var r12.fst))
                              fun r13 =>
                            Expr.let_ (op2 (OpCode.add i64) (Arg.var r13.fst) (Arg.imm 24))
                              fun r14 =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var r14.fst)
                              kNext)))))))) m5 := by
  dsimp only
  have hN2217 := vkAlg_bv64_idx32_k (k := 2217#64) (c := 70944#64)
  have hI1 := vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)
  have hI2 := vkAlg_bv64_idx32_k (k := 2#64) (c := 64#64)
  have hI3 := vkAlg_bv64_idx32_k (k := 3#64) (c := 96#64)
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hScrRo5 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm5)
  have hm5_16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hm5)))
  obtain ⟨olp0, olp1, olp2, olp3, hmLP0⟩ := vk_cert_linp_init
    (hdrPtr := bivsPtr + 192#64) (bufPtr := numsPtr + 70944#64) (fperm% hm5_16)
  have hLP_Ar := vkAlgArenaLimbsAt_open (fperm% (vk_prefix12_to_limbs (fperm%
    (vkAlg_prefix16_open12 (fperm% hmLP0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)) :
      (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) _)) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st5 ⋆ _) _)
  have hLdALenLP := (vkAlg_arena_hdr_loads (fperm% hLP_Ar.2 : (array64 arenaPtr _ ⋆ _) _)).2.1
  have hLdLPc0 := loadVal_array64 (i := 0) (by simp)
    (fperm% hmLP0 : (array64 (bivsPtr + 192#64) _ ⋆ _) _)
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdLPc0
  have hmLP0Hide : VkAlgHide _ := ⟨hmLP0⟩; clear hmLP0 hm5_16 hm5 hLP_Ar
  apply vkAlg_wp_load64 hScrRo5.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hN2217]; apply vkAlg_wp_store64 olp0
  fsteps_straight; apply vkAlg_wp_store64_imm olp1
  fsteps_straight; apply vkAlg_wp_store64_imm olp2
  fsteps_straight; apply vkAlg_wp_store64_imm olp3
  fsteps_straight; apply vkAlg_wp_load64 hLdALenLP
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc0
  fsteps_straight; rw [vkAlg_bv64_idx32_0]
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨lin.c, _, fperm% hmLP0Hide.val,
    fun mF hmF => (vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).2.2, ?_⟩
  intro mC1 hmC1
  have hLdLPc1 : loadVal mC1 i64 (bivsPtr + 192#64) = some (numsPtr + 70944#64) := by
    simpa using loadVal_array64 (i := 0) (by simp)
      (fperm% hmC1 : (array64 (bivsPtr + 192#64) _ ⋆ _) mC1)
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc1
  fsteps_straight; rw [hI1]
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨lin.a, _, fperm% hmC1,
    fun mF hmF => (vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).1, ?_⟩
  intro mC2 hmC2
  have hLdLPc2 : loadVal mC2 i64 (bivsPtr + 192#64) = some (numsPtr + 70944#64) := by
    simpa using loadVal_array64 (i := 0) (by simp)
      (fperm% hmC2 : (array64 (bivsPtr + 192#64) _ ⋆ _) mC2)
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc2
  fsteps_straight; rw [hI2]
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨lin.b, _, fperm% hmC2,
    fun mF hmF => (vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).2.1, ?_⟩
  intro mC3 hmC3
  have hLen5 := hWf5.1; have hCap5 := hWf5.2.1
  let z0N : VkAlgNumModel := ⟨st5.len, 0, 0, 0⟩
  obtain ⟨oz0, oz1, oz2, oz3, ⟨_, hK1⟩, ⟨_, hK2⟩, ⟨_, hK3⟩, hmC4⟩ := vk_numSlot_store_keep
    (p := numsPtr + 70944#64 + 96#64)
    (P := array64 (bivsPtr + 192#64) [numsPtr + 70944#64, 2#64, 2#64, 2#64])
    z0N (by dsimp [z0N]; omega) (by dsimp [z0N]; decide) (by dsimp [z0N]; decide)
    (by dsimp [z0N]; decide) (fperm% hmC3)
  have hLdLPc3 := loadVal_array64 (i := 0) (by simp)
    (fperm% hmC3 : (array64 (bivsPtr + 192#64) _ ⋆ _) mC3)
  have hLdLPc4 := loadVal_array64 (i := 0) (by simp) hK1
  have hLdLPc5 := loadVal_array64 (i := 0) (by simp) hK2
  have hLdLPc6 := loadVal_array64 (i := 0) (by simp) hK3
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdLPc3 hLdLPc4
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdLPc5 hLdLPc6
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc3
  fsteps_straight; rw [hI3]; apply vkAlg_wp_store64 oz0
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc4
  fsteps_straight; rw [hI3]; apply vkAlg_wp_store64_imm oz1
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc5
  fsteps_straight; rw [hI3]; apply vkAlg_wp_store64_imm oz2
  fsteps_straight; apply vkAlg_wp_load64 hLdLPc6
  fsteps_straight; rw [hI3]; apply vkAlg_wp_store64_imm oz3
  fsteps_straight
  exact hCont _ (fperm% hmC4)

private theorem vk_hs_linp_a0_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {linPtr numsPtr bivsPtr : BitVec 64} {lin : VkAlgLinHalfModel} {z0N : VkAlgNumModel}
    {mR mC4 : Mem 64} {F : Mem 64 → Prop} {Q3 : Post [i64]} {X3 : XPost} {Jlp : Cont []}
    (hLinRoR : VkAlgLinHalfRoAt linPtr lin mR)
    (hmC4 : (array64 (bivsPtr + 192#64) [numsPtr + 70944#64, 2#64, 2#64, 2#64] ⋆
      VkAlgNumAt (numsPtr + 70944#64) { lin.c with pad := 0 } ⋆
      VkAlgNumAt (numsPtr + 70944#64 + 32#64) { lin.a with pad := 0 } ⋆
      VkAlgNumAt (numsPtr + 70944#64 + 64#64) { lin.b with pad := 0 } ⋆
      VkAlgNumAt (numsPtr + 70944#64 + 96#64) z0N ⋆
      VkAlgWordSlots (numsPtr + 70944#64 + 128#64) (4 * 165) ⋆ F ⋆ Eq mR) mC4)
    (hJlp : ∀ mB2 : Mem 64,
      (array64 (bivsPtr + 192#64) [numsPtr + 70944#64, 1#64, 2#64, 1#64] ⋆
       VkAlgNumArrayAt (numsPtr + 70944#64) [{ lin.c with pad := 0 }, { lin.b with pad := 0 }] ⋆
       VkAlgWordSlots (numsPtr + 70944#64 + BitVec.ofNat 64 (32 * (2 * 1)))
         (4 * (169 - 2 * 1)) ⋆ F ⋆ Eq mR) mB2 →
      wp Γ Q3 X3 (Expr.jump Jlp ()) mB2) :
    wp Γ Q3 X3
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var (bivsPtr + 192#64)) (Arg.imm 8)) fun p1 =>
       Expr.store (t := i64) (Arg.imm 1) (Arg.var p1.fst)
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var (bivsPtr + 192#64)) (Arg.imm 24)) fun p2 =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p2.fst)
            (Expr.load i64 (Arg.var (bivsPtr + 192#64)) fun ld =>
             Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 1)) fun p3 =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var p3.fst) (Arg.imm 32)) fun p4 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ld) (Arg.var p4.fst)) fun p5 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var linPtr) (Arg.imm 32)) fun p6 =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
               (Arg.var p5.fst, Arg.var p6.fst, ()) fun _ =>
             Expr.jump Jlp ()))) mC4 := by
  have hI1 := vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)
  obtain ⟨ou1, hmU1⟩ := store_array64 1#64 (i := 1) (by simp)
    (fperm% hmC4 : (array64 (bivsPtr + 192#64) _ ⋆ _) mC4)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmU1
  obtain ⟨ou3, hmU3⟩ := store_array64 1#64 (i := 3) (by simp) hmU1
  simp only [List.set_cons_succ, List.set_cons_zero] at hmU3
  have hLdLPu := loadVal_array64 (i := 0) (by simp) hmU3
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hLdLPu
  have hmU3Sl := vkAlgNumAt_to_slot_sep
    (fperm% hmU3 : (VkAlgNumAt (numsPtr + 70944#64 + 32#64) { lin.a with pad := 0 } ⋆ _) _)
  fsteps_straight; apply vkAlg_wp_store64_imm ou1
  fsteps_straight; apply vkAlg_wp_store64_imm ou3
  fsteps_straight; apply vkAlg_wp_load64 hLdLPu
  fsteps_straight; rw [hI1]
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨lin.b, _, fperm% hmU3Sl,
    fun mF hmF => (vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).2.1, ?_⟩
  intro mB2 hmB2
  have hmPk2 := vk_cert_linp_pack2 (fperm% hmB2 :
    (VkAlgNumAt (numsPtr + 70944#64) _ ⋆ VkAlgNumAt (numsPtr + 70944#64 + 32#64) _ ⋆
     VkAlgNumAt (numsPtr + 70944#64 + 64#64) _ ⋆ VkAlgNumAt (numsPtr + 70944#64 + 96#64) _ ⋆
     VkAlgWordSlots (numsPtr + 70944#64 + 128#64) (4 * 165) ⋆ _) mB2)
  exact hJlp mB2 (fperm% hmPk2)

private abbrev VkHsLcvHeap (arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
    sLcPtr pCntPtr : BitVec 64) (nCap pCap bCap rCap luF lvF : Nat)
    (st : VkAlgArenaState) (gridF : List VkAlgNumModel) (sLcV pCntV : BitVec 64)
    (F : Mem 64 → Prop) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
  VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
  VkAlgWordSlots numsPtr (4 * 1710) ⋆
  array64 (bivsPtr + 160#64)
    [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
  VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
  VkAlgPoly1BufSlot (polysPtr + 704#64) (numsPtr + 85984#64) 33 ⋆
  VkAlgWordSlots polysPtr (4 * 22) ⋆
  cell64 sLcPtr sLcV ⋆ cell64 pCntPtr pCntV ⋆ F ⋆ Eq mR

private theorem vk_hs_lcv_loop_wp {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hLcV : Γ.Has "brep_vkalg_poly2_lc_v" brepVkAlgPoly2LcVSpec)
    {arenaPtr limbsPtr tmpPtr segPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
      sLcPtr pCntPtr rcInit : BitVec 64}
    {nCap pCap bCap rCap lu lv su luF lvF : Nat}
    {st st2 : VkAlgArenaState} {grid gridF : List VkAlgNumModel} {u0 u1 : VkAlgRatModel}
    {F : Mem 64 → Prop} {mR m0 : Mem 64} {Q3 : Post [i64]} {X3 : XPost} {doneP : Cont [i64]}
    {kNext : Expr Val Cont [i64]}
    (hN1 : 3584 ≤ nCap) (hN2 : nCap ≤ vkAlgMaxCount)
    (hP1 : 32 ≤ pCap) (hP2 : pCap ≤ vkAlgMaxCount)
    (hB1 : 8 ≤ bCap) (hB2 : bCap ≤ vkAlgMaxCount)
    (hR1 : 16 ≤ rCap) (hR2 : rCap ≤ vkAlgMaxCount)
    (hWf : st.Wf) (hWf2 : st2.Wf) (hExt02 : st.Extends st2)
    (hGridIn : VkAlgPoly2GridInArena st lu lv su grid)
    (hLuF : luF ≤ 13) (hSuF : 13 ≤ vkAlgMaxBivLen) (hLvF : lvF ≤ vkAlgMaxBivLen)
    (hGFLen : gridF.length = lvF * 13)
    (hGFIn : VkAlgPoly2GridInArena st2 luF lvF 13 gridF)
    (hU0N : VkAlgNumInArena st u0.num) (hU0D : VkAlgNumInArena st u0.den)
    (hU1N : VkAlgNumInArena st u1.num) (hU1D : VkAlgNumInArena st u1.den)
    (hSegRoR : VkAlgCurveSegRoAt segPtr lu lv su grid u0 u1 mR)
    (hm0 : VkHsLcvHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
      sLcPtr pCntPtr nCap pCap bCap rCap luF lvF st2 gridF 0#64 0#64 F mR m0)
    (hExit : ∀ (rcE : BitVec 64) (stE : VkAlgArenaState) (mE : Mem 64) (sLcV pCntV : BitVec 64),
      vkAlgStatusOk rcE → stE.Wf → st.Extends stE →
      VkHsLcvHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        sLcPtr pCntPtr nCap pCap bCap rCap luF lvF stE gridF sLcV pCntV F mR mE →
      wp Γ Q3 X3 (Expr.jump doneP (Arg.var rcE, ())) mE)
    (hCont : ∀ (st5 : VkAlgArenaState) (sLcV pCntV : BitVec 64) (m5 : Mem 64),
      st5.Wf → st2.Extends st5 →
      VkHsLcvHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        sLcPtr pCntPtr nCap pCap bCap rCap luF lvF st5 gridF sLcV pCntV F mR m5 →
      wp Γ Q3 X3 kNext m5) :
    wp Γ Q3 X3
      (Expr.group (sig := [[i64, i64]])
        (fun Js =>
          Blocks.cons
            (fun (p : Tup Val [i64, i64]) =>
              Expr.let_ (op2 (OpCode.cmp .ult i64 .bool rfl) (Arg.var p.snd.fst) (Arg.imm 2))
                fun p_1 =>
              Expr.jnz (Arg.var p_1.fst)
                (Expr.group (sig := [[i64]])
                  (fun _ =>
                    Blocks.cons
                      (fun (p_2 : Tup Val [i64]) =>
                        Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_poly2_lc_v"
                          (Arg.var p_2.fst, Arg.var (polysPtr + 704#64), ()) fun p_3 =>
                        Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var p_3.fst) (Arg.imm 1))
                          fun p_4 =>
                        Expr.jnz (Arg.var p_4.fst) (Expr.jump doneP (Arg.var p_3.fst, ()))
                          (Expr.let_
                            (op2 (OpCode.add i64) (Arg.var (polysPtr + 704#64)) (Arg.imm 8))
                            fun p_5 =>
                          Expr.load i64 (Arg.var p_5.fst) fun ld =>
                          Expr.let_ (op2 (OpCode.cmp .eq i64 .bool rfl) (Arg.var ld) (Arg.imm 0))
                            fun p_6 =>
                          Expr.jnz (Arg.var p_6.fst) (Expr.jump doneP (Arg.imm 1, ()))
                            (Expr.store (t := i64) (Arg.imm 0) (Arg.var sLcPtr)
                              (Expr.let_ (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 32))
                                fun p_7 =>
                              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                "brep_vkalg_poly1_eval_rat_sgn"
                                (Arg.var arenaPtr, Arg.var (polysPtr + 704#64),
                                  Arg.var p_7.fst, Arg.var sLcPtr, ()) fun p_8 =>
                              Expr.let_
                                (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var p_8.fst) (Arg.imm 1))
                                fun p_9 =>
                              Expr.jnz (Arg.var p_9.fst) (Expr.jump doneP (Arg.var p_8.fst, ()))
                                (Expr.load i64 (Arg.var sLcPtr) fun ld_1 =>
                                Expr.let_
                                  (op2 (OpCode.cmp .eq i64 .bool rfl) (Arg.var ld_1) (Arg.imm 0))
                                  fun p_10 =>
                                Expr.jnz (Arg.var p_10.fst) (Expr.jump doneP (Arg.imm 1, ()))
                                  (Expr.store (t := i64) (Arg.imm 0) (Arg.var pCntPtr)
                                    (Expr.let_
                                      (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 32))
                                      fun p_11 =>
                                    Expr.let_
                                      (op2 (OpCode.add i64) (Arg.var segPtr) (Arg.imm 96))
                                      fun p_12 =>
                                    Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                      "brep_vkalg_poly1_sturm_count"
                                      (Arg.var arenaPtr, Arg.var (polysPtr + 704#64),
                                        Arg.var p_11.fst, Arg.var p_12.fst, Arg.var pCntPtr,
                                        Arg.var scrPtr, ()) fun p_13 =>
                                    Expr.let_
                                      (op2 (OpCode.cmp .ne i64 .bool rfl)
                                        (Arg.var p_13.fst) (Arg.imm 1)) fun p_14 =>
                                    Expr.jnz (Arg.var p_14.fst)
                                      (Expr.jump doneP (Arg.var p_13.fst, ()))
                                      (Expr.load i64 (Arg.var pCntPtr) fun ld_2 =>
                                      Expr.let_
                                        (op2 (OpCode.cmp .ugt i64 .bool rfl)
                                          (Arg.var ld_2) (Arg.imm 0)) fun p_15 =>
                                      Expr.jnz (Arg.var p_15.fst)
                                        (Expr.jump doneP (Arg.imm 1, ()))
                                        (Expr.let_
                                          (op2 (OpCode.add i64) (Arg.var p.snd.fst) (Arg.imm 1))
                                          fun p_16 =>
                                        Expr.jump Js.fst
                                          (Arg.var p_13.fst, Arg.var p_16.fst, ()))))))))))
                      Blocks.nil)
                  fun Js_1 =>
                    Expr.let_ (op2 (OpCode.cmp .eq i64 .bool rfl) (Arg.var p.snd.fst) (Arg.imm 0))
                      fun p_c =>
                    Expr.jnz (Arg.var p_c.fst) (Expr.jump Js_1.fst (Arg.var segPtr, ()))
                      (Expr.jump Js_1.fst (Arg.var (bivsPtr + 160#64), ())))
                kNext)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var rcInit, Arg.imm 0, ())) m0 := by
  floop_inv
    (inv := fun (_, lci, ()) ml => lci.toNat ≤ 2 ∧
      ∃ (stL : VkAlgArenaState) (sLcV pCntV : BitVec 64),
        stL.Wf ∧ st2.Extends stL ∧
        VkHsLcvHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
          sLcPtr pCntPtr nCap pCap bCap rCap luF lvF stL gridF sLcV pCntV F mR ml)
    (μ := fun (_, lci, ()) => 2 - lci.toNat)
  · fjump; exact ⟨Nat.zero_le 2, st2, 0#64, 0#64, hWf2, vkAlgArenaExtends_refl st2, hm0⟩
  rename_i ml ihL hLciLe stL sLcV pCntV hWfL hExt2L hmL
  have hExt0L := vkAlgArenaExtends_trans hExt02 hExt2L
  have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fsteps_straight; fguard => hLciLt _
  · have hLciLt2 : lci.toNat < 2 := by have : (2#64 : BitVec 64).toNat = 2 := rfl; omega
    have hLci1 : (lci + 1).toNat = lci.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
    apply wp_join_group (ts := [i64]) (P := fun (lcp, ()) mP => mP = ml ∧
      ∃ luC lvC suC gC, VkAlgPoly2GridInArena stL luC lvC suC gC ∧
        (∀ mF, (array64 (bivsPtr + 160#64)
            [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
          VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆ Eq mR ⋆
          (fun _ => True)) mF → VkAlgPoly2RoAt lcp luC lvC suC gC mF))
    · rintro _Jlcp ⟨lcp, ⟨⟩⟩ mP ⟨rfl, luC, lvC, suC, gC, hGCIn, hGCRo⟩
      have hGCRo' : ∀ {F : Mem 64 → Prop} {mF : Mem 64},
          (array64 (bivsPtr + 160#64)
            [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
           VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆ Eq mR ⋆ F) mF →
          VkAlgPoly2RoAt lcp luC lvC suC gC mF := fun {F} {mF} hmF => by
        apply hGCRo mF
        obtain ⟨m1, m2, hu, hdj, h1, _⟩ := sep_iff.mp (fperm% hmF :
          ((array64 (bivsPtr + 160#64) _ ⋆ VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
            Eq mR) ⋆ F) mF)
        have hT : ((array64 (bivsPtr + 160#64) _ ⋆ VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
            Eq mR) ⋆ (fun _ => True)) mF := sep_iff.mpr ⟨m1, m2, hu, hdj, h1, trivial⟩
        exact fperm% hT
      apply wp_call_of_spec; apply hLcV; dsimp only [vals, Arg.val, brepVkAlgPoly2LcVSpec]
      by_cases hNullL : lcp = 0#64 ∨ polysPtr + 704#64 = 0#64
      · refine Or.inl ⟨hNullL, ?_⟩
        fguard; fsteps_straight
        exact hExit 3#64 stL mP sLcV pCntV vkAlg_statusOk_3 hWfL hExt0L hmLHide.val
      refine Or.inr ⟨fun h => hNullL (Or.inl h), fun h => hNullL (Or.inr h),
        numsPtr + 85984#64, stL, luC, lvC, suC, 33, gC, _, hGCIn, fperm% hmLHide.val,
        fun mF hmF => hGCRo' (fperm% hmF), ?_⟩
      intro rc3 m3 hRc3 h3Ok h3Err
      fguard => hNe3 hEq3
      · exact hExit rc3 stL m3 sLcV pCntV hRc3 hWfL hExt0L (fperm% (h3Err hNe3))
      obtain ⟨lcCs, hm3⟩ := h3Ok hEq3
      obtain ⟨hLcLen, hLcCap, hLcIn, _, lcPad, hm3Lo⟩ := vk_poly1BufAt_open
        (fperm% hm3 : (VkAlgPoly1BufAt (polysPtr + 704#64) (numsPtr + 85984#64) 33 stL lcCs ⋆ _) m3)
      rcases vk_poly1Buf_parts_to_ro hLcLen hLcCap (fperm% hm3Lo) with
        ⟨_, _, _, _, _, hLdLcLen, _, _, _⟩
      have hm3Hide : VkAlgHide _ := ⟨hm3Lo⟩; clear hm3 hm3Lo
      fsteps_straight; apply vkAlg_wp_load64 hLdLcLen; fguard => _ _
      · exact hExit 1#64 stL m3 sLcV pCntV vkAlg_statusOk_1 hWfL hExt0L
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap (fperm% hm3Hide.val)))
      obtain ⟨okS0, hmS0⟩ := store_cell64 0#64
        (fperm% hm3Hide.val : (cell64 sLcPtr sLcV ⋆ _) m3)
      have hmS0Hide : VkAlgHide _ := ⟨hmS0⟩; clear hmS0 hm3Hide
      fsteps_straight; apply vkAlg_wp_store64_imm okS0; fsteps_straight
      apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
      by_cases hNullE1 :
          arenaPtr = 0#64 ∨ polysPtr + 704#64 = 0#64 ∨ segPtr + 32#64 = 0#64 ∨ sLcPtr = 0#64
      · refine Or.inl ⟨hNullE1, ?_⟩
        fguard
        exact hExit 3#64 stL _ 0#64 pCntV vkAlg_statusOk_3 hWfL hExt0L
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap (fperm% hmS0Hide.val)))
      obtain ⟨hU0NL, _⟩ := vkAlgNumInArena_extends hWf hWfL hExt0L hU0N
      obtain ⟨hU0DL, _⟩ := vkAlgNumInArena_extends hWf hWfL hExt0L hU0D
      refine Or.inr ⟨fun h => hNullE1 (Or.inl h), fun h => hNullE1 (Or.inr (Or.inl h)),
        fun h => hNullE1 (Or.inr (Or.inr (Or.inl h))),
        fun h => hNullE1 (Or.inr (Or.inr (Or.inr h))),
        limbsPtr, tmpPtr, stL, ⟨lcCs, 33, lcPad.toNat⟩, u0, 0#64, _, hLcIn, hU0NL, hU0DL,
        fperm% hmS0Hide.val,
        fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hLcLen hLcCap (fperm% hmF),
          (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.1⟩, ?_⟩
      intro rc4 st4 m4 hRc4 hWf4 hExt4 h4Ok h4Err
      have hExt24 := vkAlgArenaExtends_trans hExt2L hExt4
      have hExt04 := vkAlgArenaExtends_trans hExt0L hExt4
      fguard => hNe4 hEq4
      · exact hExit rc4 st4 m4 0#64 pCntV (vkAlg_statusOk_of_1356 hRc4) hWf4 hExt04
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap (fperm% (h4Err hNe4))))
      obtain ⟨_, _, hm4⟩ := h4Ok hEq4
      have hLdSLc := loadVal_cell64 (fperm% hm4 : (cell64 sLcPtr _ ⋆ _) m4)
      have hm4Hide : VkAlgHide _ := ⟨hm4⟩; clear hm4
      fsteps_straight; apply vkAlg_wp_load64 hLdSLc; fguard => _ _
      · exact hExit 1#64 st4 m4 _ pCntV vkAlg_statusOk_1 hWf4 hExt04
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap (fperm% hm4Hide.val)))
      obtain ⟨okP0, hmP0⟩ := store_cell64 0#64
        (fperm% hm4Hide.val : (cell64 pCntPtr pCntV ⋆ _) m4)
      have hmPSt := vk_cert_sturm_carve
        (fperm% hmP0 : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ _) _)
      have hmPHide : VkAlgHide _ := ⟨hmPSt⟩; clear hmP0 hmPSt hm4Hide
      fsteps_straight; apply vkAlg_wp_store64_imm okP0; fsteps_straight
      apply wp_call_of_spec; apply hSturm; dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
      by_cases hNullP : arenaPtr = 0#64 ∨ polysPtr + 704#64 = 0#64 ∨ pCntPtr = 0#64 ∨ scrPtr = 0#64
      · refine Or.inl ⟨hNullP, ?_⟩
        fguard
        exact hExit 3#64 st4 _ _ 0#64 vkAlg_statusOk_3 hWf4 hExt04
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap
            (fperm% (vk_cert_sturm_uncarve (fperm% hmPHide.val)))))
      obtain ⟨hLcIn4, _⟩ := vkAlgListNumInArena_extends hWfL hWf4 hExt4 hLcIn
      obtain ⟨hU0N4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hU0N
      obtain ⟨hU0D4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hU0D
      obtain ⟨hU1N4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hU1N
      obtain ⟨hU1D4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hU1D
      refine Or.inr ⟨fun h => hNullP (Or.inl h), fun h => hNullP (Or.inr (Or.inl h)),
        fun h => hNullP (Or.inr (Or.inr (Or.inl h))),
        fun h => hNullP (Or.inr (Or.inr (Or.inr h))),
        limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
        st4, ⟨lcCs, 33, lcPad.toNat⟩, 0#64, _, hLcIn4, fperm% hmPHide.val,
        fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hLcLen hLcCap (fperm% hmF),
          vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF),
          fun _ _ => ⟨u0, u1, hU0N4, hU0D4, hU1N4, hU1D4,
            (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.1,
            (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).2.2⟩⟩, ?_⟩
      intro rc5 pCntN st5 m5 hRc5 hWf5 hExt5 h5Ok h5Err
      have hExt25 := vkAlgArenaExtends_trans hExt24 hExt5
      have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
      fguard => hNe5 hEq5
      · exact hExit rc5 st5 m5 _ 0#64 hRc5 hWf5 hExt05
          (fperm% (vk_poly1Buf_parts_to_slot hLcLen hLcCap
            (fperm% (vk_cert_sturm_uncarve (fperm% (h5Err hNe5))))))
      obtain ⟨_, hm5⟩ := h5Ok hEq5
      have hm5U := vk_cert_sturm_uncarve (fperm% hm5)
      have hm5Slot := vk_poly1Buf_parts_to_slot hLcLen hLcCap (fperm% hm5U)
      have hLdPCnt :=
        loadVal_cell64 (fperm% hm5Slot : (cell64 pCntPtr (BitVec.ofNat 64 pCntN) ⋆ _) m5)
      have hm5Hide : VkAlgHide _ := ⟨hm5Slot⟩; clear hm5 hm5U hm5Slot
      fsteps_straight; apply vkAlg_wp_load64 hLdPCnt; fguard => _ _
      · exact hExit 1#64 st5 m5 _ (BitVec.ofNat 64 pCntN) vkAlg_statusOk_1 hWf5 hExt05
          (fperm% hm5Hide.val)
      · fsteps_straight; apply ihL
        · dsimp only; rw [hLci1]; omega
        · exact ⟨by dsimp only; rw [hLci1]; omega, st5, _, BitVec.ofNat 64 pCntN, hWf5, hExt25,
            fperm% hm5Hide.val⟩
    intro Jlcp hJlcp
    fsteps_straight; fguard => _ _
    · fsteps_straight; apply hJlcp
      exact ⟨rfl, lu, lv, su, grid, vkAlgPoly2GridInArena_extends hWf hWfL hExt0L hGridIn,
        fun mF hmF => (vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).1⟩
    · fsteps_straight; apply hJlcp
      exact ⟨rfl, luF, lvF, 13, gridF, vkAlgPoly2GridInArena_extends hWf2 hWfL hExt2L hGFIn,
        fun mF hmF => vk_poly2Buf_parts_to_ro hLuF hSuF hLvF hGFLen (fperm% hmF)⟩
  · exact hCont stL sLcV pCntV ml hWfL hExt2L hmLHide.val

public theorem brep_vkalg_cert_curve_in_halfspace_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hLcV : Γ.Has "brep_vkalg_poly2_lc_v" brepVkAlgPoly2LcVSpec)
    (hDerivUv : Γ.Has "brep_vkalg_poly2_deriv_uv" brepVkAlgPoly2DerivUvSpec)
    (hResV : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec)
    (hVsf : Γ.Has "brep_vkalg_poly2_v_squarefree" brepVkAlgPoly2VSquarefreeSpec)
    (hFib : Γ.Has "brep_vkalg_cert_curve_fibers" brepVkAlgCertCurveFibersSpec) :
    ∀ xs m Q X, brepVkAlgCertCurveInHalfspaceSpec xs m Q X →
      Func.wp Γ brep_vkalg_cert_curve_in_halfspace.body xs m Q X := by
  dsimp [brep_vkalg_cert_curve_in_halfspace]
  rintro ⟨arenaPtr, segPtr, linPtr, certOutPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_cert_curve_in_halfspace_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hSP, hLP, hCP, hScP,
      lu, lv, su, st, grid, u0, u1, lin, oldCert, R,
      hGridIn, hU0N, hU0D, hU1N, hU1D, hLinA, hLinB, hLinC, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaAt arenaPtr st ⋆ cell64 certOutPtr oldCert ⋆
      VkAlgScratchAt scrPtr) ⋆ R) m)
  have hmEq0 : (VkAlgArenaAt arenaPtr st ⋆ cell64 certOutPtr oldCert ⋆
      VkAlgScratchAt scrPtr ⋆ Eq mR) m := fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hSegRoR, hLinRoR⟩ := hRoR mR hRm
  obtain ⟨limbsPtr, tmpPtr, hmAr⟩ :=
    vkAlgArenaAt_open (fperm% hmEq0 : (VkAlgArenaAt arenaPtr st ⋆ _) m)
  obtain ⟨numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    hN1, hN2, hP1, hP2, hB1, hB2, hR1, hR2, hmScr⟩ :=
    vk_cert_scr_open (fperm% hmAr : (VkAlgScratchAt scrPtr ⋆ _) m)
  have hScrRo0 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmScr)
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hNCap64 := vkAlg_bv64_ofNat_toNat (n := nCap) (by omega)
  have hPCap64 := vkAlg_bv64_ofNat_toNat (n := pCap) (by omega)
  have hBCap64 := vkAlg_bv64_ofNat_toNat (n := bCap) (by omega)
  have hRCap64 := vkAlg_bv64_ofNat_toNat (n := rCap) (by omega)
  have hClose : ∀ {st' : VkAlgArenaState} {cv : Nat} {m' : Mem 64},
      VkHsBaseHeap arenaPtr limbsPtr tmpPtr certOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        nCap pCap bCap rCap cv st' mR m' →
      (VkAlgArenaAt arenaPtr st' ⋆ cell64 certOutPtr (BitVec.ofNat 64 cv) ⋆
       VkAlgScratchAt scrPtr ⋆ R) m' := fun hm' => by
    unfold VkHsBaseHeap at hm'
    have hS := vk_cert_scr_close hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm')
    have hA := vkAlgArenaAt_close
      (fperm% hS : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr _ 16 ⋆ _) _)
    exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hA : (_ ⋆ Eq mR) _))
  obtain ⟨okC0, hmC0⟩ := store_cell64 0#64 (fperm% hmScr : (cell64 certOutPtr oldCert ⋆ _) m)
  have hP12_0 := vkAlg_prefix16_open12 (fperm% hmC0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)
  have hWf : st.Wf := by
    have hL := vk_prefix12_to_limbs (fperm% hP12_0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) _)
    exact (vkAlgArenaLimbsAt_open
      (fperm% hL : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) _)).1
  have hB5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
  have hB6 := vkAlg_bv64_idx32_k (k := 6#64) (c := 192#64)
  have hN2048 := vkAlg_bv64_idx32_k (k := 2048#64) (c := 65536#64)
  have hP22 := vkAlg_bv64_idx32_k (k := 22#64) (c := 704#64)
  have hN2687 := vkAlg_bv64_idx32_k (k := 2687#64) (c := 85984#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hmP12Hide : VkAlgHide _ := ⟨hP12_0⟩
  clear hm0 hmEq0 hmAr hmScr hmC0 hP12_0
  fguard; fguard; fguard; fguard; fguard
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.1; fguard
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.1; fguard
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.1; fguard
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; fguard
  fsteps_straight; apply vkAlg_wp_store64_imm okC0; fsteps_straight
  rename_i uCmpPtr bsU _ hLenU mU0 hmU0 doneU hdoneU
  obtain ⟨okU0, hmU⟩ := vk_stack8_enter0 hLenU hmP12Hide.val hmU0
  have hmUHide : VkAlgHide _ := ⟨hmU⟩; clear hmU hmU0 hmP12Hide
  apply vkAlg_wp_store64_imm okU0; fsteps_straight
  apply wp_call_of_spec; apply hRatCmp; dsimp only [vals, Arg.val, brepVkAlgRatCmpSpec]
  refine ⟨limbsPtr, tmpPtr, st, u0, u1, 0#64, _, hU0N, hU0D, hU1N, hU1D, fperm% hmUHide.val,
    fun mF hmF => ⟨vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.1,
      vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.2⟩, ?_⟩
  intro rc1 st1 m1 hRc1 hWf1 hExt1 h1Ok h1Err
  fguard => hNe1 hEq1
  · fsteps_straight
    exact vk_stack8_exit (fperm% (h1Err hNe1) : (cell64 uCmpPtr 0#64 ⋆ _) m1) fun m' hm' =>
      hQ rc1 0 st1 m' (vkAlg_statusOk_of_135 hRc1) hWf1 hExt1
        ⟨Nat.zero_le 1, hClose (fperm% (vkAlg_prefix16_close12 (fperm% hm')))⟩
  obtain ⟨hU0DPos, hU0DNeg, hU1DPos, hU1DNeg, hm1⟩ := h1Ok hEq1
  have hm1_16 := vkAlg_prefix16_close12 (fperm% hm1)
  have hLdUcmp := loadVal_cell64 (fperm% hm1_16 : (cell64 uCmpPtr _ ⋆ _) m1)
  have hLinRo1 := vkAlgLinHalfRoAt_lift (fperm% hm1_16 : (_ ⋆ Eq mR) m1) hLinRoR
  have hm1Hide : VkAlgHide _ := ⟨hm1_16⟩; clear hm1 hm1_16
  fsteps_straight; apply vkAlg_wp_load64 hLdUcmp; fguard => _ _
  · fsteps_straight
    exact vk_stack8_exit (fperm% hm1Hide.val : (cell64 uCmpPtr _ ⋆ _) m1) fun m' hm' =>
      hQ 3#64 0 st1 m' vkAlg_statusOk_3 hWf1 hExt1 ⟨Nat.zero_le 1, hClose (fperm% hm')⟩
  fsteps_straight
  apply wp_join_group (ts := []) (P := fun () mJ => mJ = m1)
  · rintro _Ja ⟨⟩ mJa rfl
    have hScrRo1 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm1Hide.val)
    obtain ⟨of0, of1, of2, of3, hmF0⟩ := vkAlgPoly2BufSlot_init4_steps (hdrPtr := bivsPtr + 160#64)
      (bufPtr := numsPtr + 65536#64) (su := 13) (by decide)
      (fperm% hm1Hide.val : (VkAlgWordSlots (bivsPtr + 160#64) 4 ⋆
        VkAlgWordSlots (numsPtr + 65536#64) (4 * (vkAlgMaxBivLen * 13)) ⋆ _) mJa)
    have hmF0Hide : VkAlgHide _ := ⟨hmF0⟩; clear hmF0
    fsteps_straight; apply vkAlg_wp_load64 hScrRo1.2.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_straight; apply vkAlg_wp_load64 hScrRo1.2.2.2.2.2.2.2.2.1
    fsteps_straight; rw [hB5, hN2048]; apply vkAlg_wp_store64 of0
    fsteps_straight; apply vkAlg_wp_store64_imm of1
    fsteps_straight; apply vkAlg_wp_store64_imm of2
    fsteps_straight; apply vkAlg_wp_store64_imm of3; fsteps_straight
    have hGridIn1 := vkAlgPoly2GridInArena_extends hWf hWf1 hExt1 hGridIn
    apply wp_call_of_spec; apply hVsf; dsimp only [vals, Arg.val, brepVkAlgPoly2VSquarefreeSpec]
    by_cases hNullF : arenaPtr = 0#64 ∨ segPtr = 0#64 ∨ bivsPtr + 160#64 = 0#64 ∨ scrPtr = 0#64
    · refine Or.inl ⟨hNullF, ?_⟩
      fguard; fsteps_straight
      exact vk_stack8_exit (fperm% hmF0Hide.val : (cell64 uCmpPtr _ ⋆ _) _) fun m' hm' =>
        hQ 3#64 0 st1 m' vkAlg_statusOk_3 hWf1 hExt1 ⟨Nat.zero_le 1,
          hClose (fperm% (vkAlgPoly2BufSlot_to_words (fperm% hm' :
            (VkAlgPoly2BufSlot (bivsPtr + 160#64) _ _ ⋆ _) m')))⟩
    refine Or.inr ⟨fun h => hNullF (Or.inl h), fun h => hNullF (Or.inr (Or.inl h)),
      fun h => hNullF (Or.inr (Or.inr (Or.inl h))), fun h => hNullF (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, numsPtr + 65536#64, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, lu, lv, su, 13, st1, grid, _, hGridIn1, fperm% hmF0Hide.val,
      fun mF hmF => ⟨(vkAlgCurveSegRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR).1,
        vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF)⟩, ?_⟩
    intro rc2 st2 m2 hRc2 hWf2 hExt2 h2Ok h2Err
    have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
    fguard => hNe2 hEq2
    · fsteps_straight
      exact vk_stack8_exit (fperm% (h2Err hNe2) : (cell64 uCmpPtr _ ⋆ _) m2) fun m' hm' =>
        hQ rc2 0 st2 m' hRc2 hWf2 hExt02 ⟨Nat.zero_le 1,
          hClose (fperm% (vkAlgPoly2BufSlot_to_words (fperm% hm' :
            (VkAlgPoly2BufSlot (bivsPtr + 160#64) _ _ ⋆ _) m')))⟩
    obtain ⟨luF, lvF, hm2⟩ := h2Ok hEq2
    obtain ⟨hLuF, hSuF, hLvF, gridF, hGFLen, hGFIn, hm2Fo⟩ := vk_poly2BufAt_open
      (fperm% hm2 : (VkAlgPoly2BufAt (bivsPtr + 160#64) (numsPtr + 65536#64) 13 st2 luF lvF ⋆ _) m2)
    rcases vk_poly2Buf_parts_to_ro hLuF hSuF hLvF hGFLen (fperm% hm2Fo) with
      ⟨_, _, _, _, _, _, _, hLdFsfLv, _, _⟩
    have hScrRo2 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm2Fo)
    have hCloseF : ∀ {stE : VkAlgArenaState} {cv : Nat} {mE : Mem 64},
        VkHsFsfHeap arenaPtr limbsPtr tmpPtr certOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
          nCap pCap bCap rCap luF lvF cv stE gridF mR mE →
        (VkAlgArenaAt arenaPtr stE ⋆ cell64 certOutPtr (BitVec.ofNat 64 cv) ⋆
         VkAlgScratchAt scrPtr ⋆ R) mE := fun hmE => by
      unfold VkHsFsfHeap at hmE
      exact hClose (by
        unfold VkHsBaseHeap; exact fperm% (vk_poly2Buf_parts_to_words hLvF hGFLen (fperm% hmE)))
    have hm2Hide : VkAlgHide _ := ⟨hm2Fo⟩; clear hm2 hm2Fo
    fsteps_straight; apply vkAlg_wp_load64 hLdFsfLv; fguard => _ _
    · fsteps_straight
      exact vk_stack8_exit (fperm% hm2Hide.val : (cell64 uCmpPtr _ ⋆ _) m2) fun m' hm' =>
        hQ 1#64 0 st2 m' vkAlg_statusOk_1 hWf2 hExt02 ⟨Nat.zero_le 1, hCloseF (fperm% hm')⟩
    obtain ⟨ol0, ol2, ol1, hmL0⟩ := vkAlgPoly1BufSlot_init3_steps (hdrPtr := polysPtr + 704#64)
      (bufPtr := numsPtr + 85984#64) (cap := 33) (by decide)
      (fperm% hm2Hide.val : (VkAlgWordSlots (polysPtr + 704#64) 4 ⋆
        VkAlgWordSlots (numsPtr + 85984#64) (4 * 33) ⋆ _) m2)
    have hmL0Hide : VkAlgHide _ := ⟨hmL0⟩; clear hmL0 hm2Hide
    fsteps_straight; apply vkAlg_wp_load64 hScrRo2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_straight; apply vkAlg_wp_load64 hScrRo2.2.2.2.2.2.2.2.2.1
    fsteps_straight; rw [hP22, hN2687]; apply vkAlg_wp_store64 ol0
    fsteps_straight; apply vkAlg_wp_store64_imm ol2
    fsteps_straight; apply vkAlg_wp_store64_imm ol1; fsteps_straight
    rename_i sLcPtr bsS _ hLenS mS0 hmS0 doneS hdoneS
    obtain ⟨okS0, hmS⟩ := vk_stack8_enter0 hLenS hmL0Hide.val hmS0
    apply vkAlg_wp_store64_imm okS0; fsteps_straight
    rename_i pCntPtr bsP _ hLenP mP0 hmP0 doneP hdoneP
    obtain ⟨okP0, hmP⟩ := vk_stack8_enter0 hLenP hmS hmP0
    have hmP12 := vkAlg_prefix16_open12 (fperm% hmP : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)
    have hmPHide : VkAlgHide _ := ⟨hmP12⟩; clear hmS hmS0 hmP hmP12 hmP0 hmL0Hide
    apply vkAlg_wp_store64_imm okP0; fsteps_straight
    apply vk_hs_lcv_loop_wp hEval hSturm hLcV
      (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
      (numsPtr := numsPtr) (ratsPtr := ratsPtr)
      (sLcPtr := sLcPtr) (pCntPtr := pCntPtr)
      (F := VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
        VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
        cell64 certOutPtr 0#64 ⋆
        VkAlgWordSlots (numsPtr + 65536#64 + BitVec.ofNat 64 (32 * (lvF * 13)))
          (4 * ((vkAlgMaxBivLen - lvF) * 13)) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2217)) (4 * 169) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
        VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
        VkAlgWordSlots bivsPtr (4 * 2) ⋆
        VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 6)) 4 ⋆
        VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆
        cell64 uCmpPtr (BitVec.ofInt 64 (vkAlgRatCmp (u0.toRat st.limbs) (u1.toRat st.limbs))))
      hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2
      hWf hWf2 hExt02 hGridIn hLuF hSuF hLvF hGFLen hGFIn hU0N hU0D hU1N hU1D hSegRoR
      (fperm% hmPHide.val)
      (fun rcE stE mE sLcE pCntE hRcE hWfE hExtE hmE => by
        fsteps_straight
        exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmE) fun m''' hm''' =>
          hQ rcE 0 stE m''' hRcE hWfE hExtE ⟨Nat.zero_le 1,
            hCloseF (by
              unfold VkHsFsfHeap
              exact fperm% (vkAlgPoly1BufSlot_to_words (fperm%
                (vkAlg_prefix16_close12 (fperm% hm''')))))⟩)
    intro st5 sLcV pCntV m5 hWf5 hExt25 hm5
    have hExt05 := vkAlgArenaExtends_trans hExt02 hExt25
    have hm5Limbs := vk_prefix12_to_limbs (fperm% hm5 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m5)
    obtain ⟨_, hmAr5⟩ := vkAlgArenaLimbsAt_open
      (fperm% hm5Limbs : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st5 ⋆ _) m5)
    obtain ⟨_, hLdALen5, _, hLdTmp5⟩ :=
      vkAlg_arena_hdr_loads (fperm% hmAr5 : (array64 arenaPtr _ ⋆ _) m5)
    have hLinRo5 := vkAlgLinHalfRoAt_lift (fperm% hm5Limbs : (_ ⋆ Eq mR) m5) hLinRoR
    have hClose5 : ∀ {stE : VkAlgArenaState} {cv : Nat} {mE : Mem 64},
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 48 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 certOutPtr (BitVec.ofNat 64 cv) ⋆
         VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
         VkAlgWordSlots numsPtr (4 * 1710) ⋆
         array64 (bivsPtr + 160#64)
         [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
         VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
         VkAlgWordSlots (numsPtr + 65536#64 + BitVec.ofNat 64 (32 * (lvF * 13)))
           (4 * ((vkAlgMaxBivLen - lvF) * 13)) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2217)) (4 * 169) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
         VkAlgPoly1BufSlot (polysPtr + 704#64) (numsPtr + 85984#64) 33 ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
         VkAlgWordSlots polysPtr (4 * 22) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
         VkAlgWordSlots bivsPtr (4 * 2) ⋆
         VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 6)) 4 ⋆
         VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) mE →
        (VkAlgArenaAt arenaPtr stE ⋆ cell64 certOutPtr (BitVec.ofNat 64 cv) ⋆
         VkAlgScratchAt scrPtr ⋆ R) mE := fun hmE =>
      hCloseF (fperm% (vkAlgPoly1BufSlot_to_words (fperm%
        (vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hmE)))))))
    have hm5Hide : VkAlgHide _ := ⟨hm5Limbs⟩; clear hm5 hm5Limbs hmAr5
    fsteps_straight; apply vkAlg_wp_load64 hLdTmp5
    fsteps_straight; apply vkAlg_wp_load64_add hLinRo5.2.1.2.2.2.2.2.1; fguard => _ hBLenNe0
    · -- Vertical half-space lin->b.len == 0
      obtain ⟨hLinA5, _⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hLinA
      obtain ⟨hLinC5, _⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hLinC
      obtain ⟨hU0N5, _⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hU0N
      obtain ⟨hU0D5, _⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hU0D
      have hRoU0D : VkAlgNumRoAt (segPtr + 64#64) u0.den mR := by
        rw [show (64#64 : BitVec 64) = 32#64 + 32#64 from rfl, ← BitVec.add_assoc]
        exact hSegRoR.2.1.2
      have hRoU1D : VkAlgNumRoAt (segPtr + 128#64) u1.den mR := by
        rw [show (128#64 : BitVec 64) = 96#64 + 32#64 from rfl, ← BitVec.add_assoc]
        exact hSegRoR.2.2.2
      apply vk_hs_vert_step_wp hAdd hMul (offNum := 32#64) (offDen := 64#64)
        hWf5 hLinA5 hLinC5 hU0N5 hU0D5 hLinRoR.1 hLinRoR.2.2 hSegRoR.2.1.1 hRoU0D
        (fun rcE stE mE hRcE _ hWfE hExtE hmE => by
          fsteps_straight
          exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmE) fun m''' hm''' =>
            hQ rcE 0 stE m''' (vkAlg_statusOk_of_15 hRcE) hWfE
              (vkAlgArenaExtends_trans hExt05 hExtE) ⟨Nat.zero_le 1, hClose5 (fperm% hm''')⟩)
        (fperm% hm5Hide.val)
      intro stC tc0 mC hWfC hExt5C hTc0Ro hmC
      have hExt0C := vkAlgArenaExtends_trans hExt05 hExt5C
      have hmCHide : VkAlgHide _ := ⟨hmC⟩; clear hmC
      fsteps_straight
      apply wp_join_group (ts := []) (P := fun () mJ => mJ = mC)
      · rintro _Jc ⟨⟩ _ rfl
        obtain ⟨hLinAC, _⟩ := vkAlgNumInArena_extends hWf hWfC hExt0C hLinA
        obtain ⟨hLinCC, _⟩ := vkAlgNumInArena_extends hWf hWfC hExt0C hLinC
        obtain ⟨hU1NC, _⟩ := vkAlgNumInArena_extends hWf hWfC hExt0C hU1N
        obtain ⟨hU1DC, _⟩ := vkAlgNumInArena_extends hWf hWfC hExt0C hU1D
        apply vk_hs_vert_step_wp hAdd hMul (offNum := 96#64) (offDen := 128#64)
          hWfC hLinAC hLinCC hU1NC hU1DC hLinRoR.1 hLinRoR.2.2 hSegRoR.2.2.1 hRoU1D
          (fun rcE stE mE hRcE _ hWfE hExtE hmE => by
            fsteps_straight
            exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmE) fun m''' hm''' =>
              hQ rcE 0 stE m''' (vkAlg_statusOk_of_15 hRcE) hWfE
                (vkAlgArenaExtends_trans hExt0C hExtE) ⟨Nat.zero_le 1, hClose5 (fperm% hm''')⟩)
          (fperm% hmCHide.val)
        intro stF tc1 mF hWfF hExtCF hTc1Ro hmF
        have hExt0F := vkAlgArenaExtends_trans hExt0C hExtCF
        have hmFHide : VkAlgHide _ := ⟨hmF⟩; clear hmF
        fsteps_straight
        apply wp_join_group (ts := []) (P := fun () mJ => mJ = mF)
        · rintro _Jf ⟨⟩ mJf rfl
          obtain ⟨ok1, hm1⟩ := store_cell64 1#64
            (fperm% hmFHide.val : (cell64 certOutPtr 0#64 ⋆ _) mJf)
          fsteps_straight; apply vkAlg_wp_store64_imm ok1; fsteps_straight
          exact vk_stack8_exit3 hdoneU hdoneS (fperm% hm1) fun m''' hm''' =>
            hQ 1#64 1 stF m''' vkAlg_statusOk_1 hWfF hExt0F ⟨Nat.le_refl 1, hClose5 (fperm% hm''')⟩
        intro Jf hJf
        fsteps_straight; rw [hI14]; apply vkAlg_wp_load64 hTc1Ro.2.2.2.2.2.1; fguard => _ _
        · fsteps_straight; rw [hI14]; apply vkAlg_wp_load64 hTc1Ro.2.2.2.2.2.2.1; fguard => _ _
          · fsteps_straight
            exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmFHide.val) fun m''' hm''' =>
              hQ 1#64 0 stF m''' vkAlg_statusOk_1 hWfF hExt0F
                ⟨Nat.zero_le 1, hClose5 (fperm% hm''')⟩
          · fsteps_straight; exact hJf () mF rfl
        · fsteps_straight; exact hJf () mF rfl
      intro Jc hJc
      fsteps_straight; rw [hI14]; apply vkAlg_wp_load64 hTc0Ro.2.2.2.2.2.1; fguard => _ _
      · fsteps_straight; rw [hI14]; apply vkAlg_wp_load64 hTc0Ro.2.2.2.2.2.2.1; fguard => _ _
        · fsteps_straight
          exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmCHide.val) fun m''' hm''' =>
            hQ 1#64 0 stC m''' vkAlg_statusOk_1 hWfC hExt0C ⟨Nat.zero_le 1, hClose5 (fperm% hm''')⟩
        · fsteps_straight; exact hJc () mC rfl
      · fsteps_straight; exact hJc () mC rfl
    · -- Non-vertical half-space lin->b.len != 0
      have hLinBPos : 0 < lin.b.len := vkAlg_bv64_ne0_pos hBLenNe0
      have hScrRo5 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm5Hide.val)
      fsteps_straight; apply vkAlg_wp_load64 hScrRo5.2.2.2.2.2.2.2.2.2.2.2.2.1
      fsteps_straight; rw [hB6]
      apply vk_hs_linp_init_wp hCopy hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 hWf5 hLinRoR
      · exact fperm% hm5Hide.val
      intro mC4 hmC4
      have hLinRoC4 := vkAlgLinHalfRoAt_lift (fperm% hmC4 : (_ ⋆ Eq mR) mC4) hLinRoR
      have hmC4Hide : VkAlgHide _ := ⟨hmC4⟩; clear hmC4
      let z0N : VkAlgNumModel := ⟨st5.len, 0, 0, 0⟩
      obtain ⟨hLinA5, _⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hLinA
      obtain ⟨hLinB5, _⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hLinB
      obtain ⟨hLinC5, _⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hLinC
      have hZ0In5 : VkAlgNumInArena st5 z0N := vk_numInArena_zero hWf5 (Nat.le_refl _)
      apply wp_join_group (ts := []) (P := fun () mLp =>
        ∃ (lu2 su2 : Nat) (g2 : List VkAlgNumModel) (uCmpV sLcV : BitVec 64),
          lu2 ≤ su2 ∧ su2 ≤ 2 ∧ g2.length = 2 * su2 ∧ VkAlgPoly2GridInArena st5 lu2 2 su2 g2 ∧
          VkHsLpHeap arenaPtr limbsPtr tmpPtr certOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
            uCmpPtr sLcPtr pCntPtr nCap pCap bCap rCap luF lvF lu2 su2 st5 gridF g2
            uCmpV sLcV pCntV mR mLp)
      · rintro _Jlp ⟨⟩ mLp ⟨lu2, su2, g2, uCmpV, sLcV, hLu2, hSu2, hG2Len, hG2In, hmLp⟩
        have hGFIn5 := vkAlgPoly2GridInArena_extends hWf2 hWf5 hExt25 hGFIn
        exact vk_hs_res_tail_wp hEval hSturm hDerivUv hResV hFib hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2
          hWf hWf5 hExt05 hLuF hSuF hLvF hGFLen hGFIn5 hLu2 hSu2 hG2Len hG2In
          hU0N hU0D hU0DPos hU0DNeg hU1N hU1D hU1DPos hU1DNeg hLinA hLinB hLinC hLinBPos
          hSegRoR hLinRoR
          (fun rcE cvE stE mE _ _ _ hRcE hCvE hWfE hExtE hmE => by
            fsteps_straight
            exact vk_stack8_exit3 hdoneU hdoneS (fperm% hmE) fun m''' hm''' =>
              hQ rcE cvE stE m''' hRcE hWfE hExtE ⟨hCvE, hCloseF (fperm% hm''')⟩)
          hmLp
      intro Jlp hJlp
      fsteps_straight; apply vkAlg_wp_load64 hLinRoC4.1.2.2.2.2.2.1; fguard => _ _
      · exact vk_hs_linp_a0_wp hCopy (z0N := z0N) hLinRoR (fperm% hmC4Hide.val) fun mB2 hmB2 => by
          fsteps_straight; apply hJlp
          exact ⟨1, 1, [{ lin.c with pad := 0 }, { lin.b with pad := 0 }], _, _,
            by decide, by decide, rfl,
            vkAlgPoly2GridInArena_of_forall fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact vkAlgNumInArena_zeroPad hLinC5
              · exact vkAlgNumInArena_zeroPad hLinB5,
            fperm% hmB2⟩
      · have hmPk4 := vk_cert_linp_pack4 (fperm% hmC4Hide.val :
          (VkAlgNumAt (numsPtr + 70944#64) _ ⋆ VkAlgNumAt (numsPtr + 70944#64 + 32#64) _ ⋆
           VkAlgNumAt (numsPtr + 70944#64 + 64#64) _ ⋆ VkAlgNumAt (numsPtr + 70944#64 + 96#64) _ ⋆
           VkAlgWordSlots (numsPtr + 70944#64 + 128#64) (4 * 165) ⋆ _) _)
        fsteps_straight; apply hJlp
        exact ⟨2, 2,
          [{ lin.c with pad := 0 }, { lin.a with pad := 0 }, { lin.b with pad := 0 }, z0N],
          _, _, by decide, by decide, rfl,
          vkAlgPoly2GridInArena_of_forall fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact vkAlgNumInArena_zeroPad hLinC5
            · exact vkAlgNumInArena_zeroPad hLinA5
            · exact vkAlgNumInArena_zeroPad hLinB5
            · exact hZ0In5,
          fperm% hmPk4⟩
  intro Ja hJa
  fsteps_straight; apply vkAlg_wp_load64 hLinRo1.1.2.2.2.2.2.1; fguard => _ _
  · fsteps_straight; apply vkAlg_wp_load64_add hLinRo1.2.1.2.2.2.2.2.1; fguard => _ _
    · fsteps_straight
      exact vk_stack8_exit (fperm% hm1Hide.val : (cell64 uCmpPtr _ ⋆ _) m1) fun m' hm' =>
        hQ 3#64 0 st1 m' vkAlg_statusOk_3 hWf1 hExt1 ⟨Nat.zero_le 1, hClose (fperm% hm')⟩
    · fsteps_straight; exact hJa () m1 rfl
  · fsteps_straight; exact hJa () m1 rfl

#assert_std3 brep_vkalg_cert_curve_in_halfspace_wp

end LeanQbe.T.Examples.BRep.Proofs
