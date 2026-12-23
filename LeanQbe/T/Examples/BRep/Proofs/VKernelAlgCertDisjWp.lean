/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRealHelpers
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
# Layer 3 Algebraic-Curve-Disjointness Certifier WP (`BRep/Proofs/VKernelAlgCertDisjWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proof:
* `brep_vkalg_check_alg_curves_disjoint_wp` (fn 23)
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

private theorem vk_cd_rng_ptrs_ne (p : BitVec 64) : p ≠ p + 64#64 := by
  intro h; have h1 := congrArg (· - p) h
  rw [BitVec.sub_self, BitVec.add_comm, BitVec.add_sub_cancel] at h1
  exact absurd h1 (by decide)

private theorem vk_cd_poly2BufGridAt_open {p cPtr : BitVec 64} {su lu lv : Nat}
    {st : VkAlgArenaState} {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufGridAt p cPtr su st lu lv grid ⋆ R) m) :
    lu ≤ su ∧ su ≤ vkAlgMaxBivLen ∧ lv ≤ vkAlgMaxBivLen ∧
    grid.length = lv * su ∧ VkAlgPoly2GridInArena st lu lv su grid ∧
    (array64 p [cPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 su] ⋆
     VkAlgNumArrayAt cPtr grid ⋆
     VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * (lv * su)))
       (4 * ((vkAlgMaxBivLen - lv) * su)) ⋆ R) m := by
  obtain ⟨mA, mR, hu, hdj, ⟨h1, h2, h3, hgl, hin, hB⟩, hR⟩ := sep_iff.mp hm
  exact ⟨h1, h2, h3, hgl, hin, fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hB, hR⟩)⟩

private theorem vk_cd_norm_ne_of_top_pos {st : VkAlgArenaState} {cs : List VkAlgNumModel}
    (hIn : ∀ n ∈ cs, VkAlgNumInArena st n) (hne : cs ≠ [])
    (hTop : 0 < (cs[cs.length - 1]'(by
      cases cs with | nil => exact absurd rfl hne | cons _ _ => simp)).len) :
    vkAlgPoly1Norm (cs.map (vkAlgNumVal st.limbs)) ≠ [] := by
  intro h0
  have hIdx : cs.length - 1 < cs.length := by
    cases cs with | nil => exact absurd rfl hne | cons _ _ => simp
  have hAt := congrArg (fun l => l.getD (cs.length - 1) 0) h0
  rw [vkAlgPoly1Norm_getD, List.getD_nil, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hIdx]), Option.getD_some, List.getElem_map] at hAt
  have hWf := (hIn _ (List.getElem_mem hIdx)).2
  rcases (show (cs[cs.length - 1]'hIdx).neg = 0 ∨ (cs[cs.length - 1]'hIdx).neg = 1 by
    have := hWf.2.2.1; omega) with hn | hn
  · exact absurd hAt (Int.ne_of_gt ((vkAlgNumVal_gt_zero_iff hWf).mpr ⟨hTop, hn⟩))
  · exact absurd hAt (Int.ne_of_lt ((vkAlgNumVal_lt_zero_iff hWf).mpr ⟨hTop, hn⟩))

private theorem vk_cd_curvesDisjoint_of_eq {f1 f2 g1 g2 : VkAlgPoly2} {uL uR : CReal}
    (hf : vkAlgPoly2Eq f1 f2) (hg : vkAlgPoly2Eq g1 g2)
    (hD : vkAlgCurvesDisjointOn f1 g1 uL uR) :
    vkAlgCurvesDisjointOn f2 g2 uL uR := fun u v huL huR ⟨h2f, h2g⟩ =>
  hD u v huL huR ⟨(vkAlgPoly2Eq_evalReal hf u v).trans h2f,
    (vkAlgPoly2Eq_evalReal hg u v).trans h2g⟩

private theorem vk_cd_disjoint_sound {fP gP : VkAlgPoly2} {lu1 lv1 lu2 lv2 : Nat}
    {fsfP gsfP : VkAlgPoly2} {luF lvF luG lvG : Nat} {uLR uRR : CReal}
    (hLvF2 : 2 ≤ lvF) (hLvG2 : 2 ≤ lvG)
    (hFLen : fsfP.length = lvF) (hGLen : gsfP.length = lvG)
    (hVsfF : vkAlgPoly2VSqfreeRel fP fsfP lu1 lv1 luF lvF)
    (hVsfG : vkAlgPoly2VSqfreeRel gP gsfP lu2 lv2 luG lvG)
    (hDisjSf : vkAlgCurvesDisjointOn fsfP gsfP uLR uRR) :
    (vkAlgPoly2IsVSqfree fP → vkAlgPoly2IsVSqfree gP → vkAlgCurvesDisjointOn fP gP uLR uRR) ∧
    ∃ (fsfP' gsfP' : VkAlgPoly2) (lu1' lv1' lu2' lv2' : Nat),
      fsfP'.length = lv1' ∧ gsfP'.length = lv2' ∧
      vkAlgPoly2VSqfreeRel fP fsfP' lu1 lv1 lu1' lv1' ∧
      vkAlgPoly2VSqfreeRel gP gsfP' lu2 lv2 lu2' lv2' ∧
      vkAlgCurvesDisjointOn fsfP' gsfP' uLR uRR := by
  refine ⟨fun hsfF hsfG => ?_, fsfP, gsfP, luF, lvF, luG, lvG, hFLen, hGLen, hVsfF, hVsfG, hDisjSf⟩
  have h1 : 0 < lu1 ∧ 0 < lv1 := by
    by_cases h0 : lu1 = 0 ∨ lv1 = 0
    · have := (hVsfF.1 h0).2; omega
    · omega
  have h2 : 0 < lu2 ∧ 0 < lv2 := by
    by_cases h0 : lu2 = 0 ∨ lv2 = 0
    · have := (hVsfG.1 h0).2; omega
    · omega
  exact vk_cd_curvesDisjoint_of_eq (hVsfF.2.1 h1.1 h1.2 hsfF).2.2
    (hVsfG.2.1 h2.1 h2.2 hsfG).2.2 hDisjSf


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

private theorem vk_disj_ucont_carve {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
           VkAlgWordSlots polysPtr (4 * 22) ⋆ R) m) :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 82816#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 83872#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 84928#64) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * 7) ⋆
     VkAlgWordSlots (polysPtr + 608#64) 4 ⋆
     VkAlgWordSlots (polysPtr + 640#64) 4 ⋆
     VkAlgWordSlots (polysPtr + 672#64) 4 ⋆ R) m := by
  have hn1 := vkAlgWordSlots_split_sep (4 * 33) (by decide)
    (fperm% hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆ _) m)
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (32 * 2555) + BitVec.ofNat 64 (8 * (4 * 33)) =
    82816#64 by decide, show 4 * 132 - 4 * 33 = 4 * 99 by decide] at hn1
  have hn2 := vkAlgWordSlots_split_sep (4 * 33) (by decide)
    (fperm% hn1 : (VkAlgWordSlots (numsPtr + 82816#64) (4 * 99) ⋆ _) m)
  rw [BitVec.add_assoc, show (82816#64 : BitVec 64) + BitVec.ofNat 64 (8 * (4 * 33)) =
    83872#64 by decide, show 4 * 99 - 4 * 33 = 4 * 66 by decide] at hn2
  have hn3 := vkAlgWordSlots_split_sep (4 * 33) (by decide)
    (fperm% hn2 : (VkAlgWordSlots (numsPtr + 83872#64) (4 * 66) ⋆ _) m)
  rw [BitVec.add_assoc, show (83872#64 : BitVec 64) + BitVec.ofNat 64 (8 * (4 * 33)) =
    84928#64 by decide, show 4 * 66 - 4 * 33 = 4 * 33 by decide] at hn3
  have hp1 := vkAlgWordSlots_split_sep (4 * 12) (by decide)
    (fperm% hn3 : (VkAlgWordSlots polysPtr (4 * 22) ⋆ _) m)
  rw [show 8 * (4 * 12) = 32 * 12 by decide, show 4 * 22 - 4 * 12 = 4 * 10 by decide] at hp1
  have hp2 := vkAlgWordSlots_split_sep (4 * 7) (by decide)
    (fperm% hp1 : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * 10) ⋆ _) m)
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (32 * 12) + BitVec.ofNat 64 (8 * (4 * 7)) =
    608#64 by decide, show 4 * 10 - 4 * 7 = 4 * 3 by decide] at hp2
  have hp3 := vkAlgWordSlots_split_sep 4 (by decide)
    (fperm% hp2 : (VkAlgWordSlots (polysPtr + 608#64) (4 * 3) ⋆ _) m)
  rw [BitVec.add_assoc, show (608#64 : BitVec 64) + BitVec.ofNat 64 (8 * 4) =
    640#64 by decide, show 4 * 3 - 4 = 8 by decide] at hp3
  have hp4 := vkAlgWordSlots_split_sep 4 (by decide)
    (fperm% hp3 : (VkAlgWordSlots (polysPtr + 640#64) 8 ⋆ _) m)
  rw [BitVec.add_assoc, show (640#64 : BitVec 64) + BitVec.ofNat 64 (8 * 4) =
    672#64 by decide, show 8 - 4 = 4 by decide] at hp4
  exact fperm% hp4

private theorem vk_disj_ucont_uncarve {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + 82816#64) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + 83872#64) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + 84928#64) (4 * 33) ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * 7) ⋆
           VkAlgWordSlots (polysPtr + 608#64) 4 ⋆
           VkAlgWordSlots (polysPtr + 640#64) 4 ⋆
           VkAlgWordSlots (polysPtr + 672#64) 4 ⋆ R) m) :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
     VkAlgWordSlots polysPtr (4 * 22) ⋆ R) m := by
  have hp4 := vkAlgWordSlots_join_sep (base := polysPtr + 640#64) (n := 8) 4 (by decide)
    (by rw [BitVec.add_assoc, show (640#64 : BitVec 64) + BitVec.ofNat 64 (8 * 4) =
          672#64 by decide, show 8 - 4 = 4 by decide]; exact fperm% hm)
  have hp3 := vkAlgWordSlots_join_sep (base := polysPtr + 608#64) (n := 4 * 3) 4 (by decide)
    (by rw [BitVec.add_assoc, show (608#64 : BitVec 64) + BitVec.ofNat 64 (8 * 4) =
          640#64 by decide, show 4 * 3 - 4 = 8 by decide]; exact fperm% hp4)
  have hp2 := vkAlgWordSlots_join_sep (base := polysPtr + BitVec.ofNat 64 (32 * 12))
    (n := 4 * 10) (4 * 7) (by decide)
    (by rw [BitVec.add_assoc, show BitVec.ofNat 64 (32 * 12) + BitVec.ofNat 64 (8 * (4 * 7)) =
          608#64 by decide, show 4 * 10 - 4 * 7 = 4 * 3 by decide]; exact fperm% hp3)
  have hp1 := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * 22) (4 * 12) (by decide)
    (by rw [show 8 * (4 * 12) = 32 * 12 by decide, show 4 * 22 - 4 * 12 = 4 * 10 by decide]
        exact fperm% hp2)
  have hn3 := vkAlgWordSlots_join_sep (base := numsPtr + 83872#64) (n := 4 * 66) (4 * 33)
    (by decide)
    (by rw [BitVec.add_assoc, show (83872#64 : BitVec 64) + BitVec.ofNat 64 (8 * (4 * 33)) =
          84928#64 by decide, show 4 * 66 - 4 * 33 = 4 * 33 by decide]; exact fperm% hp1)
  have hn2 := vkAlgWordSlots_join_sep (base := numsPtr + 82816#64) (n := 4 * 99) (4 * 33)
    (by decide)
    (by rw [BitVec.add_assoc, show (82816#64 : BitVec 64) + BitVec.ofNat 64 (8 * (4 * 33)) =
          83872#64 by decide, show 4 * 99 - 4 * 33 = 4 * 66 by decide]; exact fperm% hn3)
  have hn1 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 2555))
    (n := 4 * 132) (4 * 33) (by decide)
    (by rw [BitVec.add_assoc, show BitVec.ofNat 64 (32 * 2555) + BitVec.ofNat 64 (8 * (4 * 33)) =
          82816#64 by decide, show 4 * 132 - 4 * 33 = 4 * 99 by decide]; exact fperm% hn2)
  exact fperm% hn1

private theorem vk_disj_gcd_carve {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) (4 * 1545) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 5)) (4 * 7) ⋆ R) m := by
  have hn := vkAlgWordSlots_split_sep (4 * 165) (by decide)
    (fperm% hm : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ _) m)
  rw [show 8 * (4 * 165) = 32 * 165 by decide, show 4 * 1710 - 4 * 165 = 4 * 1545 by decide] at hn
  have hp := vkAlgWordSlots_split_sep (4 * 5) (by decide)
    (fperm% hn : (VkAlgWordSlots polysPtr (4 * 12) ⋆ _) m)
  rw [show 8 * (4 * 5) = 32 * 5 by decide, show 4 * 12 - 4 * 5 = 4 * 7 by decide] at hp
  exact fperm% hp

private theorem vk_disj_gcd_uncarve {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) (4 * 1545) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 5)) (4 * 7) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m := by
  have hn := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 1710) (4 * 165) (by decide)
    (by rw [show 8 * (4 * 165) = 32 * 165 by decide,
          show 4 * 1710 - 4 * 165 = 4 * 1545 by decide]; exact fperm% hm)
  have hp := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * 12) (4 * 5) (by decide)
    (by rw [show 8 * (4 * 5) = 32 * 5 by decide, show 4 * 12 - 4 * 5 = 4 * 7 by decide]
        exact fperm% hn)
  exact fperm% hp

private theorem vk_disj_sturm_carve {numsPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 396) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 396)) (4 * 1314) ⋆ R) m := by
  have hn := vkAlgWordSlots_split_sep (4 * 396) (by decide) hm
  rw [show 8 * (4 * 396) = 32 * 396 by decide, show 4 * 1710 - 4 * 396 = 4 * 1314 by decide] at hn
  exact fperm% hn

private theorem vk_disj_sturm_uncarve {numsPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 396)) (4 * 1314) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 1710) ⋆ R) m := by
  have hn := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 1710) (4 * 396) (by decide)
    (by rw [show 8 * (4 * 396) = 32 * 396 by decide,
          show 4 * 1710 - 4 * 396 = 4 * 1314 by decide]; exact fperm% hm)
  exact fperm% hn

private theorem vk_poly1BufSlot_set_len0 {p cPtr : BitVec 64} {cap : Nat} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot p cPtr cap ⋆ R) m) :
    storeOk m i64 (p + 8#64) ∧
    (VkAlgPoly1BufAt p cPtr cap st [] ⋆ R) (storeMem m i64 (p + 8#64) 0#64) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hCap, oldLen, pad, hS⟩, hR⟩ := sep_iff.mp hm
  have hm0 : (array64 p [cPtr, oldLen, BitVec.ofNat 64 cap, pad] ⋆
      (VkAlgWordSlots cPtr (4 * cap) ⋆ R)) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hS, hR⟩)
  obtain ⟨ok, hm1⟩ := store_array64 0#64 (i := 1) (by simp) hm0
  simp only [List.set_cons_succ, List.set_cons_zero] at hm1
  refine ⟨ok, ?_⟩
  have hNil : (VkAlgNumArrayAt cPtr [] ⋆
      VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * ([] : List VkAlgNumModel).length))
        (4 * (cap - ([] : List VkAlgNumModel).length)) ⋆
      (array64 p [cPtr, 0#64, BitVec.ofNat 64 cap, pad] ⋆ R))
      (storeMem m i64 (p + 8#64) 0#64) := by
    rw [vkAlgNumArrayAt_nil]
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sep]
    exact fperm% hm1
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp (fperm% hNil :
    ((array64 p [cPtr, BitVec.ofNat 64 ([] : List VkAlgNumModel).length,
        BitVec.ofNat 64 cap, pad] ⋆
      VkAlgNumArrayAt cPtr [] ⋆
      VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * ([] : List VkAlgNumModel).length))
        (4 * (cap - ([] : List VkAlgNumModel).length))) ⋆ R) _)
  exact sep_iff.mpr ⟨mA, mB, hu', hdj',
    ⟨Nat.zero_le _, hCap, fun _ h => by simp at h, fun h => by simp at h, pad, hA'⟩, hB'⟩

private theorem vk_poly1Buf_set_len_from_slot {p cPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState}
    {oldLen pad : BitVec 64} {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : cs.length ≤ cap) (hCap : cap ≤ vkAlgMaxPoly1Len)
    (hIn : ∀ n ∈ cs, VkAlgNumInArena st n)
    (hTop : ∀ hp : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len)
    (hm : (array64 p [cPtr, oldLen, BitVec.ofNat 64 cap, pad] ⋆ VkAlgNumArrayAt cPtr cs ⋆
           VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * cs.length))
             (4 * (cap - cs.length)) ⋆ R) m) :
    storeOk m i64 (p + 8#64) ∧
    (VkAlgPoly1BufAt p cPtr cap st cs ⋆ R)
      (storeMem m i64 (p + 8#64) (BitVec.ofNat 64 cs.length)) := by
  obtain ⟨ok, hm1⟩ := store_array64 (BitVec.ofNat 64 cs.length) (i := 1) (by simp)
    (fperm% hm : (array64 p [cPtr, oldLen, BitVec.ofNat 64 cap, pad] ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at hm1
  refine ⟨ok, ?_⟩
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp (fperm% hm1 :
    ((array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
      VkAlgNumArrayAt cPtr cs ⋆
      VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (cap - cs.length))) ⋆ R) _)
  exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hLen, hCap, hIn, hTop, pad, hA'⟩, hB'⟩

private theorem vk_poly1_copy_slot_split {cPtr : BitVec 64} {cap : Nat}
    {done : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLt : done.length < cap)
    (hm : (VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * done.length))
            (4 * (cap - done.length)) ⋆ R) m) :
    (VkAlgNumSlot (cPtr + BitVec.ofNat 64 (32 * done.length)) ⋆
     VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * (done.length + 1)))
       (4 * (cap - (done.length + 1))) ⋆ R) m := by
  have hSp := vkAlgWordSlots_split_sep 4 (by omega) hm
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (32 * done.length) + BitVec.ofNat 64 (8 * 4) =
    BitVec.ofNat 64 (32 * (done.length + 1)) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega,
    show 4 * (cap - done.length) - 4 = 4 * (cap - (done.length + 1)) by omega] at hSp
  unfold VkAlgNumSlot; exact fperm% hSp

private theorem vk_poly1_copy_snoc {cPtr : BitVec 64} {done : List VkAlgNumModel}
    {x : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumArrayAt cPtr done ⋆
           VkAlgNumAt (cPtr + BitVec.ofNat 64 (32 * done.length)) x ⋆ R) m) :
    (VkAlgNumArrayAt cPtr (done ++ [x]) ⋆ R) m :=
  vkAlgNumArrayAt_snoc (fperm% hm)

private theorem vk_disj_poly2_elem_ro {curPtr cPtr : BitVec 64} {lu lv su j rl : Nat}
    {g : List VkAlgNumModel} {mR mF : Mem 64} {F : Mem 64 → Prop}
    (hJ : j < lv) (hRl : rl < lu)
    (hRo : VkAlgPoly2RoAt curPtr lu lv su g mR)
    (hLdCR : loadVal mR i64 curPtr = some cPtr)
    (hm : (F ⋆ Eq mR) mF) :
    let idx := j * su + rl
    idx < g.length ∧
    VkAlgNumRoAt (cPtr + BitVec.ofNat 64 (32 * idx)) (g[idx]'(by
      rcases hRo with ⟨_, h1, _, _, h4, _⟩; rw [h4]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hRl h1) _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right su hJ))) mF := by
  rcases hRo with ⟨cPtr0, hLu, hSu, hLv, hGLen, hLdC0, h1, h2, h3, hArr⟩
  rw [hLdC0] at hLdCR; cases hLdCR
  have hRoF := vkAlgPoly2RoAt_lift hm ⟨cPtr, hLu, hSu, hLv, hGLen, hLdC0, h1, h2, h3, hArr⟩
  rcases hRoF with ⟨cPtr'', _, _, _, _, hLdF, _, _, _, hArrF⟩
  have hLdR' := loadVal_frame (fperm% hm : (Eq mR ⋆ F) mF) hLdC0
  rw [hLdF] at hLdR'; cases hLdR'
  have hIdx : j * su + rl < g.length := by
    rw [hGLen]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hRl hLu) _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right su hJ)
  exact ⟨hIdx, hArrF.2 (j * su + rl) hIdx⟩

private theorem vk_disj_copy_row_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {pvPtr pvBuf curPtr curCPtr j rl : BitVec 64} {luC lvC suC : Nat}
    {stJ : VkAlgArenaState} {gC : List VkAlgNumModel} {F : Mem 64 → Prop} {mR m0 : Mem 64}
    {Q3 : Post [i64]} {X3 : XPost} {kNext : Tup Val [i64] → Expr Val Cont [i64]}
    (hLuC : luC ≤ suC) (hSuC : suC ≤ vkAlgMaxBivLen) (hLvC : lvC ≤ vkAlgMaxBivLen)
    (hGCLen : gC.length = lvC * suC) (hJLtLv : j.toNat < lvC)
    (hRlLe : rl.toNat ≤ luC) (hRlPos : 0 < rl.toNat)
    (hTopPos : 0 < (gC[j.toNat * suC + (rl.toNat - 1)]'(by
      rw [hGCLen]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (show rl.toNat - 1 < suC by omega) _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right suC hJLtLv))).len)
    (hGCInJ : VkAlgPoly2GridInArena stJ luC lvC suC gC)
    (hGCRoR : VkAlgPoly2RoAt curPtr luC lvC suC gC mR)
    (hLdCurCR : loadVal mR i64 curPtr = some curCPtr)
    (hm0 : (VkAlgPoly1BufSlot pvPtr pvBuf 33 ⋆ F ⋆ Eq mR) m0)
    (hCont : ∀ (kFin : Tup Val [i64]) (done : List VkAlgNumModel) (m1 : Mem 64),
      done.length = rl.toNat → (VkAlgPoly1BufAt pvPtr pvBuf 33 stJ done ⋆ F ⋆ Eq mR) m1 →
      wp Γ Q3 X3 (kNext kFin) m1) :
    wp Γ Q3 X3
      (Expr.group (sig := [[i64]])
        (fun Js =>
          Blocks.cons
            (fun (p : Tup Val [i64]) =>
              Expr.let_ (op2 (OpCode.cmp .ult i64 .bool rfl) (Arg.var p.fst) (Arg.var rl))
                fun p_1 =>
              Expr.jnz (Arg.var p_1.fst)
                (Expr.load i64 (Arg.var pvPtr) fun ld =>
                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p_2 =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var ld) (Arg.var p_2.fst)) fun p_3 =>
                 Expr.load i64 (Arg.var curPtr) fun ld_c =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var curPtr) (Arg.imm 24)) fun p_4 =>
                 Expr.load i64 (Arg.var p_4.fst) fun ld_1 =>
                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var j) (Arg.var ld_1)) fun p_5 =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var p_5.fst) (Arg.var p.fst)) fun p_6 =>
                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var p_6.fst) (Arg.imm 32)) fun p_7 =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var ld_c) (Arg.var p_7.fst)) fun p_8 =>
                 Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                   (Arg.var p_3.fst, Arg.var p_8.fst, ()) fun _ =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1)) fun p_9 =>
                 Expr.jump Js.fst (Arg.var p_9.fst, ()))
                (Expr.let_ (op2 (OpCode.add i64) (Arg.var pvPtr) (Arg.imm 8)) fun p_10 =>
                 Expr.store (t := i64) (Arg.var rl) (Arg.var p_10.fst) (kNext p)))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m0 := by
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have hJSu : j.toNat * suC ≤ 169 :=
    Nat.mul_le_mul (show j.toNat ≤ 13 by omega) (show suC ≤ 13 by omega)
  obtain ⟨mPv1, mPv2, huPv, hdjPv, ⟨_, pvOldLen', pvPad', hPvS⟩, hPvR⟩ := sep_iff.mp
    (fperm% hm0 : (VkAlgPoly1BufSlot pvPtr pvBuf 33 ⋆ _) m0)
  have hmPvArr : (array64 pvPtr [pvBuf, pvOldLen', 33#64, pvPad'] ⋆
      VkAlgNumArrayAt pvBuf [] ⋆
      VkAlgWordSlots (pvBuf + BitVec.ofNat 64 (32 * 0)) (4 * (33 - 0)) ⋆ F ⋆ Eq mR) m0 := by
    rw [vkAlgNumArrayAt_nil]
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    exact fperm% (sep_iff.mpr ⟨mPv1, mPv2, huPv, hdjPv, hPvS, hPvR⟩)
  floop_inv
    (inv := fun (k, ()) mlK => k.toNat ≤ rl.toNat ∧
      ∃ done : List VkAlgNumModel, done.length = k.toNat ∧
        (∀ n ∈ done, VkAlgNumInArena stJ n) ∧
        (∀ q (hq : q < done.length) (hqU : q < luC),
          (done[q]'hq).len = (gC[j.toNat * suC + q]'(by
            rw [hGCLen]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (show q < suC by omega) _)
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right suC hJLtLv))).len) ∧
        (array64 pvPtr [pvBuf, pvOldLen', 33#64, pvPad'] ⋆
         VkAlgNumArrayAt pvBuf done ⋆
         VkAlgWordSlots (pvBuf + BitVec.ofNat 64 (32 * done.length)) (4 * (33 - done.length)) ⋆
         F ⋆ Eq mR) mlK)
    (μ := fun (k, ()) => rl.toNat - k.toNat)
  · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h,
      fun _ h _ => by simp at h, hmPvArr⟩
  rename_i mlK ihK hKLe done hDoneLen hDoneIn hDoneLens hmK
  have hmKHide : VkAlgHide _ := ⟨hmK⟩; clear hmK
  fsteps_straight; fguard => hKLt _
  · have hKLtRl : k.toNat < rl.toNat := by omega
    have hK1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
    have hLdPvC : loadVal mlK i64 pvPtr = some pvBuf := by
      simpa using loadVal_array64 (i := 0) (by simp)
        (fperm% hmKHide.val : (array64 pvPtr _ ⋆ _) mlK)
    have hCurRoK := vkAlgPoly2RoAt_lift (fperm% hmKHide.val : (_ ⋆ Eq mR) mlK) hGCRoR
    rcases hCurRoK with ⟨curCK, _, _, _, _, hLdCurCK, _, _, hLdCurSuK, _⟩
    have hCurCEq : curCK = curCPtr := by
      have h1 := loadVal_frame (fperm% hmKHide.val : (Eq mR ⋆ _) mlK) hLdCurCR
      rw [hLdCurCK] at h1; exact Option.some.inj h1
    subst hCurCEq
    have hIdxEq : (j * BitVec.ofNat 64 suC + k) * 32 =
        BitVec.ofNat 64 (32 * (j.toNat * suC + k.toNat)) := by
      apply BitVec.eq_of_toNat_eq
      have hSu64 := vkAlg_bv64_ofNat_toNat (n := suC) (by omega)
      simp [BitVec.toNat_mul, BitVec.toNat_add, hSu64]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hSpK := vk_poly1_copy_slot_split (cap := 33) (done := done) (by omega)
      (fperm% hmKHide.val : (VkAlgWordSlots _ (4 * (33 - done.length)) ⋆ _) mlK)
    obtain ⟨hIdxLt, _⟩ := vk_disj_poly2_elem_ro (rl := k.toNat) hJLtLv (by omega)
      hGCRoR hLdCurCR (fperm% hmKHide.val : (_ ⋆ Eq mR) mlK)
    fsteps_straight; apply vkAlg_wp_load64 hLdPvC
    fsteps_straight; apply vkAlg_wp_load64 hLdCurCK
    fsteps_straight; apply vkAlg_wp_load64 hLdCurSuK
    fsteps_straight; rw [vkAlg_bv64_mul32, ← hDoneLen, hIdxEq]
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨gC[j.toNat * suC + k.toNat]'hIdxLt, _, fperm% hSpK,
      fun mF hmF => (vk_disj_poly2_elem_ro (rl := k.toNat) hJLtLv (by omega) hGCRoR
        hLdCurCR (fperm% hmF : (_ ⋆ Eq mR) mF)).2, ?_⟩
    intro m2 hm2
    have hSn := vk_poly1_copy_snoc (fperm% hm2)
    fsteps_straight; apply ihK
    · dsimp only; rw [hK1]; omega
    · refine ⟨by dsimp only; rw [hK1]; omega,
        done ++ [{ gC[j.toNat * suC + k.toNat]'hIdxLt with pad := 0 }],
        by dsimp only; rw [List.length_append, List.length_singleton, hDoneLen, hK1], ?_, ?_, ?_⟩
      · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hDoneIn x hx
        · exact vkAlgNumInArena_zeroPad (hGCInJ j.toNat k.toNat hJLtLv (by omega) hIdxLt)
      · intro q hq hqU
        by_cases hqLt : q < done.length
        · rw [List.getElem_append_left hqLt]; exact hDoneLens q hqLt hqU
        · have hqEq : q = done.length := by simp at hq; omega
          subst hqEq; simp [hDoneLen]
      · rw [List.length_append, List.length_singleton]; exact fperm% hSn
  · have hDoneFull : done.length = rl.toNat := by omega
    obtain ⟨okPvL, hmPvAt⟩ := vk_poly1Buf_set_len_from_slot (cap := 33) (st := stJ)
      (by omega) (by decide) hDoneIn
      (fun hp => by
        have h1 := hDoneLens (done.length - 1) (by omega) (by omega)
        have hIdxEq2 : j.toNat * suC + (done.length - 1) =
            j.toNat * suC + (rl.toNat - 1) := by omega
        simp only [hIdxEq2] at h1; omega)
      (fperm% hmKHide.val)
    rw [hDoneFull, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmPvAt
    fsteps_straight; apply vkAlg_wp_store64 okPvL
    exact hCont (k, ()) done _ hDoneFull (fperm% hmPvAt)

private theorem vk_disj_copy_sfv_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {sfvPtr sfvBuf ucPtr ucBuf rcG : BitVec 64} {stG : VkAlgArenaState}
    {sfvCs : List VkAlgNumModel} {F : Mem 64 → Prop} {mG : Mem 64}
    {Q3 : Post [i64]} {X3 : XPost} {Juc : Cont [i64, i64]}
    (hmG : (VkAlgPoly1BufAt sfvPtr sfvBuf 33 stG sfvCs ⋆ VkAlgPoly1BufSlot ucPtr ucBuf 33 ⋆ F) mG)
    (hCont : ∀ (kEnd : BitVec 64) (done2 : List VkAlgNumModel) (m1 : Mem 64),
      (VkAlgPoly1BufSlot sfvPtr sfvBuf 33 ⋆ VkAlgPoly1BufAt ucPtr ucBuf 33 stG done2 ⋆ F) m1 →
      wp Γ Q3 X3 (Expr.jump Juc (Arg.var rcG, Arg.var kEnd, ())) m1) :
    wp Γ Q3 X3
      (Expr.group (sig := [[i64]])
        (fun Js =>
          Blocks.cons
            (fun (p : Tup Val [i64]) =>
              Expr.let_ (op2 (OpCode.add i64) (Arg.var sfvPtr) (Arg.imm 8)) fun p_1 =>
              Expr.load i64 (Arg.var p_1.fst) fun ld =>
              Expr.let_ (op2 (OpCode.cmp .ult i64 .bool rfl) (Arg.var p.fst) (Arg.var ld))
                fun p_2 =>
              Expr.jnz (Arg.var p_2.fst)
                (Expr.load i64 (Arg.var ucPtr) fun ld_u =>
                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p_3 =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var ld_u) (Arg.var p_3.fst)) fun p_4 =>
                 Expr.load i64 (Arg.var sfvPtr) fun ld_s =>
                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p_5 =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var ld_s) (Arg.var p_5.fst)) fun p_6 =>
                 Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                   (Arg.var p_4.fst, Arg.var p_6.fst, ()) fun _ =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1)) fun p_8 =>
                 Expr.jump Js.fst (Arg.var p_8.fst, ()))
                (Expr.let_ (op2 (OpCode.add i64) (Arg.var sfvPtr) (Arg.imm 8)) fun p_3 =>
                 Expr.load i64 (Arg.var p_3.fst) fun ld_l =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var ucPtr) (Arg.imm 8)) fun p_4 =>
                 Expr.store (t := i64) (Arg.var ld_l) (Arg.var p_4.fst)
                   (Expr.jump Juc (Arg.var rcG, Arg.var p.fst, ()))))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) mG := by
  obtain ⟨hSfvLen, hSfvCap, hSfvIn, hSfvTop, sfvPad, hmSfvO⟩ := vk_poly1BufAt_open
    (fperm% hmG : (VkAlgPoly1BufAt sfvPtr sfvBuf 33 stG sfvCs ⋆ _) mG)
  obtain ⟨mUc1, mUc2, huUc, hdjUc, ⟨_, ucOldL, ucPad', hUcS⟩, hUcR⟩ := sep_iff.mp
    (fperm% hmSfvO : (VkAlgPoly1BufSlot ucPtr ucBuf 33 ⋆ _) mG)
  have hmUcArr : (array64 ucPtr [ucBuf, ucOldL, 33#64, ucPad'] ⋆
      VkAlgNumArrayAt ucBuf [] ⋆
      VkAlgWordSlots (ucBuf + BitVec.ofNat 64 (32 * 0)) (4 * (33 - 0)) ⋆
      array64 sfvPtr [sfvBuf, BitVec.ofNat 64 sfvCs.length, 33#64, sfvPad] ⋆
      VkAlgNumArrayAt sfvBuf sfvCs ⋆
      VkAlgWordSlots (sfvBuf + BitVec.ofNat 64 (32 * sfvCs.length)) (4 * (33 - sfvCs.length)) ⋆
      F) mG := by
    rw [vkAlgNumArrayAt_nil]
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    exact fperm% (sep_iff.mpr ⟨mUc1, mUc2, huUc, hdjUc, hUcS, hUcR⟩)
  floop_inv
    (inv := fun (k2, ()) mlK2 => k2.toNat ≤ sfvCs.length ∧
      ∃ done2 : List VkAlgNumModel, done2.length = k2.toNat ∧
        (∀ n ∈ done2, VkAlgNumInArena stG n) ∧
        (∀ q (hq : q < done2.length) (hqS : q < sfvCs.length),
          (done2[q]'hq).len = (sfvCs[q]'hqS).len) ∧
        (array64 ucPtr [ucBuf, ucOldL, 33#64, ucPad'] ⋆
         VkAlgNumArrayAt ucBuf done2 ⋆
         VkAlgWordSlots (ucBuf + BitVec.ofNat 64 (32 * done2.length)) (4 * (33 - done2.length)) ⋆
         array64 sfvPtr [sfvBuf, BitVec.ofNat 64 sfvCs.length, 33#64, sfvPad] ⋆
         VkAlgNumArrayAt sfvBuf sfvCs ⋆
         VkAlgWordSlots (sfvBuf + BitVec.ofNat 64 (32 * sfvCs.length)) (4 * (33 - sfvCs.length)) ⋆
         F) mlK2)
    (μ := fun (k2, ()) => sfvCs.length - k2.toNat)
  · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h,
      fun _ h _ => by simp at h, hmUcArr⟩
  rename_i mlK2 ihK2 hK2Le done2 hD2Len hD2In hD2Lens hmK2
  have hLdSfvC : loadVal mlK2 i64 sfvPtr = some sfvBuf := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmK2 : (array64 sfvPtr _ ⋆ _) mlK2)
  have hLdSfvLen : loadVal mlK2 i64 (sfvPtr + 8#64) = some (BitVec.ofNat 64 sfvCs.length) := by
    simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmK2 : (array64 sfvPtr _ ⋆ _) mlK2)
  have hmK2Hide : VkAlgHide _ := ⟨hmK2⟩; clear hmK2
  fsteps_straight; apply vkAlg_wp_load64 hLdSfvLen; fsteps_straight; fguard => hK2Lt _
  · have hK2LtS : k2.toNat < sfvCs.length := by
      have h1 := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega); omega
    have hK21 : (k2 + 1).toNat = k2.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
    have hLdUcC : loadVal mlK2 i64 ucPtr = some ucBuf := by
      simpa using loadVal_array64 (i := 0) (by simp)
        (fperm% hmK2Hide.val : (array64 ucPtr _ ⋆ _) mlK2)
    have hSpK2 := vk_poly1_copy_slot_split (cap := 33) (done := done2) (by omega)
      (fperm% hmK2Hide.val : (VkAlgWordSlots _ (4 * (33 - done2.length)) ⋆ _) mlK2)
    fsteps_straight; apply vkAlg_wp_load64 hLdUcC
    fsteps_straight; apply vkAlg_wp_load64 hLdSfvC
    fsteps_straight; rw [vkAlg_bv64_mul32, ← hD2Len]
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨sfvCs[k2.toNat]'hK2LtS, _, fperm% hSpK2, fun mF hmF => by
      rw [vkAlg_bv64_mul32]
      exact (vkAlgNumArrayAt_to_ro (by omega)
        (fperm% hmF : (VkAlgNumArrayAt sfvBuf sfvCs ⋆ _) mF)).2 k2.toNat hK2LtS, ?_⟩
    intro m3' hm3'
    have hSn2 := vk_poly1_copy_snoc (fperm% hm3')
    fsteps_straight; apply ihK2
    · dsimp only; rw [hK21]; omega
    · refine ⟨by dsimp only; rw [hK21]; omega, done2 ++ [{ sfvCs[k2.toNat]'hK2LtS with pad := 0 }],
        by dsimp only; rw [List.length_append, List.length_singleton, hD2Len, hK21], ?_, ?_, ?_⟩
      · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hD2In x hx
        · exact vkAlgNumInArena_zeroPad (hSfvIn _ (List.getElem_mem hK2LtS))
      · intro q hq hqS
        by_cases hqLt : q < done2.length
        · rw [List.getElem_append_left hqLt]; exact hD2Lens q hqLt hqS
        · have hqEq : q = done2.length := by simp at hq; omega
          subst hqEq; simp [hD2Len]
      · rw [List.length_append, List.length_singleton]; exact fperm% hSn2
  · have hD2Full : done2.length = sfvCs.length := by
      have h1 := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega); omega
    obtain ⟨okUcL, hmUcAt⟩ := vk_poly1Buf_set_len_from_slot (cap := 33) (st := stG)
      (by omega) (by decide) hD2In
      (fun hp => by
        have h1 := hD2Lens (done2.length - 1) (by omega) (by omega)
        have h2 := hSfvTop (by omega)
        have hIdx2 : sfvCs.length - 1 = done2.length - 1 := by omega
        simp only [hIdx2] at h2; omega)
      (fperm% hmK2Hide.val)
    rw [hD2Full] at hmUcAt
    fsteps_straight; apply vkAlg_wp_load64 hLdSfvLen
    fsteps_straight; apply vkAlg_wp_store64 okUcL
    have hmSfvSl := vk_poly1Buf_parts_to_slot hSfvLen hSfvCap (fperm% hmUcAt)
    exact hCont k2 done2 _ (fperm% hmSfvSl)

private abbrev VkDisjUcSturmHeap (arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
    cntPtr sHiPtr : BitVec 64) (nCap pCap bCap rCap : Nat) (st : VkAlgArenaState)
    (cntV sHiV : BitVec 64) (F : Mem 64 → Prop) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
  VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
  VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
  VkAlgPoly1BufSlot (polysPtr + 672#64) (numsPtr + 84928#64) 33 ⋆
  cell64 cntPtr cntV ⋆ cell64 sHiPtr sHiV ⋆ F ⋆ Eq mR

private theorem vk_disj_ucont_sturm_wp {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    {arenaPtr limbsPtr tmpPtr rngPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
      cntPtr sHiPtr cntV sHiV rcPrev : BitVec 64}
    {nCap pCap bCap rCap : Nat} {st stJ : VkAlgArenaState}
    {ucCs : List VkAlgNumModel} {rng : VkAlgRatRangeModel}
    {F : Mem 64 → Prop} {mR mlJ : Mem 64} {Q3 : Post [i64]} {X3 : XPost}
    {doneH : Cont [i64]} {Js' : Cont [i64]}
    (hN1 : 3584 ≤ nCap) (hN2 : nCap ≤ vkAlgMaxCount)
    (hP1 : 32 ≤ pCap) (hP2 : pCap ≤ vkAlgMaxCount)
    (hB1 : 8 ≤ bCap) (hB2 : bCap ≤ vkAlgMaxCount)
    (hR1 : 16 ≤ rCap) (hR2 : rCap ≤ vkAlgMaxCount)
    (hWf : st.Wf) (hWfJ : stJ.Wf) (hExt0J : st.Extends stJ)
    (hULN : VkAlgNumInArena st rng.uL.num) (hULD : VkAlgNumInArena st rng.uL.den)
    (hURN : VkAlgNumInArena st rng.uR.num) (hURD : VkAlgNumInArena st rng.uR.den)
    (hRngRoR : VkAlgRatRangeRoAt rngPtr rng mR)
    (hmJ : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 12 ⋆
      VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
      VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgPoly1BufAt (polysPtr + 672#64) (numsPtr + 84928#64) 33 stJ ucCs ⋆
      cell64 cntPtr cntV ⋆ cell64 sHiPtr sHiV ⋆ F ⋆ Eq mR) mlJ)
    (hExit : ∀ (rcE : BitVec 64) (stE : VkAlgArenaState) (mE : Mem 64) (cntE sHiE : BitVec 64),
      vkAlgStatusOk rcE → stE.Wf → st.Extends stE →
      VkDisjUcSturmHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        cntPtr sHiPtr nCap pCap bCap rCap stE cntE sHiE F mR mE →
      wp Γ Q3 X3 (Expr.jump doneH (Arg.var rcE, ())) mE)
    (hCont : ∀ (rcS' : BitVec 64) (stS' : VkAlgArenaState) (mS' : Mem 64) (cntV' sHiV' : BitVec 64),
      stS'.Wf → stJ.Extends stS' →
      VkDisjUcSturmHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        cntPtr sHiPtr nCap pCap bCap rCap stS' cntV' sHiV' F mR mS' →
      wp Γ Q3 X3 (Expr.jump Js' (Arg.var rcS', ())) mS') :
    wp Γ Q3 X3
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var (polysPtr + 672#64)) (Arg.imm 8)) fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ (op2 (OpCode.cmp .ugt i64 .bool rfl) (Arg.var ld) (Arg.imm 1)) fun p_1 =>
       Expr.jnz (Arg.var p_1.fst)
         (Expr.store (t := i64) (Arg.imm 0) (Arg.var cntPtr)
            (Expr.let_ (op2 (OpCode.add i64) (Arg.var rngPtr) (Arg.imm 64)) fun p_2 =>
             Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
               "brep_vkalg_poly1_sturm_count"
               (Arg.var arenaPtr, Arg.var (polysPtr + 672#64), Arg.var rngPtr, Arg.var p_2.fst,
                Arg.var cntPtr, Arg.var scrPtr, ()) fun rc1 =>
             Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var rc1.fst) (Arg.imm 1)) fun c1 =>
             Expr.jnz (Arg.var c1.fst) (Expr.jump doneH (Arg.var rc1.fst, ()))
               (Expr.store (t := i64) (Arg.imm 0) (Arg.var sHiPtr)
                  (Expr.let_ (op2 (OpCode.add i64) (Arg.var rngPtr) (Arg.imm 64)) fun p_3 =>
                   Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                     "brep_vkalg_poly1_eval_rat_sgn"
                     (Arg.var arenaPtr, Arg.var (polysPtr + 672#64), Arg.var p_3.fst,
                      Arg.var sHiPtr, ()) fun rc2 =>
                   Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var rc2.fst) (Arg.imm 1))
                     fun c2 =>
                   Expr.jnz (Arg.var c2.fst) (Expr.jump doneH (Arg.var rc2.fst, ()))
                     (Expr.group (sig := [[]]) (fun _ =>
                        Blocks.cons (fun _ =>
                          Expr.load i64 (Arg.var cntPtr) fun ldC =>
                          Expr.let_ (op2 (OpCode.cmp .ugt i64 .bool rfl)
                            (Arg.var ldC) (Arg.imm 0)) fun c3 =>
                          Expr.jnz (Arg.var c3.fst) (Expr.jump doneH (Arg.imm 1, ()))
                            (Expr.jump Js' (Arg.var rc2.fst, ()))) Blocks.nil)
                        fun Js =>
                        Expr.load i64 (Arg.var sHiPtr) fun ldS =>
                        Expr.let_ (op2 (OpCode.cmp .eq i64 .bool rfl)
                          (Arg.var ldS) (Arg.imm 0)) fun c4 =>
                        Expr.jnz (Arg.var c4.fst)
                          (Expr.load i64 (Arg.var cntPtr) fun ldC2 =>
                           Expr.let_ (op2 (OpCode.cmp .ugt i64 .bool rfl)
                             (Arg.var ldC2) (Arg.imm 0)) fun c5 =>
                           Expr.jnz (Arg.var c5.fst)
                             (Expr.load i64 (Arg.var cntPtr) fun ldC3 =>
                              Expr.let_ (op2 (OpCode.sub i64) (Arg.var ldC3) (Arg.imm 1))
                                fun pSub =>
                              Expr.store (t := i64) (Arg.var pSub.fst) (Arg.var cntPtr)
                                (Expr.jump Js.fst ()))
                             (Expr.jump Js.fst ()))
                          (Expr.jump Js.fst ()))))))
         (Expr.jump Js' (Arg.var rcPrev, ()))) mlJ := by
  obtain ⟨hUcLen, hUcCap, hUcIn, _, ucPad, hmUcO⟩ := vk_poly1BufAt_open
    (fperm% hmJ : (VkAlgPoly1BufAt (polysPtr + 672#64) _ 33 stJ ucCs ⋆ _) mlJ)
  rcases vk_poly1Buf_parts_to_ro hUcLen hUcCap (fperm% hmUcO) with
    ⟨_, _, _, _, _, hLdUcLen, _, _, _⟩
  have hmUcOHide : VkAlgHide _ := ⟨hmUcO⟩; clear hmUcO
  fsteps_straight; apply vkAlg_wp_load64 hLdUcLen; fsteps_straight; fguard => _ _
  · obtain ⟨okC0', hmC0'⟩ := store_cell64 0#64 (fperm% hmUcOHide.val : (cell64 cntPtr cntV ⋆ _) mlJ)
    have hmCSt := vk_disj_sturm_carve (fperm% hmC0' : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ _) _)
    have hmCHide' : VkAlgHide _ := ⟨hmCSt⟩; clear hmC0' hmCSt
    fsteps_straight; apply vkAlg_wp_store64_imm okC0'; fsteps_straight
    apply wp_call_of_spec; apply hSturm; dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
    by_cases hNullSu : arenaPtr = 0#64 ∨ polysPtr + 672#64 = 0#64 ∨ cntPtr = 0#64 ∨ scrPtr = 0#64
    · refine Or.inl ⟨hNullSu, ?_⟩
      fguard
      exact hExit 3#64 stJ _ 0#64 sHiV vkAlg_statusOk_3 hWfJ hExt0J
        (fperm% (vk_poly1Buf_parts_to_slot hUcLen hUcCap (fperm%
          (vk_disj_sturm_uncarve (fperm% hmCHide'.val)))))
    obtain ⟨hULNJ, _⟩ := vkAlgNumInArena_extends hWf hWfJ hExt0J hULN
    obtain ⟨hULDJ, _⟩ := vkAlgNumInArena_extends hWf hWfJ hExt0J hULD
    obtain ⟨hURNJ, _⟩ := vkAlgNumInArena_extends hWf hWfJ hExt0J hURN
    obtain ⟨hURDJ, _⟩ := vkAlgNumInArena_extends hWf hWfJ hExt0J hURD
    refine Or.inr ⟨fun h => hNullSu (Or.inl h), fun h => hNullSu (Or.inr (Or.inl h)),
      fun h => hNullSu (Or.inr (Or.inr (Or.inl h))),
      fun h => hNullSu (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
      stJ, ⟨ucCs, 33, ucPad.toNat⟩, rng.uL, rng.uR, 0#64, _, hUcIn, fperm% hmCHide'.val,
      fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hUcLen hUcCap (fperm% hmF),
        vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF),
        fun _ _ => ⟨hULNJ, hULDJ, hURNJ, hURDJ,
          (vkAlgRatRangeRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hRngRoR).1,
          (vkAlgRatRangeRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hRngRoR).2⟩⟩, ?_⟩
    intro rcU1 uCntV stU1 mU1 hRcU1 hWfU1 hExtJU1 hU1Ok hU1Err
    have hExt0U1 := vkAlgArenaExtends_trans hExt0J hExtJU1
    fguard => hNeU1 hEqU1
    · exact hExit rcU1 stU1 mU1 0#64 sHiV hRcU1 hWfU1 hExt0U1
        (fperm% (vk_poly1Buf_parts_to_slot hUcLen hUcCap (fperm%
          (vk_disj_sturm_uncarve (fperm% (hU1Err hNeU1))))))
    obtain ⟨_, _, _, _, hmU1⟩ := hU1Ok hEqU1
    have hmU1U := vk_disj_sturm_uncarve (fperm% hmU1)
    obtain ⟨okH0', hmH0'⟩ := store_cell64 0#64 (fperm% hmU1U : (cell64 sHiPtr sHiV ⋆ _) mU1)
    have hmH0'Hide : VkAlgHide _ := ⟨hmH0'⟩; clear hmU1 hmU1U hmH0'
    fsteps_straight; apply vkAlg_wp_store64_imm okH0'; fsteps_straight
    apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
    by_cases hNullEu :
        arenaPtr = 0#64 ∨ polysPtr + 672#64 = 0#64 ∨ rngPtr + 64#64 = 0#64 ∨ sHiPtr = 0#64
    · refine Or.inl ⟨hNullEu, ?_⟩
      fguard
      exact hExit 3#64 stU1 _ (BitVec.ofNat 64 uCntV) 0#64 vkAlg_statusOk_3 hWfU1 hExt0U1
        (fperm% (vk_poly1Buf_parts_to_slot hUcLen hUcCap (fperm% hmH0'Hide.val)))
    obtain ⟨hUcInU1, _⟩ := vkAlgListNumInArena_extends hWfJ hWfU1 hExtJU1 hUcIn
    obtain ⟨hURNU1, _⟩ := vkAlgNumInArena_extends hWf hWfU1 hExt0U1 hURN
    obtain ⟨hURDU1, _⟩ := vkAlgNumInArena_extends hWf hWfU1 hExt0U1 hURD
    refine Or.inr ⟨fun h => hNullEu (Or.inl h), fun h => hNullEu (Or.inr (Or.inl h)),
      fun h => hNullEu (Or.inr (Or.inr (Or.inl h))),
      fun h => hNullEu (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, stU1, ⟨ucCs, 33, ucPad.toNat⟩, rng.uR, 0#64, _,
      hUcInU1, hURNU1, hURDU1, fperm% hmH0'Hide.val,
      fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hUcLen hUcCap (fperm% hmF),
        (vkAlgRatRangeRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hRngRoR).2⟩, ?_⟩
    intro rcU2 stU2 mU2 hRcU2 hWfU2 hExtU12 hU2Ok hU2Err
    have hExtJU2 := vkAlgArenaExtends_trans hExtJU1 hExtU12
    have hExt0U2 := vkAlgArenaExtends_trans hExt0U1 hExtU12
    fguard => hNeU2 hEqU2
    · exact hExit rcU2 stU2 mU2 (BitVec.ofNat 64 uCntV) 0#64
        (vkAlg_statusOk_of_1356 hRcU2) hWfU2 hExt0U2
        (fperm% (vk_poly1Buf_parts_to_slot hUcLen hUcCap (fperm% (hU2Err hNeU2))))
    obtain ⟨_, _, hmU2⟩ := hU2Ok hEqU2
    have hmU2Sl := vk_poly1Buf_parts_to_slot hUcLen hUcCap (fperm% hmU2)
    have hLdSHu := loadVal_cell64 (fperm% hmU2Sl : (cell64 sHiPtr _ ⋆ _) mU2)
    have hLdCnu := loadVal_cell64 (fperm% hmU2Sl : (cell64 cntPtr (BitVec.ofNat 64 uCntV) ⋆ _) mU2)
    have hmU2Hide : VkAlgHide _ := ⟨hmU2Sl⟩; clear hmU2 hmU2Sl
    fsteps_straight
    apply wp_join_group (ts := []) (P := fun () mU3 =>
      ∃ cntU3 sHiU3 : BitVec 64,
        VkDisjUcSturmHeap arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
          cntPtr sHiPtr nCap pCap bCap rCap stU2 cntU3 sHiU3 F mR mU3)
    · rintro _Ju3 ⟨⟩ mU3 ⟨cntU3, sHiU3, hmU3⟩
      have hLdCu3 := loadVal_cell64 (fperm% hmU3 : (cell64 cntPtr cntU3 ⋆ _) mU3)
      fsteps_straight; apply vkAlg_wp_load64 hLdCu3; fguard => _ _
      · exact hExit 1#64 stU2 mU3 cntU3 sHiU3 vkAlg_statusOk_1 hWfU2 hExt0U2 hmU3
      · exact hCont rcU2 stU2 mU3 cntU3 sHiU3 hWfU2 hExtJU2 hmU3
    intro Ju3 hJu3
    fsteps_straight; apply vkAlg_wp_load64 hLdSHu; fguard => _ _
    · fsteps_straight; apply vkAlg_wp_load64 hLdCnu; fguard => _ _
      · fsteps_straight; apply vkAlg_wp_load64 hLdCnu; fsteps_straight
        obtain ⟨okCm, hmCm⟩ := store_cell64 (BitVec.ofNat 64 uCntV - 1#64)
          (fperm% hmU2Hide.val : (cell64 cntPtr (BitVec.ofNat 64 uCntV) ⋆ _) mU2)
        apply vkAlg_wp_store64 okCm; fsteps_straight
        exact hJu3 () _ ⟨BitVec.ofNat 64 uCntV - 1#64, _, fperm% hmCm⟩
      · fsteps_straight; exact hJu3 () mU2 ⟨BitVec.ofNat 64 uCntV, _, fperm% hmU2Hide.val⟩
    · fsteps_straight; exact hJu3 () mU2 ⟨BitVec.ofNat 64 uCntV, _, fperm% hmU2Hide.val⟩
  · exact hCont rcPrev stJ mlJ cntV sHiV hWfJ (vkAlgArenaExtends_refl stJ)
      (fperm% (vk_poly1Buf_parts_to_slot hUcLen hUcCap (fperm% hmUcOHide.val)))

private abbrev VkDisjResTailHeap (arenaPtr limbsPtr tmpPtr disjOutPtr scrPtr numsPtr polysPtr
    bivsPtr ratsPtr cntPtr sHiPtr : BitVec 64) (nCap pCap bCap rCap : Nat) (dv : Nat)
    (st : VkAlgArenaState) (cntV sHiV : BitVec 64) (F : Mem 64 → Prop) (mR : Mem 64) :
    Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 disjOutPtr (BitVec.ofNat 64 dv) ⋆
  VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
  VkAlgWordSlots numsPtr (4 * 1710) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 169) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2217)) (4 * 169) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * 33) ⋆
  VkAlgWordSlots polysPtr (4 * 22) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) 4 ⋆
  VkAlgWordSlots bivsPtr (4 * 2) ⋆
  VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 5)) 4 ⋆
  VkAlgWordSlots (bivsPtr + BitVec.ofNat 64 (32 * 6)) 4 ⋆
  VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
  cell64 cntPtr cntV ⋆ cell64 sHiPtr sHiV ⋆ F ⋆ Eq mR

private theorem vk_disj_res_tail_wp {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hResV : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec)
    {arenaPtr limbsPtr tmpPtr rngPtr disjOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
      cntPtr sHiPtr cntV sHiV : BitVec 64}
    {nCap pCap bCap rCap luF lvF luG lvG : Nat} {st stS : VkAlgArenaState}
    {gridF gridG : List VkAlgNumModel} {rng : VkAlgRatRangeModel}
    {F : Mem 64 → Prop} {mR mlS : Mem 64} {Q3 : Post [i64]} {X3 : XPost} {doneH : Cont [i64]}
    (hN1 : 3584 ≤ nCap) (hN2 : nCap ≤ vkAlgMaxCount)
    (hP1 : 32 ≤ pCap) (hP2 : pCap ≤ vkAlgMaxCount)
    (hB1 : 8 ≤ bCap) (hB2 : bCap ≤ vkAlgMaxCount)
    (hR1 : 16 ≤ rCap) (hR2 : rCap ≤ vkAlgMaxCount)
    (hWf : st.Wf) (hWfS : stS.Wf) (hExt0S : st.Extends stS)
    (hLuF : luF ≤ 13) (hSuF : 13 ≤ vkAlgMaxBivLen) (hLvF : lvF ≤ vkAlgMaxBivLen)
    (hLvF2 : 2 ≤ lvF) (hGFLen : gridF.length = lvF * 13)
    (hGFInS : VkAlgPoly2GridInArena stS luF lvF 13 gridF)
    (hLuG : luG ≤ 13) (hSuG : 13 ≤ vkAlgMaxBivLen) (hLvG : lvG ≤ vkAlgMaxBivLen)
    (hLvG2 : 2 ≤ lvG) (hGGLen : gridG.length = lvG * 13)
    (hGGInS : VkAlgPoly2GridInArena stS luG lvG 13 gridG)
    (hULIn : VkAlgRatInArena st rng.uL) (hURIn : VkAlgRatInArena st rng.uR)
    (hRngRoR : VkAlgRatRangeRoAt rngPtr rng mR)
    (hmS : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stS 16 ⋆ cell64 disjOutPtr 0#64 ⋆
      VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
      VkAlgWordSlots numsPtr (4 * 1710) ⋆
      array64 (bivsPtr + 160#64)
        [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
      VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
      VkAlgWordSlots (numsPtr + 65536#64 + BitVec.ofNat 64 (32 * (lvF * 13)))
        (4 * ((vkAlgMaxBivLen - lvF) * 13)) ⋆
      array64 (bivsPtr + 192#64)
        [numsPtr + 70944#64, BitVec.ofNat 64 luG, BitVec.ofNat 64 lvG, 13#64] ⋆
      VkAlgNumArrayAt (numsPtr + 70944#64) gridG ⋆
      VkAlgWordSlots (numsPtr + 70944#64 + BitVec.ofNat 64 (32 * (lvG * 13)))
        (4 * ((vkAlgMaxBivLen - lvG) * 13)) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * 33) ⋆
      VkAlgWordSlots polysPtr (4 * 22) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) 4 ⋆
      VkAlgWordSlots bivsPtr (4 * 2) ⋆
      VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
      cell64 cntPtr cntV ⋆ cell64 sHiPtr sHiV ⋆ F ⋆ Eq mR) mlS)
    (hExit : ∀ (rcE : BitVec 64) (dv : Nat) (stE : VkAlgArenaState) (mE : Mem 64)
      (cntE sHiE : BitVec 64),
      vkAlgStatusOk rcE → dv ≤ 1 → stE.Wf → st.Extends stE →
      (rcE = 1#64 → dv = 1 →
        vkAlgCurvesDisjointOn (vkAlgGridToPoly2 stS.limbs luF lvF 13 gridF)
          (vkAlgGridToPoly2 stS.limbs luG lvG 13 gridG)
          (vkAlgRatToReal (rng.uL.toRat st.limbs)) (vkAlgRatToReal (rng.uR.toRat st.limbs))) →
      VkDisjResTailHeap arenaPtr limbsPtr tmpPtr disjOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        cntPtr sHiPtr nCap pCap bCap rCap dv stE cntE sHiE F mR mE →
      wp Γ Q3 X3 (Expr.jump doneH (Arg.var rcE, ())) mE) :
    wp Γ Q3 X3
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var scrPtr) (Arg.imm 16)) fun p0 =>
       Expr.load i64 (Arg.var p0.fst) fun ldP =>
       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 22)) fun p1 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.var p1.fst) (Arg.imm 32)) fun p2 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var ldP) (Arg.var p2.fst)) fun pRes =>
       Expr.load i64 (Arg.var scrPtr) fun ldN =>
       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 2687)) fun p3 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.var p3.fst) (Arg.imm 32)) fun p4 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var ldN) (Arg.var p4.fst)) fun pBuf =>
       Expr.store (t := i64) (Arg.var pBuf.fst) (Arg.var pRes.fst)
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var pRes.fst) (Arg.imm 16)) fun p5 =>
          Expr.store (t := i64) (Arg.imm 33) (Arg.var p5.fst)
            (Expr.let_ (op2 (OpCode.add i64) (Arg.var pRes.fst) (Arg.imm 8)) fun p6 =>
             Expr.store (t := i64) (Arg.imm 0) (Arg.var p6.fst)
               (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                  "brep_vkalg_poly2_resultant_v"
                  (Arg.var arenaPtr, Arg.var (bivsPtr + 160#64), Arg.var (bivsPtr + 192#64),
                   Arg.var pRes.fst, Arg.var scrPtr, ()) fun rc4 =>
                Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var rc4.fst) (Arg.imm 1))
                  fun c1 =>
                Expr.jnz (Arg.var c1.fst) (Expr.jump doneH (Arg.var rc4.fst, ()))
                  (Expr.let_ (op2 (OpCode.add i64) (Arg.var pRes.fst) (Arg.imm 8)) fun pLen =>
                   Expr.load i64 (Arg.var pLen.fst) fun ldLen =>
                   Expr.let_ (op2 (OpCode.cmp .eq i64 .bool rfl) (Arg.var ldLen) (Arg.imm 0))
                     fun c2 =>
                   Expr.jnz (Arg.var c2.fst) (Expr.jump doneH (Arg.imm 1, ()))
                     (Expr.store (t := i64) (Arg.imm 0) (Arg.var cntPtr)
                        (Expr.let_ (op2 (OpCode.add i64) (Arg.var rngPtr) (Arg.imm 64)) fun pHi =>
                         Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                           "brep_vkalg_poly1_sturm_count"
                           (Arg.var arenaPtr, Arg.var pRes.fst, Arg.var rngPtr, Arg.var pHi.fst,
                            Arg.var cntPtr, Arg.var scrPtr, ()) fun rc5 =>
                         Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl)
                           (Arg.var rc5.fst) (Arg.imm 1)) fun c3 =>
                         Expr.jnz (Arg.var c3.fst) (Expr.jump doneH (Arg.var rc5.fst, ()))
                           (Expr.store (t := i64) (Arg.imm 0) (Arg.var sHiPtr)
                              (Expr.let_ (op2 (OpCode.add i64) (Arg.var rngPtr) (Arg.imm 64))
                                 fun pHi2 =>
                               Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                 "brep_vkalg_poly1_eval_rat_sgn"
                                 (Arg.var arenaPtr, Arg.var pRes.fst, Arg.var pHi2.fst,
                                  Arg.var sHiPtr, ()) fun rc6 =>
                               Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl)
                                 (Arg.var rc6.fst) (Arg.imm 1)) fun c4 =>
                               Expr.jnz (Arg.var c4.fst) (Expr.jump doneH (Arg.var rc6.fst, ()))
                                 (Expr.group (sig := [[]]) (fun _ =>
                                    Blocks.cons (fun _ =>
                                      Expr.group (sig := [[]]) (fun _ =>
                                        Blocks.cons (fun _ =>
                                          Expr.jump doneH (Arg.imm 1, ())) Blocks.nil)
                                        fun Jf =>
                                        Expr.load i64 (Arg.var cntPtr) fun ldC =>
                                        Expr.let_ (op2 (OpCode.cmp .eq i64 .bool rfl)
                                          (Arg.var ldC) (Arg.imm 0)) fun c5 =>
                                        Expr.jnz (Arg.var c5.fst)
                                          (Expr.store (t := i64) (Arg.imm 1) (Arg.var disjOutPtr)
                                             (Expr.jump Jf.fst ()))
                                          (Expr.jump Jf.fst ())) Blocks.nil)
                                    fun J =>
                                    Expr.load i64 (Arg.var sHiPtr) fun ldS =>
                                    Expr.let_ (op2 (OpCode.cmp .eq i64 .bool rfl)
                                      (Arg.var ldS) (Arg.imm 0)) fun c6 =>
                                    Expr.jnz (Arg.var c6.fst)
                                      (Expr.load i64 (Arg.var cntPtr) fun ldC2 =>
                                       Expr.let_ (op2 (OpCode.cmp .ugt i64 .bool rfl)
                                         (Arg.var ldC2) (Arg.imm 0)) fun c7 =>
                                       Expr.jnz (Arg.var c7.fst)
                                         (Expr.load i64 (Arg.var cntPtr) fun ldC3 =>
                                          Expr.let_ (op2 (OpCode.sub i64)
                                            (Arg.var ldC3) (Arg.imm 1)) fun pSub =>
                                          Expr.store (t := i64) (Arg.var pSub.fst) (Arg.var cntPtr)
                                            (Expr.jump J.fst ()))
                                         (Expr.jump J.fst ()))
                                      (Expr.jump J.fst ()))))))))))) mlS := by
  have hP22 := vkAlg_bv64_idx32_k (k := 22#64) (c := 704#64)
  have hN2687 := vkAlg_bv64_idx32_k (k := 2687#64) (c := 85984#64)
  have hScrRoS := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmS)
  obtain ⟨or0, or2, or1, hmR0⟩ := vkAlgPoly1BufSlot_init3_steps (hdrPtr := polysPtr + 704#64)
    (bufPtr := numsPtr + 85984#64) (cap := 33) (by decide)
    (fperm% hmS : (VkAlgWordSlots (polysPtr + 704#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 85984#64) (4 * 33) ⋆ _) mlS)
  have hmResCarve := vk_cert_res_carve
    (fperm% hmR0 : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ _) _)
  have hmR0Hide : VkAlgHide _ := ⟨hmResCarve⟩; clear hmR0 hmResCarve
  fsteps_straight; apply vkAlg_wp_load64 hScrRoS.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRoS.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hP22, hN2687]; apply vkAlg_wp_store64 or0
  fsteps_straight; apply vkAlg_wp_store64_imm or2
  fsteps_straight; apply vkAlg_wp_store64_imm or1; fsteps_straight
  apply wp_call_of_spec; apply hResV; dsimp only [vals, Arg.val, brepVkAlgPoly2ResultantVSpec]
  by_cases hNullR : arenaPtr = 0#64 ∨ bivsPtr + 160#64 = 0#64 ∨ bivsPtr + 192#64 = 0#64 ∨
      polysPtr + 704#64 = 0#64 ∨ scrPtr = 0#64
  · refine Or.inl ⟨hNullR, ?_⟩
    fguard
    have hU := vk_cert_res_uncarve (fperm% hmR0Hide.val)
    have hF := vk_poly2Buf_parts_to_words hLvF hGFLen (fperm% hU)
    have hG := vk_poly2Buf_parts_to_words hLvG hGGLen (fperm% hF)
    have hP := vkAlgPoly1BufSlot_to_words
      (fperm% hG : (VkAlgPoly1BufSlot (polysPtr + 704#64) _ _ ⋆ _) _)
    exact hExit 3#64 0 stS _ cntV sHiV vkAlg_statusOk_3 (Nat.zero_le 1) hWfS hExt0S
      (fun _ h => absurd h (by decide)) (fperm% hP)
  refine Or.inr ⟨fun h => hNullR (Or.inl h), fun h => hNullR (Or.inr (Or.inl h)),
    fun h => hNullR (Or.inr (Or.inr (Or.inl h))),
    fun h => hNullR (Or.inr (Or.inr (Or.inr (Or.inl h)))),
    fun h => hNullR (Or.inr (Or.inr (Or.inr (Or.inr h)))),
    limbsPtr, tmpPtr, numsPtr + 85984#64, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, 33, luF, lvF, 13, luG, lvG, 13, stS, gridF, gridG, _,
    hGFInS, hGGInS, fperm% hmR0Hide.val,
    fun mF hmF => ⟨vk_poly2Buf_parts_to_ro hLuF hSuF hLvF hGFLen (fperm% hmF),
      vk_poly2Buf_parts_to_ro hLuG hSuG hLvG hGGLen (fperm% hmF),
      vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF)⟩, ?_⟩
  intro rc4 st4 m4 hRc4 hWf4 hExt4 h4Ok h4Err
  have hExt04 := vkAlgArenaExtends_trans hExt0S hExt4
  fguard => hNe4 hEq4
  · have hU := vk_cert_res_uncarve (fperm% (h4Err hNe4))
    have hF := vk_poly2Buf_parts_to_words hLvF hGFLen (fperm% hU)
    have hG := vk_poly2Buf_parts_to_words hLvG hGGLen (fperm% hF)
    have hP := vkAlgPoly1BufSlot_to_words
      (fperm% hG : (VkAlgPoly1BufSlot (polysPtr + 704#64) _ _ ⋆ _) m4)
    exact hExit rc4 0 st4 m4 cntV sHiV hRc4 (Nat.zero_le 1) hWf4 hExt04
      (fun _ h => absurd h (by decide)) (fperm% hP)
  obtain ⟨rCs, hRes0, hResEq, hm4⟩ := h4Ok hEq4
  have hm4U := vk_cert_res_uncarve (fperm% hm4)
  have hm4F := vk_poly2Buf_parts_to_words hLvF hGFLen (fperm% hm4U)
  have hm4G := vk_poly2Buf_parts_to_words hLvG hGGLen (fperm% hm4F)
  obtain ⟨hRLen, hRCap, hRIn, hRTop, rPad, hm4Ro⟩ := vk_poly1BufAt_open
    (fperm% hm4G : (VkAlgPoly1BufAt (polysPtr + 704#64) (numsPtr + 85984#64) 33 st4 rCs ⋆ _) m4)
  rcases vk_poly1Buf_parts_to_ro hRLen hRCap (fperm% hm4Ro) with ⟨_, _, _, _, _, hLdResLen, _, _, _⟩
  have hm4Hide : VkAlgHide _ := ⟨hm4Ro⟩; clear hm4 hm4U hm4F hm4G hm4Ro
  fsteps_straight; apply vkAlg_wp_load64 hLdResLen; fguard => _ hRLenNe0
  · exact hExit 1#64 0 st4 m4 cntV sHiV vkAlg_statusOk_1 (Nat.zero_le 1) hWf4 hExt04
      (fun _ h => absurd h (by decide)) (fperm% (vkAlgPoly1BufSlot_to_words (fperm%
        (vk_poly1Buf_parts_to_slot hRLen hRCap (fperm% hm4Hide.val)))))
  have hRPos : 0 < rCs.length := vkAlg_bv64_ne0_pos hRLenNe0
  have hRNeNil : rCs ≠ [] := fun h0 => by rw [h0] at hRPos; simp at hRPos
  have hResPoly : VkAlgHide (vkAlgPoly1Norm (rCs.map (vkAlgNumVal st4.limbs)) ≠ [] ∧
      ∀ u : CReal, vkAlgEvalPoly1Real (rCs.map (vkAlgNumVal st4.limbs)) u =
        vkAlgResultantReal (vkAlgGridToPoly2 stS.limbs luF lvF 13 gridF)
          (vkAlgGridToPoly2 stS.limbs luG lvG 13 gridG) (lvF - 1) (lvG - 1) u) := ⟨⟨
    vk_cd_norm_ne_of_top_pos hRIn hRNeNil (hRTop hRPos),
    hResEq (Nat.pos_of_ne_zero (fun h0 => hRNeNil (hRes0 (Or.inl h0)))) (by omega)
      (Nat.pos_of_ne_zero (fun h0 => hRNeNil (hRes0 (Or.inr (Or.inr (Or.inl h0))))))
      (by omega)⟩⟩
  obtain ⟨okC0, hmC⟩ := store_cell64 0#64 (fperm% hm4Hide.val : (cell64 cntPtr cntV ⋆ _) m4)
  have hmCSt := vk_cert_sturm_carve
    (fperm% hmC : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 22) ⋆ _) _)
  have hmC12 := vkAlg_prefix16_open12 (fperm% hmCSt : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)
  have hmCHide : VkAlgHide _ := ⟨hmC12⟩; clear hmC hmCSt hmC12 hm4Hide
  fsteps_straight; apply vkAlg_wp_store64_imm okC0; fsteps_straight
  apply wp_call_of_spec; apply hSturm; dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
  by_cases hNullS : arenaPtr = 0#64 ∨ polysPtr + 704#64 = 0#64 ∨ cntPtr = 0#64 ∨ scrPtr = 0#64
  · refine Or.inl ⟨hNullS, ?_⟩
    fguard
    exact hExit 3#64 0 st4 _ 0#64 sHiV vkAlg_statusOk_3 (Nat.zero_le 1) hWf4 hExt04
      (fun _ h => absurd h (by decide))
      (fperm% (vkAlgPoly1BufSlot_to_words (fperm% (vk_poly1Buf_parts_to_slot hRLen hRCap
        (fperm% (vk_cert_sturm_uncarve (fperm% (vkAlg_prefix16_close12 (fperm% hmCHide.val)))))))))
  obtain ⟨hULN4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hULIn.1
  obtain ⟨hULD4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hULIn.2.1
  obtain ⟨hURN4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hURIn.1
  obtain ⟨hURD4, _⟩ := vkAlgNumInArena_extends hWf hWf4 hExt04 hURIn.2.1
  refine Or.inr ⟨fun h => hNullS (Or.inl h), fun h => hNullS (Or.inr (Or.inl h)),
    fun h => hNullS (Or.inr (Or.inr (Or.inl h))), fun h => hNullS (Or.inr (Or.inr (Or.inr h))),
    limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    st4, ⟨rCs, 33, rPad.toNat⟩, rng.uL, rng.uR, 0#64, _, hRIn, fperm% hmCHide.val,
    fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hRLen hRCap (fperm% hmF),
      vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF),
      fun _ _ => ⟨hULN4, hULD4, hURN4, hURD4,
        (vkAlgRatRangeRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hRngRoR).1,
        (vkAlgRatRangeRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hRngRoR).2⟩⟩, ?_⟩
  intro rc5 cntV' st5 m5 hRc5 hWf5 hExt5 h5Ok h5Err
  have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
  fguard => hNe5 hEq5
  · exact hExit rc5 0 st5 m5 0#64 sHiV hRc5 (Nat.zero_le 1) hWf5 hExt05
      (fun _ h => absurd h (by decide))
      (fperm% (vkAlgPoly1BufSlot_to_words (fperm% (vk_poly1Buf_parts_to_slot hRLen hRCap
        (fperm% (vk_cert_sturm_uncarve (fperm% (vkAlg_prefix16_close12 (fperm% (h5Err hNe5))))))))))
  obtain ⟨hCntLt, hPtrs, _, hBnd, hm5⟩ := h5Ok hEq5
  have hSturmR : VkAlgHide (vkAlgRealRootsIn (rCs.map (vkAlgNumVal st4.limbs))
      (vkAlgRatToReal (rng.uL.toRat st.limbs)) (vkAlgRatToReal (rng.uR.toRat st.limbs)) cntV') :=
    ⟨by
      have ⟨hANe, hBNe⟩ := hPtrs.elim
        (fun ⟨hA, hB⟩ => absurd (hA.trans hB.symm) (vk_cd_rng_ptrs_ne rngPtr)) id
      have hR := (hBnd hANe hBNe).2.2.2
      rwa [vkReal_rat_extends hWf hWf4 hExt04 hULIn,
        vkReal_rat_extends hWf hWf4 hExt04 hURIn] at hR⟩
  have hm5U := vk_cert_sturm_uncarve (fperm% hm5)
  obtain ⟨okH1, hmH1⟩ := store_cell64 0#64 (fperm% hm5U : (cell64 sHiPtr sHiV ⋆ _) m5)
  have hmH1Hide : VkAlgHide _ := ⟨hmH1⟩; clear hm5 hm5U hmH1
  fsteps_straight; apply vkAlg_wp_store64_imm okH1; fsteps_straight
  apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
  by_cases hNullE :
      arenaPtr = 0#64 ∨ polysPtr + 704#64 = 0#64 ∨ rngPtr + 64#64 = 0#64 ∨ sHiPtr = 0#64
  · refine Or.inl ⟨hNullE, ?_⟩
    fguard
    exact hExit 3#64 0 st5 _ (BitVec.ofNat 64 cntV') 0#64 vkAlg_statusOk_3 (Nat.zero_le 1)
      hWf5 hExt05 (fun _ h => absurd h (by decide))
      (fperm% (vkAlgPoly1BufSlot_to_words (fperm%
        (vk_poly1Buf_parts_to_slot hRLen hRCap
          (fperm% (vkAlg_prefix16_close12 (fperm% hmH1Hide.val)))))))
  obtain ⟨hRIn5, _⟩ := vkAlgListNumInArena_extends hWf4 hWf5 hExt5 hRIn
  obtain ⟨hURN5, _⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hURIn.1
  obtain ⟨hURD5, _⟩ := vkAlgNumInArena_extends hWf hWf5 hExt05 hURIn.2.1
  refine Or.inr ⟨fun h => hNullE (Or.inl h), fun h => hNullE (Or.inr (Or.inl h)),
    fun h => hNullE (Or.inr (Or.inr (Or.inl h))), fun h => hNullE (Or.inr (Or.inr (Or.inr h))),
    limbsPtr, tmpPtr, st5, ⟨rCs, 33, rPad.toNat⟩, rng.uR, 0#64, _, hRIn5, hURN5, hURD5,
    fperm% hmH1Hide.val,
    fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hRLen hRCap (fperm% hmF),
      (vkAlgRatRangeRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hRngRoR).2⟩, ?_⟩
  intro rc6 st6 m6 hRc6 hWf6 hExt6 h6Ok h6Err
  have hExt06 := vkAlgArenaExtends_trans hExt05 hExt6
  fguard => hNe6 hEq6
  · exact hExit rc6 0 st6 m6 (BitVec.ofNat 64 cntV') 0#64
      (vkAlg_statusOk_of_1356 hRc6) (Nat.zero_le 1) hWf6 hExt06
      (fun _ h => absurd h (by decide))
      (fperm% (vkAlgPoly1BufSlot_to_words (fperm% (vk_poly1Buf_parts_to_slot hRLen hRCap
        (fperm% (vkAlg_prefix16_close12 (fperm% (h6Err hNe6))))))))
  obtain ⟨_, _, hm6⟩ := h6Ok hEq6
  have hm6W := vkAlgPoly1BufSlot_to_words (fperm% (vk_poly1Buf_parts_to_slot hRLen hRCap
    (fperm% (vkAlg_prefix16_close12 (fperm% hm6)))))
  let sHiBv := BitVec.ofInt 64 (vkAlgIntSign (vkAlgEvalPoly1Hom
    (rCs.map (vkAlgNumVal st5.limbs)) (vkAlgNumVal st5.limbs rng.uR.num)
    (vkAlgNumVal st5.limbs rng.uR.den)))
  have hSHiZero : VkAlgHide (sHiBv = 0#64 ↔
      vkAlgEvalPoly1Real (rCs.map (vkAlgNumVal st4.limbs))
        (vkAlgRatToReal (rng.uR.toRat st.limbs)) = 0) := ⟨by
    have hMap : rCs.map (vkAlgNumVal st5.limbs) = rCs.map (vkAlgNumVal st4.limbs) :=
      vkAlgNumVal_map_extends hWf4 hWf5 hExt5 hRIn
    have hVN := (vkAlgNumInArena_extends hWf hWf5 hExt05 hURIn.1).2
    have hVD := (vkAlgNumInArena_extends hWf hWf5 hExt05 hURIn.2.1).2
    dsimp only [sHiBv]; rw [hMap, hVN, hVD]
    have hSgn := vkReal_eval_sgn_real (rCs.map (vkAlgNumVal st4.limbs)) (vkReal_rat_valid hURIn)
    unfold VkAlgRatModel.toRat at hSgn; dsimp only at hSgn
    have h3 := vk_intSign_cases (vkAlgEvalPoly1Hom (rCs.map (vkAlgNumVal st4.limbs))
      (vkAlgNumVal st.limbs rng.uR.num) (vkAlgNumVal st.limbs rng.uR.den))
    exact (vkReal_bv_ofInt_inj h3 (Or.inr (Or.inl rfl))).trans (by
      rw [hSgn]; exact vkReal_realSign_eq_iff.2.1)⟩
  have hLdSHi := loadVal_cell64 (fperm% hm6W : (cell64 sHiPtr sHiBv ⋆ _) m6)
  have hLdCnt := loadVal_cell64 (fperm% hm6W : (cell64 cntPtr (BitVec.ofNat 64 cntV') ⋆ _) m6)
  have hm6Hide : VkAlgHide _ := ⟨hm6W⟩; clear hm6 hm6W
  fsteps_straight
  apply wp_join_group (ts := []) (P := fun () mJ =>
    ∃ cntJ sHiV' : BitVec 64,
      VkAlgHide ((vkAlgEvalPoly1Real (rCs.map (vkAlgNumVal st4.limbs))
          (vkAlgRatToReal (rng.uR.toRat st.limbs)) = 0 → cntJ = BitVec.ofNat 64 (cntV' - 1)) ∧
        (vkAlgEvalPoly1Real (rCs.map (vkAlgNumVal st4.limbs))
          (vkAlgRatToReal (rng.uR.toRat st.limbs)) ≠ 0 → cntJ = BitVec.ofNat 64 cntV')) ∧
      VkDisjResTailHeap arenaPtr limbsPtr tmpPtr disjOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        cntPtr sHiPtr nCap pCap bCap rCap 0 st6 cntJ sHiV' F mR mJ)
  · rintro _J ⟨⟩ mJ ⟨cntJ, sHiV', hCntJ, hmJ⟩
    have hLdCJ := loadVal_cell64 (fperm% hmJ : (cell64 cntPtr cntJ ⋆ _) mJ)
    have hmJHide : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
    fsteps_straight
    apply wp_join_group (ts := []) (P := fun () mF =>
      ∃ dv : Nat, dv ≤ 1 ∧
        VkAlgHide (dv = 1 →
          vkAlgCurvesDisjointOn (vkAlgGridToPoly2 stS.limbs luF lvF 13 gridF)
            (vkAlgGridToPoly2 stS.limbs luG lvG 13 gridG)
            (vkAlgRatToReal (rng.uL.toRat st.limbs)) (vkAlgRatToReal (rng.uR.toRat st.limbs))) ∧
        VkDisjResTailHeap arenaPtr limbsPtr tmpPtr disjOutPtr scrPtr numsPtr polysPtr bivsPtr
          ratsPtr cntPtr sHiPtr nCap pCap bCap rCap dv st6 cntJ sHiV' F mR mF)
    · rintro _Jf ⟨⟩ mF ⟨dv, hDvLe, hDisj, hmF⟩
      exact hExit 1#64 dv st6 mF cntJ sHiV' vkAlg_statusOk_1 hDvLe hWf6 hExt06
        (fun _ h1 => hDisj.val h1) hmF
    intro Jf hJf
    fsteps_straight; apply vkAlg_wp_load64 hLdCJ; fguard => hCJ0 _
    · obtain ⟨ok1, hm1⟩ := store_cell64 1#64 (fperm% hmJHide.val : (cell64 disjOutPtr 0#64 ⋆ _) mJ)
      fsteps_straight; apply vkAlg_wp_store64_imm ok1; fsteps_straight
      refine hJf () _ ⟨1, Nat.le_refl 1, ⟨fun _ => ?_⟩, fperm% hm1⟩
      exact vkAlg_curves_disjoint_of_res_sturm (by omega)
        (by rw [vkAlgGridToPoly2_length]; omega) (by rw [vkAlgGridToPoly2_length]; omega)
        hResPoly.val.2 hResPoly.val.1 hSturmR.val
        (fun h0 => vkAlg_bv64_eq0_nat (by omega) ((hCntJ.val.1 h0).symm.trans hCJ0))
        (fun hne => vkAlg_bv64_eq0_nat hCntLt ((hCntJ.val.2 hne).symm.trans hCJ0))
    · fsteps_straight
      exact hJf () mJ ⟨0, Nat.zero_le 1, ⟨fun h => absurd h (by decide)⟩, hmJHide.val⟩
  intro J hJ
  fsteps_straight; apply vkAlg_wp_load64 hLdSHi; fguard => hS0 hSNe0
  · fsteps_straight; apply vkAlg_wp_load64 hLdCnt; fguard => hCGt0 hCEq0
    · fsteps_straight; apply vkAlg_wp_load64 hLdCnt; fsteps_straight
      obtain ⟨okCm, hmCm⟩ := store_cell64 (BitVec.ofNat 64 cntV' - 1#64)
        (fperm% hm6Hide.val : (cell64 cntPtr (BitVec.ofNat 64 cntV') ⋆ _) m6)
      have hSub : BitVec.ofNat 64 cntV' - 1#64 = BitVec.ofNat 64 (cntV' - 1) :=
        BitVec.eq_of_toNat_eq (by
          have hPos : 0 < (BitVec.ofNat 64 cntV').toNat := by
            have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
          rw [vkAlg_bv64_sub1_toNat hPos, vkAlg_bv64_ofNat_toNat hCntLt,
            vkAlg_bv64_ofNat_toNat (by omega)])
      apply vkAlg_wp_store64 okCm; fsteps_straight
      exact hJ () _ ⟨BitVec.ofNat 64 cntV' - 1#64, _,
        ⟨fun _ => hSub, fun hne => absurd (hSHiZero.val.mp hS0) hne⟩, fperm% hmCm⟩
    · have hc0 : cntV' = 0 := by
        have := vkAlg_bv64_ofNat_toNat hCntLt
        have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
      fsteps_straight
      exact hJ () m6 ⟨BitVec.ofNat 64 cntV', _, ⟨fun _ => by simp [hc0], fun _ => rfl⟩,
        fperm% hm6Hide.val⟩
  · fsteps_straight
    exact hJ () m6 ⟨BitVec.ofNat 64 cntV', _,
      ⟨fun h0 => absurd (hSHiZero.val.mpr h0) hSNe0, fun _ => rfl⟩, fperm% hm6Hide.val⟩

private abbrev VkDisjBaseHeap (arenaPtr limbsPtr tmpPtr disjOutPtr scrPtr numsPtr polysPtr
    bivsPtr ratsPtr : BitVec 64) (nCap pCap bCap rCap dv : Nat) (st : VkAlgArenaState)
    (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 disjOutPtr (BitVec.ofNat 64 dv) ⋆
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

private abbrev VkDisjFgHeap (arenaPtr limbsPtr tmpPtr disjOutPtr scrPtr numsPtr polysPtr
    bivsPtr ratsPtr : BitVec 64) (nCap pCap bCap rCap luF lvF luG lvG : Nat)
    (st : VkAlgArenaState) (gridF gridG : List VkAlgNumModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 disjOutPtr 0#64 ⋆
  VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
  VkAlgWordSlots numsPtr (4 * 1710) ⋆
  array64 (bivsPtr + 160#64)
    [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
  VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
  VkAlgWordSlots (numsPtr + 65536#64 + BitVec.ofNat 64 (32 * (lvF * 13)))
    (4 * ((vkAlgMaxBivLen - lvF) * 13)) ⋆
  array64 (bivsPtr + 192#64)
    [numsPtr + 70944#64, BitVec.ofNat 64 luG, BitVec.ofNat 64 lvG, 13#64] ⋆
  VkAlgNumArrayAt (numsPtr + 70944#64) gridG ⋆
  VkAlgWordSlots (numsPtr + 70944#64 + BitVec.ofNat 64 (32 * (lvG * 13)))
    (4 * ((vkAlgMaxBivLen - lvG) * 13)) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * 33) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
  VkAlgWordSlots polysPtr (4 * 22) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) 4 ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
  VkAlgWordSlots bivsPtr (4 * 2) ⋆
  VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR

private abbrev VkDisjFSide (tmpPtr disjOutPtr numsPtr polysPtr bivsPtr ratsPtr uCmpPtr uCmpV :
    BitVec 64) (luF lvF luG lvG : Nat) (gridF gridG : List VkAlgNumModel) : Mem 64 → Prop :=
  VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
  VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
  cell64 disjOutPtr 0#64 ⋆
  array64 (bivsPtr + 160#64)
    [numsPtr + 65536#64, BitVec.ofNat 64 luF, BitVec.ofNat 64 lvF, 13#64] ⋆
  VkAlgNumArrayAt (numsPtr + 65536#64) gridF ⋆
  VkAlgWordSlots (numsPtr + 65536#64 + BitVec.ofNat 64 (32 * (lvF * 13)))
    (4 * ((vkAlgMaxBivLen - lvF) * 13)) ⋆
  array64 (bivsPtr + 192#64)
    [numsPtr + 70944#64, BitVec.ofNat 64 luG, BitVec.ofNat 64 lvG, 13#64] ⋆
  VkAlgNumArrayAt (numsPtr + 70944#64) gridG ⋆
  VkAlgWordSlots (numsPtr + 70944#64 + BitVec.ofNat 64 (32 * (lvG * 13)))
    (4 * ((vkAlgMaxBivLen - lvG) * 13)) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 33) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * 33) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 12)) (4 * 7) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) 4 ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
  VkAlgWordSlots bivsPtr (4 * 2) ⋆
  VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆
  cell64 uCmpPtr uCmpV

private theorem vk_disj_vsf_pair_wp {Γ : Env}
    (hVsf : Γ.Has "brep_vkalg_poly2_v_squarefree" brepVkAlgPoly2VSquarefreeSpec)
    {arenaPtr limbsPtr tmpPtr fPtr gPtr disjOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
      uCmpPtr uCmpV : BitVec 64}
    {nCap pCap bCap rCap lu1 lv1 su1 lu2 lv2 su2 : Nat} {st st1 : VkAlgArenaState}
    {g1 g2 : List VkAlgNumModel} {mR m1 : Mem 64} {Q3 : Post [i64]} {X3 : XPost}
    {doneU : Cont [i64]} {kNext : Tup Val [i64] → Expr Val Cont [i64]}
    (hN1 : 3584 ≤ nCap) (hN2 : nCap ≤ vkAlgMaxCount)
    (hP1 : 32 ≤ pCap) (hP2 : pCap ≤ vkAlgMaxCount)
    (hB1 : 8 ≤ bCap) (hB2 : bCap ≤ vkAlgMaxCount)
    (hR1 : 16 ≤ rCap) (hR2 : rCap ≤ vkAlgMaxCount)
    (hWf : st.Wf) (hWf1 : st1.Wf) (hExt1 : st.Extends st1)
    (hG1In : VkAlgPoly2GridInArena st lu1 lv1 su1 g1)
    (hG2In : VkAlgPoly2GridInArena st lu2 lv2 su2 g2)
    (hFRoR : VkAlgPoly2RoAt fPtr lu1 lv1 su1 g1 mR)
    (hGRoR : VkAlgPoly2RoAt gPtr lu2 lv2 su2 g2 mR)
    (hm1 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 16 ⋆ cell64 disjOutPtr 0#64 ⋆
      VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
      VkAlgWordSlots numsPtr (4 * 1710) ⋆
      VkAlgPoly2BufSlot (bivsPtr + 160#64) (numsPtr + 65536#64) 13 ⋆
      VkAlgPoly2BufSlot (bivsPtr + 192#64) (numsPtr + 70944#64) 13 ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * 33) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
      VkAlgWordSlots polysPtr (4 * 22) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) 4 ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
      VkAlgWordSlots bivsPtr (4 * 2) ⋆
      VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆
      cell64 uCmpPtr uCmpV ⋆ Eq mR) m1)
    (hExit : ∀ (rcE : BitVec 64) (stE : VkAlgArenaState) (mE : Mem 64),
      vkAlgStatusOk rcE → stE.Wf → st.Extends stE →
      (VkDisjBaseHeap arenaPtr limbsPtr tmpPtr disjOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        nCap pCap bCap rCap 0 stE mR ⋆ cell64 uCmpPtr uCmpV) mE →
      wp Γ Q3 X3 (Expr.jump doneU (Arg.var rcE, ())) mE)
    (hCont : ∀ (rc3 : Tup Val [i64]) (st3 : VkAlgArenaState) (luF lvF luG lvG : Nat)
      (gridF gridG : List VkAlgNumModel) (m3 : Mem 64),
      st3.Wf → st.Extends st3 → luF ≤ 13 → 13 ≤ vkAlgMaxBivLen → lvF ≤ vkAlgMaxBivLen →
      2 ≤ lvF → gridF.length = lvF * 13 → VkAlgPoly2GridInArena st3 luF lvF 13 gridF →
      luG ≤ 13 → 13 ≤ vkAlgMaxBivLen → lvG ≤ vkAlgMaxBivLen →
      2 ≤ lvG → gridG.length = lvG * 13 → VkAlgPoly2GridInArena st3 luG lvG 13 gridG →
      vkAlgPoly2VSqfreeRel (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
        (vkAlgGridToPoly2 st3.limbs luF lvF 13 gridF) lu1 lv1 luF lvF →
      vkAlgPoly2VSqfreeRel (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2)
        (vkAlgGridToPoly2 st3.limbs luG lvG 13 gridG) lu2 lv2 luG lvG →
      (VkDisjFgHeap arenaPtr limbsPtr tmpPtr disjOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        nCap pCap bCap rCap luF lvF luG lvG st3 gridF gridG mR ⋆ cell64 uCmpPtr uCmpV) m3 →
      wp Γ Q3 X3 (kNext rc3) m3) :
    wp Γ Q3 X3
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly2_v_squarefree"
         (Arg.var arenaPtr, Arg.var fPtr, Arg.var (bivsPtr + 160#64), Arg.var scrPtr, ()) fun rc2 =>
       Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var rc2.fst) (Arg.imm 1)) fun c1 =>
       Expr.jnz (Arg.var c1.fst) (Expr.jump doneU (Arg.var rc2.fst, ()))
         (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly2_v_squarefree"
            (Arg.var arenaPtr, Arg.var gPtr, Arg.var (bivsPtr + 192#64), Arg.var scrPtr, ())
            fun rc3 =>
          Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var rc3.fst) (Arg.imm 1)) fun c2 =>
          Expr.jnz (Arg.var c2.fst) (Expr.jump doneU (Arg.var rc3.fst, ()))
            (Expr.let_ (op2 (OpCode.add i64) (Arg.var (bivsPtr + 160#64)) (Arg.imm 16)) fun pFL =>
             Expr.load i64 (Arg.var pFL.fst) fun ldFL =>
             Expr.let_ (op2 (OpCode.cmp .ult i64 .bool rfl) (Arg.var ldFL) (Arg.imm 2)) fun c3 =>
             Expr.jnz (Arg.var c3.fst) (Expr.jump doneU (Arg.imm 1, ()))
               (Expr.let_ (op2 (OpCode.add i64) (Arg.var (bivsPtr + 192#64)) (Arg.imm 16))
                  fun pGL =>
                Expr.load i64 (Arg.var pGL.fst) fun ldGL =>
                Expr.let_ (op2 (OpCode.cmp .ult i64 .bool rfl) (Arg.var ldGL) (Arg.imm 2)) fun c4 =>
                Expr.jnz (Arg.var c4.fst) (Expr.jump doneU (Arg.imm 1, ())) (kNext rc3))))) m1 := by
  have hG1In1 := vkAlgPoly2GridInArena_extends hWf hWf1 hExt1 hG1In
  apply wp_call_of_spec; apply hVsf; dsimp only [vals, Arg.val, brepVkAlgPoly2VSquarefreeSpec]
  by_cases hNullF : arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ bivsPtr + 160#64 = 0#64 ∨ scrPtr = 0#64
  · refine Or.inl ⟨hNullF, ?_⟩
    fguard
    have hF := vkAlgPoly2BufSlot_to_words
      (fperm% hm1 : (VkAlgPoly2BufSlot (bivsPtr + 160#64) _ _ ⋆ _) m1)
    have hG := vkAlgPoly2BufSlot_to_words
      (fperm% hF : (VkAlgPoly2BufSlot (bivsPtr + 192#64) _ _ ⋆ _) m1)
    exact hExit 3#64 st1 m1 vkAlg_statusOk_3 hWf1 hExt1 (fperm% hG)
  refine Or.inr ⟨fun h => hNullF (Or.inl h), fun h => hNullF (Or.inr (Or.inl h)),
    fun h => hNullF (Or.inr (Or.inr (Or.inl h))), fun h => hNullF (Or.inr (Or.inr (Or.inr h))),
    limbsPtr, tmpPtr, numsPtr + 65536#64, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, lu1, lv1, su1, 13, st1, g1, _, hG1In1, fperm% hm1,
    fun mF hmF => ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR,
      vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF)⟩, ?_⟩
  intro rc2 st2 m2 hRc2 hWf2 hExt2 h2Ok h2Err
  have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
  fguard => hNe2 hEq2
  · have hF := vkAlgPoly2BufSlot_to_words
      (fperm% (h2Err hNe2) : (VkAlgPoly2BufSlot (bivsPtr + 160#64) _ _ ⋆ _) m2)
    have hG := vkAlgPoly2BufSlot_to_words
      (fperm% hF : (VkAlgPoly2BufSlot (bivsPtr + 192#64) _ _ ⋆ _) m2)
    exact hExit rc2 st2 m2 hRc2 hWf2 hExt02 (fperm% hG)
  obtain ⟨luF, lvF, gridF, hVsfF2, hm2⟩ := h2Ok hEq2
  have hG2In2 := vkAlgPoly2GridInArena_extends hWf hWf2 hExt02 hG2In
  fsteps_straight
  apply wp_call_of_spec; apply hVsf; dsimp only [vals, Arg.val, brepVkAlgPoly2VSquarefreeSpec]
  by_cases hNullG : arenaPtr = 0#64 ∨ gPtr = 0#64 ∨ bivsPtr + 192#64 = 0#64 ∨ scrPtr = 0#64
  · refine Or.inl ⟨hNullG, ?_⟩
    fguard
    have hF := vkAlgPoly2BufGridAt_to_words
      (fperm% hm2 : (VkAlgPoly2BufGridAt (bivsPtr + 160#64) _ _ _ _ _ _ ⋆ _) m2)
    have hG := vkAlgPoly2BufSlot_to_words
      (fperm% hF : (VkAlgPoly2BufSlot (bivsPtr + 192#64) _ _ ⋆ _) m2)
    exact hExit 3#64 st2 m2 vkAlg_statusOk_3 hWf2 hExt02 (fperm% hG)
  refine Or.inr ⟨fun h => hNullG (Or.inl h), fun h => hNullG (Or.inr (Or.inl h)),
    fun h => hNullG (Or.inr (Or.inr (Or.inl h))), fun h => hNullG (Or.inr (Or.inr (Or.inr h))),
    limbsPtr, tmpPtr, numsPtr + 70944#64, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, lu2, lv2, su2, 13, st2, g2, _, hG2In2, fperm% hm2,
    fun mF hmF => ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hGRoR,
      vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF)⟩, ?_⟩
  intro rc3 st3 m3 hRc3 hWf3 hExt3 h3Ok h3Err
  have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
  fguard => hNe3 hEq3
  · have hF := vkAlgPoly2BufGridAt_to_words
      (fperm% (h3Err hNe3) : (VkAlgPoly2BufGridAt (bivsPtr + 160#64) _ _ _ _ _ _ ⋆ _) m3)
    have hG := vkAlgPoly2BufSlot_to_words
      (fperm% hF : (VkAlgPoly2BufSlot (bivsPtr + 192#64) _ _ ⋆ _) m3)
    exact hExit rc3 st3 m3 hRc3 hWf3 hExt03 (fperm% hG)
  obtain ⟨luG, lvG, gridG, hVsfG3, hm3⟩ := h3Ok hEq3
  obtain ⟨hLuF, hSuF, hLvF, hGFLen, hGFIn2, hm3Fo⟩ := vk_cd_poly2BufGridAt_open
    (fperm% hm3 : (VkAlgPoly2BufGridAt (bivsPtr + 160#64) (numsPtr + 65536#64) 13 st2 luF lvF
      gridF ⋆ _) m3)
  have hGFIn := vkAlgPoly2GridInArena_extends hWf2 hWf3 hExt3 hGFIn2
  obtain ⟨hLuG, hSuG, hLvG, hGGLen, hGGIn, hm3Go⟩ := vk_cd_poly2BufGridAt_open
    (fperm% hm3Fo : (VkAlgPoly2BufGridAt (bivsPtr + 192#64) (numsPtr + 70944#64) 13 st3 luG lvG
      gridG ⋆ _) m3)
  rcases vk_poly2Buf_parts_to_ro hLuF hSuF hLvF hGFLen (fperm% hm3Go) with
    ⟨_, _, _, _, _, _, _, hLdFsfLv, _, _⟩
  rcases vk_poly2Buf_parts_to_ro hLuG hSuG hLvG hGGLen (fperm% hm3Go) with
    ⟨_, _, _, _, _, _, _, hLdGsfLv, _, _⟩
  have hVsfF3 : VkAlgHide (vkAlgPoly2VSqfreeRel (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
      (vkAlgGridToPoly2 st3.limbs luF lvF 13 gridF) lu1 lv1 luF lvF) := ⟨by
    rcases hFRoR with ⟨_, h1, _, _, hGL1, _⟩
    rw [vkAlgGridToPoly2_extends hWf hWf1 hExt1 h1 hGL1 hG1In] at hVsfF2
    rwa [vkAlgGridToPoly2_extends hWf2 hWf3 hExt3 hLuF hGFLen hGFIn2]⟩
  have hVsfG3' : VkAlgHide (vkAlgPoly2VSqfreeRel (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2)
      (vkAlgGridToPoly2 st3.limbs luG lvG 13 gridG) lu2 lv2 luG lvG) := ⟨by
    rcases hGRoR with ⟨_, h2, _, _, hGL2, _⟩
    rwa [vkAlgGridToPoly2_extends hWf hWf2 hExt02 h2 hGL2 hG2In] at hVsfG3⟩
  have hm3Hide : VkAlgHide _ := ⟨hm3Go⟩; clear hm3 hm3Fo hm3Go
  fsteps_straight; apply vkAlg_wp_load64 hLdFsfLv; fguard => _ hLvFGe2
  · have hF := vk_poly2Buf_parts_to_words hLvF hGFLen (fperm% hm3Hide.val)
    have hG := vk_poly2Buf_parts_to_words hLvG hGGLen (fperm% hF)
    exact hExit 1#64 st3 m3 vkAlg_statusOk_1 hWf3 hExt03 (fperm% hG)
  fsteps_straight; apply vkAlg_wp_load64 hLdGsfLv; fguard => _ hLvGGe2
  · have hF := vk_poly2Buf_parts_to_words hLvF hGFLen (fperm% hm3Hide.val)
    have hG := vk_poly2Buf_parts_to_words hLvG hGGLen (fperm% hF)
    exact hExit 1#64 st3 m3 vkAlg_statusOk_1 hWf3 hExt03 (fperm% hG)
  have hLvF2 : 2 ≤ lvF := by
    have hMaxB : vkAlgMaxBivLen = 13 := rfl
    have := vkAlg_bv64_ofNat_toNat (n := lvF) (by omega)
    have : (2#64 : BitVec 64).toNat = 2 := rfl; omega
  have hLvG2 : 2 ≤ lvG := by
    have hMaxB : vkAlgMaxBivLen = 13 := rfl
    have := vkAlg_bv64_ofNat_toNat (n := lvG) (by omega)
    have : (2#64 : BitVec 64).toNat = 2 := rfl; omega
  exact hCont (rc3, ()) st3 luF lvF luG lvG gridF gridG m3 hWf3 hExt03
    hLuF hSuF hLvF hLvF2 hGFLen hGFIn hLuG hSuG hLvG hLvG2 hGGLen hGGIn
    hVsfF3.val hVsfG3'.val (fperm% hm3Hide.val)

private theorem vk_disj_ucont_merge_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    {arenaPtr limbsPtr tmpPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr kVal : BitVec 64}
    {nCap pCap bCap rCap : Nat} {st stJ : VkAlgArenaState}
    {done ucCs : List VkAlgNumModel} {F : Mem 64 → Prop} {mR mPv1 : Mem 64}
    {Q3 : Post [i64]} {X3 : XPost} {doneH : Cont [i64]} {Jif : Cont [i64]}
    (hN1 : 3584 ≤ nCap) (hN2 : nCap ≤ vkAlgMaxCount)
    (hP1 : 32 ≤ pCap) (hP2 : pCap ≤ vkAlgMaxCount)
    (hB1 : 8 ≤ bCap) (hB2 : bCap ≤ vkAlgMaxCount)
    (hR1 : 16 ≤ rCap) (hR2 : rCap ≤ vkAlgMaxCount)
    (hWfJ : stJ.Wf) (hExt0J : st.Extends stJ)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 12 ⋆
      VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
      VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgPoly1BufAt (polysPtr + 608#64) (numsPtr + 82816#64) 33 stJ done ⋆
      VkAlgPoly1BufSlot (polysPtr + 640#64) (numsPtr + 83872#64) 33 ⋆
      VkAlgPoly1BufAt (polysPtr + 672#64) (numsPtr + 84928#64) 33 stJ ucCs ⋆
      F ⋆ Eq mR) mPv1)
    (hExit : ∀ (rcE : BitVec 64) (stE : VkAlgArenaState) (mE : Mem 64),
      vkAlgStatusOk rcE → stE.Wf → st.Extends stE →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
       VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
       VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgPoly1BufSlot (polysPtr + 608#64) (numsPtr + 82816#64) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + 640#64) (numsPtr + 83872#64) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + 672#64) (numsPtr + 84928#64) 33 ⋆
       F ⋆ Eq mR) mE →
      wp Γ Q3 X3 (Expr.jump doneH (Arg.var rcE, ())) mE)
    (hCont : ∀ (rcU : BitVec 64) (stU : VkAlgArenaState) (ucU : List VkAlgNumModel) (mU : Mem 64),
      stU.Wf → stJ.Extends stU →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stU 12 ⋆
       VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
       VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgPoly1BufSlot (polysPtr + 608#64) (numsPtr + 82816#64) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + 640#64) (numsPtr + 83872#64) 33 ⋆
       VkAlgPoly1BufAt (polysPtr + 672#64) (numsPtr + 84928#64) 33 stU ucU ⋆
       F ⋆ Eq mR) mU →
      wp Γ Q3 X3 (Expr.jump Jif (Arg.var rcU, ())) mU) :
    wp Γ Q3 X3
      (Expr.group (sig := [[i64, i64]])
        (fun _ => Blocks.cons (fun (p : Tup Val [i64, i64]) =>
          Expr.jump Jif (Arg.var p.fst, ())) Blocks.nil)
        fun Js =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var (polysPtr + 672#64)) (Arg.imm 8)) fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ (op2 (OpCode.cmp .eq i64 .bool rfl) (Arg.var ld) (Arg.imm 0)) fun p_1 =>
        Expr.jnz (Arg.var p_1.fst)
          (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_prim_part"
             (Arg.var arenaPtr, Arg.var (polysPtr + 608#64), Arg.var (polysPtr + 672#64), ())
             fun rcP =>
           Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var rcP.fst) (Arg.imm 1)) fun c1 =>
           Expr.jnz (Arg.var c1.fst) (Expr.jump doneH (Arg.var rcP.fst, ()))
             (Expr.jump Js.fst (Arg.var rcP.fst, Arg.var kVal, ())))
          (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_gcd_prs"
             (Arg.var arenaPtr, Arg.var (polysPtr + 672#64), Arg.var (polysPtr + 608#64),
              Arg.var (polysPtr + 640#64), Arg.var scrPtr, ()) fun rcG =>
           Expr.let_ (op2 (OpCode.cmp .ne i64 .bool rfl) (Arg.var rcG.fst) (Arg.imm 1)) fun c2 =>
           Expr.jnz (Arg.var c2.fst) (Expr.jump doneH (Arg.var rcG.fst, ()))
             (Expr.group (sig := [[i64]])
                (fun Js_1 => Blocks.cons (fun (p : Tup Val [i64]) =>
                  Expr.let_ (op2 (OpCode.add i64) (Arg.var (polysPtr + 640#64)) (Arg.imm 8))
                    fun p_1 =>
                  Expr.load i64 (Arg.var p_1.fst) fun ld =>
                  Expr.let_ (op2 (OpCode.cmp .ult i64 .bool rfl) (Arg.var p.fst) (Arg.var ld))
                    fun p_2 =>
                  Expr.jnz (Arg.var p_2.fst)
                    (Expr.load i64 (Arg.var (polysPtr + 672#64)) fun ld_u =>
                     Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p_3 =>
                     Expr.let_ (op2 (OpCode.add i64) (Arg.var ld_u) (Arg.var p_3.fst)) fun p_4 =>
                     Expr.load i64 (Arg.var (polysPtr + 640#64)) fun ld_s =>
                     Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p_5 =>
                     Expr.let_ (op2 (OpCode.add i64) (Arg.var ld_s) (Arg.var p_5.fst)) fun p_6 =>
                     Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                       (Arg.var p_4.fst, Arg.var p_6.fst, ()) fun _ =>
                     Expr.let_ (op2 (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1)) fun p_8 =>
                     Expr.jump Js_1.fst (Arg.var p_8.fst, ()))
                    (Expr.let_ (op2 (OpCode.add i64) (Arg.var (polysPtr + 640#64)) (Arg.imm 8))
                       fun p_3 =>
                     Expr.load i64 (Arg.var p_3.fst) fun ld_l =>
                     Expr.let_ (op2 (OpCode.add i64) (Arg.var (polysPtr + 672#64)) (Arg.imm 8))
                       fun p_4 =>
                     Expr.store (t := i64) (Arg.var ld_l) (Arg.var p_4.fst)
                       (Expr.jump Js.fst (Arg.var rcG.fst, Arg.var p.fst, ())))) Blocks.nil)
                fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, ())))) mPv1 := by
  obtain ⟨hPvLen, hPvCap, hPvIn, _, pvPadF, hmPvO2⟩ := vk_poly1BufAt_open
    (fperm% hm : (VkAlgPoly1BufAt (polysPtr + 608#64) _ 33 stJ done ⋆ _) mPv1)
  obtain ⟨hUcLen, hUcCap, hUcIn, _, ucPadF, hmUcO2⟩ := vk_poly1BufAt_open
    (fperm% hmPvO2 : (VkAlgPoly1BufAt (polysPtr + 672#64) _ 33 stJ ucCs ⋆ _) mPv1)
  rcases vk_poly1Buf_parts_to_ro hUcLen hUcCap (fperm% hmUcO2) with
    ⟨_, _, _, _, _, hLdUcLen, _, _, _⟩
  have hmUcO2Hide : VkAlgHide _ := ⟨hmUcO2⟩; clear hmPvO2 hmUcO2
  apply wp_join_group (ts := [i64, i64]) (P := fun (rcU, _, ()) mU =>
    ∃ (stU : VkAlgArenaState) (ucU : List VkAlgNumModel),
      stU.Wf ∧ stJ.Extends stU ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stU 12 ⋆
       VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
       VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgPoly1BufSlot (polysPtr + 608#64) (numsPtr + 82816#64) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + 640#64) (numsPtr + 83872#64) 33 ⋆
       VkAlgPoly1BufAt (polysPtr + 672#64) (numsPtr + 84928#64) 33 stU ucU ⋆
       F ⋆ Eq mR) mU)
  · rintro _Juc ⟨rcU, _, ⟨⟩⟩ mU ⟨stU, ucU, hWfU, hExtJU, hmU⟩
    exact hCont rcU stU ucU mU hWfU hExtJU hmU
  intro Juc hJuc
  fsteps_straight; apply vkAlg_wp_load64 hLdUcLen; fsteps_straight; fguard => _ _
  · have hmUcSl := vk_poly1Buf_parts_to_slot hUcLen hUcCap (fperm% hmUcO2Hide.val)
    apply wp_call_of_spec; apply hPrim; dsimp only [vals, Arg.val, brepVkAlgPoly1PrimPartSpec]
    refine ⟨limbsPtr, tmpPtr, numsPtr + 84928#64, stJ, ⟨done, 33, pvPadF.toNat⟩,
      33, _, hPvIn, fperm% hmUcSl,
      fun mF hmF => vk_poly1Buf_parts_to_ro hPvLen hPvCap (fperm% hmF), ?_⟩
    intro rcP stP mP hRcP hWfP hExtJP hPOk hPErr
    have hExt0P := vkAlgArenaExtends_trans hExt0J hExtJP
    fguard => hNeP hEqP
    · exact hExit rcP stP mP hRcP hWfP hExt0P
        (fperm% (vk_poly1Buf_parts_to_slot hPvLen hPvCap (fperm% (hPErr hNeP))))
    obtain ⟨ucNew, _, hmP⟩ := hPOk hEqP
    have hmP' := vk_poly1Buf_parts_to_slot hPvLen hPvCap (fperm% hmP)
    fsteps_straight; exact hJuc (rcP, _, ()) mP ⟨stP, ucNew, hWfP, hExtJP, fperm% hmP'⟩
  · have hmGcdC := vk_disj_gcd_carve (fperm% hmUcO2Hide.val :
      (VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ _) _)
    apply wp_call_of_spec; apply hGcd; dsimp only [vals, Arg.val, brepVkAlgPoly1GcdPrsSpec]
    by_cases hNullGcd : arenaPtr = 0#64 ∨ polysPtr + 672#64 = 0#64 ∨
        polysPtr + 608#64 = 0#64 ∨ polysPtr + 640#64 = 0#64 ∨ scrPtr = 0#64
    · refine Or.inl ⟨hNullGcd, ?_⟩
      fguard
      exact hExit 3#64 stJ mPv1 vkAlg_statusOk_3 hWfJ hExt0J
        (fperm% (vk_poly1Buf_parts_to_slot hPvLen hPvCap (fperm%
          (vk_poly1Buf_parts_to_slot hUcLen hUcCap (fperm%
            (vk_disj_gcd_uncarve (fperm% hmGcdC)))))))
    refine Or.inr ⟨fun h => hNullGcd (Or.inl h), fun h => hNullGcd (Or.inr (Or.inl h)),
      fun h => hNullGcd (Or.inr (Or.inr (Or.inl h))),
      fun h => hNullGcd (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      fun h => hNullGcd (Or.inr (Or.inr (Or.inr (Or.inr h)))),
      limbsPtr, tmpPtr, numsPtr + 83872#64, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, 33, stJ, ⟨ucCs, 33, ucPadF.toNat⟩,
      ⟨done, 33, pvPadF.toNat⟩, _, hUcIn, hPvIn, fperm% hmGcdC,
      fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hUcLen hUcCap (fperm% hmF),
        vk_poly1Buf_parts_to_ro hPvLen hPvCap (fperm% hmF),
        vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF)⟩, ?_⟩
    intro rcG stG mG hRcG hWfG hExtJG hGOk hGErr
    have hExt0G := vkAlgArenaExtends_trans hExt0J hExtJG
    fguard => hNeG hEqG
    · exact hExit rcG stG mG hRcG hWfG hExt0G
        (fperm% (vk_poly1Buf_parts_to_slot hPvLen hPvCap (fperm%
          (vk_poly1Buf_parts_to_slot hUcLen hUcCap (fperm%
            (vk_disj_gcd_uncarve (fperm% (hGErr hNeG))))))))
    obtain ⟨sfvCs, _, _, hmG⟩ := hGOk hEqG
    have hmGU := vk_disj_gcd_uncarve (fperm% hmG)
    have hmGPvSl := vk_poly1Buf_parts_to_slot hPvLen hPvCap (fperm% hmGU)
    have hmGUcSl := vk_poly1Buf_parts_to_slot hUcLen hUcCap (fperm% hmGPvSl)
    exact vk_disj_copy_sfv_wp hCopy (fperm% hmGUcSl) fun kEnd done2 m1 hm1 => by
      fsteps_straight; exact hJuc (rcG, kEnd, ()) m1 ⟨stG, done2, hWfG, hExtJG, fperm% hm1⟩

/-! ## 5. Function 23: `brep_vkalg_check_alg_curves_disjoint_wp` -/

public theorem brep_vkalg_check_alg_curves_disjoint_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hResV : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec)
    (hVsf : Γ.Has "brep_vkalg_poly2_v_squarefree" brepVkAlgPoly2VSquarefreeSpec) :
    ∀ xs m Q X, brepVkAlgCheckAlgCurvesDisjointSpec xs m Q X →
      Func.wp Γ brep_vkalg_check_alg_curves_disjoint.body xs m Q X := by
  dsimp [brep_vkalg_check_alg_curves_disjoint]
  rintro ⟨arenaPtr, fPtr, gPtr, rngPtr, disjOutPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_check_alg_curves_disjoint_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hFP, hGP, hRP, hDP, hSP,
      lu1, lv1, su1, lu2, lv2, su2, st, g1, g2, rng, oldDisj, R,
      hG1In, hG2In, hULN, hULD, hURN, hURD, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaAt arenaPtr st ⋆ cell64 disjOutPtr oldDisj ⋆
      VkAlgScratchAt scrPtr) ⋆ R) m)
  have hmEq0 : (VkAlgArenaAt arenaPtr st ⋆ cell64 disjOutPtr oldDisj ⋆
      VkAlgScratchAt scrPtr ⋆ Eq mR) m := fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hFRoR, hGRoR, hRngRoR⟩ := hRoR mR hRm
  obtain ⟨limbsPtr, tmpPtr, hmAr⟩ := vkAlgArenaAt_open
    (fperm% hmEq0 : (VkAlgArenaAt arenaPtr st ⋆ _) m)
  obtain ⟨numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    hN1, hN2, hP1, hP2, hB1, hB2, hR1, hR2, hmScr⟩ :=
    vk_cert_scr_open (fperm% hmAr : (VkAlgScratchAt scrPtr ⋆ _) m)
  have hScrRo0 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmScr)
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hNCap64 := vkAlg_bv64_ofNat_toNat (n := nCap) (by omega)
  have hPCap64 := vkAlg_bv64_ofNat_toNat (n := pCap) (by omega)
  have hBCap64 := vkAlg_bv64_ofNat_toNat (n := bCap) (by omega)
  have hClose : ∀ {st' : VkAlgArenaState} {dv : Nat} {m' : Mem 64},
      VkDisjBaseHeap arenaPtr limbsPtr tmpPtr disjOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        nCap pCap bCap rCap dv st' mR m' →
      (VkAlgArenaAt arenaPtr st' ⋆ cell64 disjOutPtr (BitVec.ofNat 64 dv) ⋆
       VkAlgScratchAt scrPtr ⋆ R) m' := fun hm' => by
    unfold VkDisjBaseHeap at hm'
    have hS := vk_cert_scr_close hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm')
    have hA := vkAlgArenaAt_close
      (fperm% hS : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr _ 16 ⋆ _) _)
    exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hA : (_ ⋆ Eq mR) _))
  obtain ⟨okD0, hmD0⟩ := store_cell64 0#64 (fperm% hmScr : (cell64 disjOutPtr oldDisj ⋆ _) m)
  have hP12_0 := vkAlg_prefix16_open12 (fperm% hmD0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)
  have hWf : st.Wf := by
    have hL := vk_prefix12_to_limbs (fperm% hP12_0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) _)
    exact (vkAlgArenaLimbsAt_open
      (fperm% hL : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) _)).1
  have hB5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
  have hB6 := vkAlg_bv64_idx32_k (k := 6#64) (c := 192#64)
  have hN2048 := vkAlg_bv64_idx32_k (k := 2048#64) (c := 65536#64)
  have hN2217 := vkAlg_bv64_idx32_k (k := 2217#64) (c := 70944#64)
  have hP22 := vkAlg_bv64_idx32_k (k := 22#64) (c := 704#64)
  have hN2687 := vkAlg_bv64_idx32_k (k := 2687#64) (c := 85984#64)
  have hmP12Hide : VkAlgHide _ := ⟨hP12_0⟩
  clear hm0 hmEq0 hmAr hmScr hmD0 hP12_0
  fguard; fguard; fguard; fguard; fguard; fguard
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.1; fguard
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.1; fguard
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.1; fguard
  fsteps_straight; apply vkAlg_wp_store64_imm okD0; fsteps_straight
  rename_i uCmpPtr bsU _ hLenU mU0 hmU0 doneU hdoneU
  obtain ⟨okU0, hmU⟩ := vk_stack8_enter0 hLenU hmP12Hide.val hmU0
  have hmUHide : VkAlgHide _ := ⟨hmU⟩; clear hmU hmU0 hmP12Hide
  apply vkAlg_wp_store64_imm okU0; fsteps_straight
  apply wp_call_of_spec; apply hRatCmp; dsimp only [vals, Arg.val, brepVkAlgRatCmpSpec]
  refine ⟨limbsPtr, tmpPtr, st, rng.uL, rng.uR, 0#64, _, hULN, hULD, hURN, hURD,
    fperm% hmUHide.val,
    fun mF hmF => vkAlgRatRangeRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hRngRoR, ?_⟩
  intro rc1 st1 m1 hRc1 hWf1 hExt1 h1Ok h1Err
  fguard => hNe1 hEq1
  · fsteps_straight
    exact vk_stack8_exit (fperm% (h1Err hNe1) : (cell64 uCmpPtr 0#64 ⋆ _) m1) fun m' hm' =>
      hQ rc1 0 st1 m' (vkAlg_statusOk_of_135 hRc1) hWf1 hExt1
        ⟨Nat.zero_le 1, fun _ h => absurd h (by decide),
         hClose (fperm% (vkAlg_prefix16_close12 (fperm% hm')))⟩
  obtain ⟨hULDPos, hULDNeg, hURDPos, hURDNeg, hm1⟩ := h1Ok hEq1
  have hULIn : VkAlgRatInArena st rng.uL := ⟨hULN, hULD, hULDPos, hULDNeg⟩
  have hURIn : VkAlgRatInArena st rng.uR := ⟨hURN, hURD, hURDPos, hURDNeg⟩
  have hm1_16 := vkAlg_prefix16_close12 (fperm% hm1)
  have hLdUcmp := loadVal_cell64 (fperm% hm1_16 : (cell64 uCmpPtr _ ⋆ _) m1)
  have hm1Hide : VkAlgHide _ := ⟨hm1_16⟩; clear hm1 hm1_16
  fsteps_straight; apply vkAlg_wp_load64 hLdUcmp; fguard => _ hUCmpLt
  · fsteps_straight
    exact vk_stack8_exit (fperm% hm1Hide.val : (cell64 uCmpPtr _ ⋆ _) m1) fun m' hm' =>
      hQ 3#64 0 st1 m' vkAlg_statusOk_3 hWf1 hExt1
        ⟨Nat.zero_le 1, fun _ h => absurd h (by decide), hClose (fperm% hm')⟩
  have hULtR : VkAlgHide (vkAlgRatToReal (rng.uL.toRat st.limbs) <
      vkAlgRatToReal (rng.uR.toRat st.limbs)) := ⟨by
    have h3 := vk_intSign_cases ((rng.uL.toRat st.limbs).num * (rng.uR.toRat st.limbs).den -
      (rng.uR.toRat st.limbs).num * (rng.uL.toRat st.limbs).den)
    have hm1 : vkAlgRatCmp (rng.uL.toRat st.limbs) (rng.uR.toRat st.limbs) = -1 := by
      unfold vkAlgRatCmp at hUCmpLt ⊢
      rcases h3 with h | h | h <;> rw [h] at hUCmpLt ⊢ <;>
        first | rfl | exact absurd hUCmpLt (by decide)
    exact vkReal_ratCmp_lt_real (vkReal_rat_valid hULIn) (vkReal_rat_valid hURIn) hm1⟩
  have hScrRo1 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm1Hide.val)
  obtain ⟨of0, of1, of2, of3, hmF0⟩ := vkAlgPoly2BufSlot_init4_steps (hdrPtr := bivsPtr + 160#64)
    (bufPtr := numsPtr + 65536#64) (su := 13) (by decide)
    (fperm% hm1Hide.val : (VkAlgWordSlots (bivsPtr + 160#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 65536#64) (4 * (vkAlgMaxBivLen * 13)) ⋆ _) m1)
  obtain ⟨og0, og1, og2, og3, hmG0⟩ := vkAlgPoly2BufSlot_init4_steps (hdrPtr := bivsPtr + 192#64)
    (bufPtr := numsPtr + 70944#64) (su := 13) (by decide)
    (fperm% hmF0 : (VkAlgWordSlots (bivsPtr + 192#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 70944#64) (4 * (vkAlgMaxBivLen * 13)) ⋆ _) _)
  have hScrRoF := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmF0)
  have hmG0Hide : VkAlgHide _ := ⟨hmG0⟩; clear hmF0 hmG0 hm1Hide
  fsteps_straight; apply vkAlg_wp_load64 hScrRo1.2.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo1.2.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo1.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hB5, hN2048]; apply vkAlg_wp_store64 of0
  fsteps_straight; apply vkAlg_wp_store64_imm of1
  fsteps_straight; apply vkAlg_wp_store64_imm of2
  fsteps_straight; apply vkAlg_wp_store64_imm of3
  fsteps_straight; apply vkAlg_wp_load64 hScrRoF.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hB6, hN2217]; apply vkAlg_wp_store64 og0
  fsteps_straight; apply vkAlg_wp_store64_imm og1
  fsteps_straight; apply vkAlg_wp_store64_imm og2
  fsteps_straight; apply vkAlg_wp_store64_imm og3; fsteps_straight
  apply vk_disj_vsf_pair_wp hVsf hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 hWf hWf1 hExt1
    hG1In hG2In hFRoR hGRoR (fperm% hmG0Hide.val)
    (fun rcE stE mE hRcE hWfE hExtE hmE => by
      fsteps_straight
      exact vk_stack8_exit (fperm% hmE : (cell64 uCmpPtr _ ⋆ _) mE) fun m' hm' =>
        hQ rcE 0 stE m' hRcE hWfE hExtE
          ⟨Nat.zero_le 1, fun _ h => absurd h (by decide), hClose (fperm% hm')⟩)
  intro _rc3 st3 luF lvF luG lvG gridF gridG m3 hWf3 hExt03
    hLuF hSuF hLvF hLvF2 hGFLen hGFIn hLuG hSuG hLvG hLvG2 hGGLen hGGIn hVsfF hVsfG hm3Go
  have hScrRo3 := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hm3Go)
  have hCloseFG : ∀ {stE : VkAlgArenaState} {mE : Mem 64},
      VkDisjFgHeap arenaPtr limbsPtr tmpPtr disjOutPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr
        nCap pCap bCap rCap luF lvF luG lvG stE gridF gridG mR mE →
      (VkAlgArenaAt arenaPtr stE ⋆ cell64 disjOutPtr 0#64 ⋆ VkAlgScratchAt scrPtr ⋆ R) mE :=
      fun hmE => by
    unfold VkDisjFgHeap at hmE
    have hF := vk_poly2Buf_parts_to_words hLvF hGFLen (fperm% hmE)
    have hG := vk_poly2Buf_parts_to_words hLvG hGGLen (fperm% hF)
    exact hClose (by unfold VkDisjBaseHeap; exact fperm% hG)
  have hm3Uc := vk_disj_ucont_carve (fperm% hm3Go :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
     VkAlgWordSlots polysPtr (4 * 22) ⋆ _) m3)
  obtain ⟨opv0, opv2, opv1, hmPv⟩ := vkAlgPoly1BufSlot_init3_steps (hdrPtr := polysPtr + 608#64)
    (bufPtr := numsPtr + 82816#64) (cap := 33) (by decide)
    (fperm% hm3Uc : (VkAlgWordSlots (polysPtr + 608#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 82816#64) (4 * 33) ⋆ _) m3)
  obtain ⟨osv0, osv2, osv1, hmSv⟩ := vkAlgPoly1BufSlot_init3_steps (hdrPtr := polysPtr + 640#64)
    (bufPtr := numsPtr + 83872#64) (cap := 33) (by decide)
    (fperm% hmPv : (VkAlgWordSlots (polysPtr + 640#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 83872#64) (4 * 33) ⋆ _) _)
  obtain ⟨ouc0, ouc2, ouc1, hmUc⟩ := vkAlgPoly1BufSlot_init3_steps (hdrPtr := polysPtr + 672#64)
    (bufPtr := numsPtr + 84928#64) (cap := 33) (by decide)
    (fperm% hmSv : (VkAlgWordSlots (polysPtr + 672#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 84928#64) (4 * 33) ⋆ _) _)
  have hScrRoPv := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmPv)
  have hScrRoSv := vk_cert_scr_rest_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hmSv)
  have hP19 := vkAlg_bv64_idx32_k (k := 19#64) (c := 608#64)
  have hP20 := vkAlg_bv64_idx32_k (k := 20#64) (c := 640#64)
  have hP21 := vkAlg_bv64_idx32_k (k := 21#64) (c := 672#64)
  have hN2588 := vkAlg_bv64_idx32_k (k := 2588#64) (c := 82816#64)
  have hN2621 := vkAlg_bv64_idx32_k (k := 2621#64) (c := 83872#64)
  have hN2654 := vkAlg_bv64_idx32_k (k := 2654#64) (c := 84928#64)
  fsteps_straight; apply vkAlg_wp_load64 hScrRo3.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo3.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo3.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo3.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hP19, hN2588]; apply vkAlg_wp_store64 opv0
  fsteps_straight; apply vkAlg_wp_store64_imm opv2
  fsteps_straight; apply vkAlg_wp_store64_imm opv1
  fsteps_straight; apply vkAlg_wp_load64 hScrRoPv.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hP20, hN2621]; apply vkAlg_wp_store64 osv0
  fsteps_straight; apply vkAlg_wp_store64_imm osv2
  fsteps_straight; apply vkAlg_wp_store64_imm osv1
  fsteps_straight; apply vkAlg_wp_load64 hScrRoSv.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hP21, hN2654]; apply vkAlg_wp_store64 ouc0
  fsteps_straight; apply vkAlg_wp_store64_imm ouc2
  fsteps_straight; apply vkAlg_wp_store64_imm ouc1; fsteps_straight
  rename_i cntPtr bsC _ hLenC mC0 hmC0 doneC hdoneC
  obtain ⟨okC0, hmC⟩ := vk_stack8_enter0 hLenC hmUc hmC0
  apply vkAlg_wp_store64_imm okC0; fsteps_straight
  rename_i sHiPtr bsH _ hLenH mH0 hmH0 doneH hdoneH
  obtain ⟨okH0, hmH⟩ := vk_stack8_enter0 hLenH hmC hmH0
  have hmH12 := vkAlg_prefix16_open12 (fperm% hmH : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _)
  have hmHHide : VkAlgHide _ := ⟨hmH12⟩; clear hm3Go hm3Uc hmPv hmSv hmUc hmC hmC0 hmH hmH12 hmH0
  apply vkAlg_wp_store64_imm okH0; fsteps_straight
  let uCmpV := BitVec.ofInt 64 (vkAlgRatCmp (rng.uL.toRat st.limbs) (rng.uR.toRat st.limbs))
  let FSide := VkDisjFSide tmpPtr disjOutPtr numsPtr polysPtr bivsPtr ratsPtr uCmpPtr uCmpV
    luF lvF luG lvG gridF gridG
  have hExitUc : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {mE : Mem 64} {cntV sHiV : BitVec 64},
      vkAlgStatusOk rcE → stE.Wf → st.Extends stE →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
       VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
       VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgPoly1BufSlot (polysPtr + 608#64) (numsPtr + 82816#64) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + 640#64) (numsPtr + 83872#64) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + 672#64) (numsPtr + 84928#64) 33 ⋆
       cell64 cntPtr cntV ⋆ cell64 sHiPtr sHiV ⋆ FSide ⋆ Eq mR) mE →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region sHiPtr 8) m_out ∧ doneH r m')
        (fun f cs xs => (fun f cs xs => (fun f cs xs => X f cs xs ⋆ region uCmpPtr 8) f cs xs ⋆
          region cntPtr 8) f cs xs ⋆ region sHiPtr 8)
        (Expr.jump doneH (Arg.var rcE, ())) mE :=
    fun {rcE} {stE} {mE} _ _ hRcE hWfE hExtE hmE => by
    fsteps_straight
    exact vk_stack8_exit3 hdoneU hdoneC (fperm% hmE) fun m''' hm''' => by
      have h16 := vkAlg_prefix16_close12 (fperm% hm''')
      have hW1 := vkAlgPoly1BufSlot_to_words
        (fperm% h16 : (VkAlgPoly1BufSlot (polysPtr + 608#64) _ _ ⋆ _) m''')
      have hW2 := vkAlgPoly1BufSlot_to_words
        (fperm% hW1 : (VkAlgPoly1BufSlot (polysPtr + 640#64) _ _ ⋆ _) m''')
      have hW3 := vkAlgPoly1BufSlot_to_words
        (fperm% hW2 : (VkAlgPoly1BufSlot (polysPtr + 672#64) _ _ ⋆ _) m''')
      have hUn := vk_disj_ucont_uncarve (fperm% hW3)
      exact hQ rcE 0 stE m''' hRcE hWfE hExtE
        ⟨Nat.zero_le 1, fun _ h => absurd h (by decide), hCloseFG (fperm% hUn)⟩
  floop_inv
    (inv := fun (_, side, ()) mlS => side.toNat ≤ 2 ∧
      ∃ (stS : VkAlgArenaState) (cntV sHiV : BitVec 64),
        stS.Wf ∧ st3.Extends stS ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stS 12 ⋆
         VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
         VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgPoly1BufSlot (polysPtr + 608#64) (numsPtr + 82816#64) 33 ⋆
         VkAlgPoly1BufSlot (polysPtr + 640#64) (numsPtr + 83872#64) 33 ⋆
         VkAlgPoly1BufSlot (polysPtr + 672#64) (numsPtr + 84928#64) 33 ⋆
         cell64 cntPtr cntV ⋆ cell64 sHiPtr sHiV ⋆ FSide ⋆ Eq mR) mlS)
    (μ := fun (_, side, ()) => 2 - side.toNat)
  · fjump; exact ⟨Nat.zero_le 2, st3, 0#64, 0#64, hWf3, vkAlgArenaExtends_refl st3,
      fperm% hmHHide.val⟩
  rename_i mlS ihSide hSideLe stS cntV sHiV hWfS hExt3S hmS
  have hExt0S := vkAlgArenaExtends_trans hExt03 hExt3S
  have hmSHide : VkAlgHide _ := ⟨hmS⟩; clear hmS
  fsteps_straight; fguard => hSideLt _
  · have hSideLt2 : side.toNat < 2 := by have : (2#64 : BitVec 64).toNat = 2 := rfl; omega
    have hSide1 : (side + 1).toNat = side.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
    apply wp_join_group (ts := [i64]) (P := fun (curPtr, ()) mP => mP = mlS ∧
      ∃ luC lvC suC gC, VkAlgPoly2GridInArena stS luC lvC suC gC ∧
        VkAlgPoly2RoAt curPtr luC lvC suC gC mR)
    · rintro _Jcur ⟨curPtr, ⟨⟩⟩ mP ⟨rfl, luC, lvC, suC, gC, hGCIn, hGCRoR⟩
      obtain ⟨okUc0, hmUc0⟩ := vk_poly1BufSlot_set_len0 (st := stS)
        (fperm% hmSHide.val : (VkAlgPoly1BufSlot (polysPtr + 672#64) _ 33 ⋆ _) mP)
      have hmUc0Hide : VkAlgHide _ := ⟨hmUc0⟩; clear hmUc0
      fsteps_straight; apply vkAlg_wp_store64_imm okUc0; fsteps_straight
      have hGCRoR' := hGCRoR
      rcases hGCRoR' with ⟨curCPtr, hLuC, hSuC, hLvC, hGCLen, hLdCurCR, _, _, _, _⟩
      have hMaxB : vkAlgMaxBivLen = 13 := rfl
      floop_inv
        (inv := fun (_, j, ()) mlJ => j.toNat ≤ lvC ∧
          ∃ (stJ : VkAlgArenaState) (ucCs : List VkAlgNumModel),
            stJ.Wf ∧ stS.Extends stJ ∧
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 12 ⋆
             VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
             VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
             VkAlgPoly1BufSlot (polysPtr + 608#64) (numsPtr + 82816#64) 33 ⋆
             VkAlgPoly1BufSlot (polysPtr + 640#64) (numsPtr + 83872#64) 33 ⋆
             VkAlgPoly1BufAt (polysPtr + 672#64) (numsPtr + 84928#64) 33 stJ ucCs ⋆
             cell64 cntPtr cntV ⋆ cell64 sHiPtr sHiV ⋆ FSide ⋆ Eq mR) mlJ)
        (μ := fun (_, j, ()) => lvC - j.toNat)
      · fjump; exact ⟨Nat.zero_le _, stS, [], hWfS, vkAlgArenaExtends_refl stS,
          fperm% hmUc0Hide.val⟩
      rename_i mlJ ihJ hJLe stJ ucCs hWfJ hExtSJ hmJ
      have hExt3J := vkAlgArenaExtends_trans hExt3S hExtSJ
      have hExt0J := vkAlgArenaExtends_trans hExt0S hExtSJ
      have hCurRoJ := vkAlgPoly2RoAt_lift (fperm% hmJ : (_ ⋆ Eq mR) mlJ) hGCRoR
      rcases hCurRoJ with ⟨_, _, _, _, _, hLdCurCJ, hLdCurLuJ, hLdCurLvJ, hLdCurSuJ, _⟩
      have hmJHide : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
      fsteps_straight; apply vkAlg_wp_load64 hLdCurLvJ; fsteps_straight; fguard => hJLt _
      · have hJLtLv : j.toNat < lvC := by
          have := vkAlg_bv64_ofNat_toNat (n := lvC) (by omega); omega
        have hJ1 : (j + 1).toNat = j.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
        have hJSu : j.toNat * suC ≤ 169 :=
          Nat.mul_le_mul (show j.toNat ≤ 13 by omega) (show suC ≤ 13 by omega)
        fsteps_straight; apply vkAlg_wp_load64 hLdCurLuJ; fsteps_straight
        floop_inv (inv := fun (rl, ()) mlTr => mlTr = mlJ ∧ rl.toNat ≤ luC)
          (μ := fun (rl, ()) => rl.toNat)
        · fjump; exact ⟨rfl, by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact Nat.le_refl _⟩
        rename_i ihTr hRlLe
        apply wp_join_group (ts := []) (P := fun () mT => mT = mlJ ∧
          (∀ hp : 0 < rl.toNat, 0 < (gC[j.toNat * suC + (rl.toNat - 1)]'(by
            rw [hGCLen]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (show rl.toNat - 1 < suC by omega) _)
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right suC hJLtLv))).len))
        · rintro _Jt ⟨⟩ mT ⟨hMT, hTopPos⟩; cases hMT
          apply wp_join_group (ts := [i64]) (P := fun _ mA =>
            ∃ (stA : VkAlgArenaState) (ucA : List VkAlgNumModel),
              stA.Wf ∧ stJ.Extends stA ∧
              (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆
               VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
               VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
               VkAlgPoly1BufSlot (polysPtr + 608#64) (numsPtr + 82816#64) 33 ⋆
               VkAlgPoly1BufSlot (polysPtr + 640#64) (numsPtr + 83872#64) 33 ⋆
               VkAlgPoly1BufAt (polysPtr + 672#64) (numsPtr + 84928#64) 33 stA ucA ⋆
               cell64 cntPtr cntV ⋆ cell64 sHiPtr sHiV ⋆ FSide ⋆ Eq mR) mA)
          · rintro _Jif ⟨rcA, ⟨⟩⟩ mA ⟨stA, ucA, hWfA, hExtJA, hmA⟩
            fsteps_straight; apply ihJ
            · dsimp only; rw [hJ1]; omega
            · exact ⟨by dsimp only; rw [hJ1]; omega, stA, ucA, hWfA,
                vkAlgArenaExtends_trans hExtSJ hExtJA, hmA⟩
          intro Jif hJif
          fsteps_straight; fguard => hRlGt0 _
          · have hRlPos : 0 < rl.toNat := by
              have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
            have hGCInJ := vkAlgPoly2GridInArena_extends hWfS hWfJ hExtSJ hGCIn
            apply vk_disj_copy_row_wp hCopy
              (pvPtr := polysPtr + 608#64) (pvBuf := numsPtr + 82816#64)
              (F := VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 12 ⋆
                VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
                VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
                VkAlgPoly1BufSlot (polysPtr + 640#64) (numsPtr + 83872#64) 33 ⋆
                VkAlgPoly1BufAt (polysPtr + 672#64) (numsPtr + 84928#64) 33 stJ ucCs ⋆
                cell64 cntPtr cntV ⋆ cell64 sHiPtr sHiV ⋆ FSide)
              hLuC hSuC hLvC hGCLen hJLtLv hRlLe hRlPos
              (hTopPos hRlPos) hGCInJ hGCRoR hLdCurCR (fperm% hmJHide.val)
            intro kFin done mPv1 _ hmPvAt
            exact vk_disj_ucont_merge_wp hCopy hPrim hGcd
              (F := cell64 cntPtr cntV ⋆ cell64 sHiPtr sHiV ⋆ FSide)
              hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 hWfJ hExt0J (fperm% hmPvAt)
              (fun rcE stE mE hRcE hWfE hExtE hmE => hExitUc hRcE hWfE hExtE (fperm% hmE))
              (fun rcU stU ucU mU hWfU hExtJU hmU => by
                fsteps_straight; exact hJif (rcU, ()) mU ⟨stU, ucU, hWfU, hExtJU, fperm% hmU⟩)
          · fsteps_straight; exact hJif (_, ()) mlJ ⟨stJ, ucCs, hWfJ, vkAlgArenaExtends_refl stJ,
              hmJHide.val⟩
        intro Jt hJt
        fsteps_straight; fguard => hRlGt0 _
        · have hRlPos : 0 < rl.toNat := by have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
          have hRlM1 : (rl - 1).toNat = rl.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hRlPos)]; rfl
          have hIdxEq : (j * BitVec.ofNat 64 suC + rl - 1) * 32 =
              BitVec.ofNat 64 (32 * (j.toNat * suC + (rl.toNat - 1))) := by
            apply BitVec.eq_of_toNat_eq
            have hSu64 := vkAlg_bv64_ofNat_toNat (n := suC) (by omega)
            have h1 : (j * BitVec.ofNat 64 suC + rl).toNat = j.toNat * suC + rl.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_mul, hSu64,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have h2 : (j * BitVec.ofNat 64 suC + rl - 1).toNat =
                j.toNat * suC + (rl.toNat - 1) := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; show 1 ≤ _; omega), h1]
              show _ - 1 = _; omega
            rw [BitVec.toNat_mul, h2, show (32 : BitVec 64).toNat = 32 from rfl,
              Nat.mod_eq_of_lt (by omega), vkAlg_bv64_ofNat_toNat (by omega)]; omega
          have hCurCEqJ := loadVal_frame (fperm% hmJHide.val : (Eq mR ⋆ _) mlJ) hLdCurCR
          obtain ⟨hIdxLt, hElRo⟩ := vk_disj_poly2_elem_ro (rl := rl.toNat - 1) hJLtLv
            (by omega) hGCRoR hLdCurCR (fperm% hmJHide.val : (_ ⋆ Eq mR) mlJ)
          fsteps_straight; apply vkAlg_wp_load64 hCurCEqJ
          fsteps_straight; apply vkAlg_wp_load64 hLdCurSuJ
          fsteps_straight; rw [hIdxEq]; apply vkAlg_wp_load64 hElRo.2.2.2.2.2.1
          fsteps_straight; fguard => _ hLenNe0
          · fsteps_straight; apply ihTr
            · dsimp only; rw [hRlM1]; omega
            · exact ⟨rfl, by dsimp only; rw [hRlM1]; omega⟩
          · fsteps_straight; apply hJt
            exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos hLenNe0⟩
        · fsteps_straight; apply hJt; exact ⟨rfl, fun hp => by omega⟩
      · -- j >= cur->len_v: check if ucont->len > 1
        apply wp_join_group (ts := [i64]) (P := fun (_, ()) mS' =>
          ∃ (stS' : VkAlgArenaState) (cntV' sHiV' : BitVec 64),
            stS'.Wf ∧ st3.Extends stS' ∧
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stS' 12 ⋆
             VkCertScrRest scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆
             VkAlgWordSlots numsPtr (4 * 1710) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
             VkAlgPoly1BufSlot (polysPtr + 608#64) (numsPtr + 82816#64) 33 ⋆
             VkAlgPoly1BufSlot (polysPtr + 640#64) (numsPtr + 83872#64) 33 ⋆
             VkAlgPoly1BufSlot (polysPtr + 672#64) (numsPtr + 84928#64) 33 ⋆
             cell64 cntPtr cntV' ⋆ cell64 sHiPtr sHiV' ⋆ FSide ⋆ Eq mR) mS')
        · rintro _Js' ⟨_, ⟨⟩⟩ mS' ⟨stS', cntV', sHiV', hWfS', hExt3S', hmS'⟩
          fsteps_straight; apply ihSide
          · dsimp only; rw [hSide1]; omega
          · exact ⟨by dsimp only; rw [hSide1]; omega, stS', cntV', sHiV', hWfS', hExt3S', hmS'⟩
        intro Js' hJs'
        exact vk_disj_ucont_sturm_wp hEval hSturm
          (F := VkAlgPoly1BufSlot (polysPtr + 608#64) (numsPtr + 82816#64) 33 ⋆
                VkAlgPoly1BufSlot (polysPtr + 640#64) (numsPtr + 83872#64) 33 ⋆ FSide)
          hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 hWf hWfJ hExt0J hULN hULD hURN hURD hRngRoR
          (fperm% hmJHide.val)
          (fun rcE stE mE cntE sHiE hRcE hWfE hExtE hmE => hExitUc hRcE hWfE hExtE (fperm% hmE))
          (fun rcS' stS' mS' cntV' sHiV' hWfS' hExtJS' hmS' => by
            fsteps_straight
            exact hJs' (rcS', ()) mS' ⟨stS', cntV', sHiV', hWfS',
              vkAlgArenaExtends_trans hExt3J hExtJS', fperm% hmS'⟩)
    intro Jcur hJcur
    fsteps_straight; fguard => _ _
    · fsteps_straight; apply hJcur
      exact ⟨rfl, lu1, lv1, su1, g1, vkAlgPoly2GridInArena_extends hWf hWfS hExt0S hG1In, hFRoR⟩
    · fsteps_straight; apply hJcur
      exact ⟨rfl, lu2, lv2, su2, g2, vkAlgPoly2GridInArena_extends hWf hWfS hExt0S hG2In, hGRoR⟩
  -- side >= 2: close pv/sfv/ucont and proceed to r_res = Res_v(fsf, gsf)
  have hmS16 := vkAlg_prefix16_close12 (fperm% hmSHide.val)
  have hmSW1 := vkAlgPoly1BufSlot_to_words
    (fperm% hmS16 : (VkAlgPoly1BufSlot (polysPtr + 608#64) _ _ ⋆ _) mlS)
  have hmSW2 := vkAlgPoly1BufSlot_to_words
    (fperm% hmSW1 : (VkAlgPoly1BufSlot (polysPtr + 640#64) _ _ ⋆ _) mlS)
  have hmSW3 := vkAlgPoly1BufSlot_to_words
    (fperm% hmSW2 : (VkAlgPoly1BufSlot (polysPtr + 672#64) _ _ ⋆ _) mlS)
  have hmSUn := vk_disj_ucont_uncarve (fperm% hmSW3)
  have hGFInS := vkAlgPoly2GridInArena_extends hWf3 hWfS hExt3S hGFIn
  have hGGInS := vkAlgPoly2GridInArena_extends hWf3 hWfS hExt3S hGGIn
  exact vk_disj_res_tail_wp hEval hSturm hResV
    (F := VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
          VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
          VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
          VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
          VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆
          cell64 uCmpPtr (BitVec.ofInt 64
            (vkAlgRatCmp (rng.uL.toRat st.limbs) (rng.uR.toRat st.limbs))))
    hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 hWf hWfS hExt0S hLuF hSuF hLvF hLvF2 hGFLen hGFInS
    hLuG hSuG hLvG hLvG2 hGGLen hGGInS hULIn hURIn hRngRoR (fperm% hmSUn)
    fun rcE dv stE mE cntE sHiE hRcE hDvLe hWfE hExtE hDisjSf hmE => by
      fsteps_straight
      exact vk_stack8_exit3 hdoneU hdoneC (fperm% hmE) fun m''' hm''' =>
        hQ rcE dv stE m''' hRcE hWfE hExtE ⟨hDvLe, fun h1 hdv1 => by
          have hD := hDisjSf h1 hdv1
          rw [vkAlgGridToPoly2_extends hWf3 hWfS hExt3S hLuF hGFLen hGFIn,
            vkAlgGridToPoly2_extends hWf3 hWfS hExt3S hLuG hGGLen hGGIn] at hD
          exact ⟨vkReal_rat_valid hULIn, vkReal_rat_valid hURIn, hULtR.val,
            vk_cd_disjoint_sound hLvF2 hLvG2 (vkAlgGridToPoly2_length ..)
              (vkAlgGridToPoly2_length ..) hVsfF hVsfG hD⟩, hClose (fperm% hm''')⟩

#assert_std3 brep_vkalg_check_alg_curves_disjoint_wp


end LeanQbe.T.Examples.BRep.Proofs
